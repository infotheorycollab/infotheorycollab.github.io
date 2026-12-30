import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.Defs

/-!
# Lemma 5 (Deterministic Cayley Expander on `ℤ_{N₀}`) and Lemma 6 (2×2 Transfer-Matrix Walk Bound)

Formalizes:
- Lemma 5 (`lem:cayley-build`): existence (via greedy `cosh`-pessimistic estimator) of `ℓ`
  generators `g₁, ..., g_ℓ ∈ ℤ_{N₀}` whose symmetric `2ℓ`-regular Cayley multigraph has
  normalized transition matrix `P` satisfying `‖P|_{1^⊥}‖_2 < λ`.
- Lemma 6 (`lem:walk-matrix`): symmetrized `2 × 2` transfer-matrix bound
  `⟨u₀, A₁ P^{s₁} ⋯ P^{s_{w-1}} A_w u₀⟩ ≤ ρ(T)^w` and `ρ(T) ≤ (1 + 2ν) M` for `λB/M ≤ ν ≤ 1/2`.
-/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Finset BigOperators

noncomputable section

/-! ### Lemma 5: Deterministic Cayley Expander on `ℤ_{N₀}` -/

/-- `cosh x ≤ exp(x² / 2)` for all `x : ℝ`. -/
lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  -- Reduce to `x ≥ 0` by evenness
  suffices hnn : ∀ y : ℝ, 0 ≤ y → Real.cosh y ≤ Real.exp (y ^ 2 / 2) by
    have := hnn |x| (abs_nonneg x)
    rwa [Real.cosh_abs, sq_abs] at this
  intro y hy
  -- Show `f(t) = exp(t²/2) - cosh(t)` or `g(t) = t²/2 - log(cosh(t))` is monotone on `[0, y]`.
  -- `g'(t) = t - sinh(t)/cosh(t) = (t cosh(t) - sinh(t)) / cosh(t) ≥ 0` for `t ≥ 0`.
  have hsinh_le : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
    intro t ht
    let h : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u
    have hdh : ∀ u, HasDerivAt h (u * Real.sinh u) u := by
      intro u
      have h1 : HasDerivAt (fun s => s * Real.cosh s) (1 * Real.cosh u + u * Real.sinh u) u :=
        (hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)
      have h2 := h1.sub (Real.hasDerivAt_sinh u)
      convert h2 using 1; ring
    have hmono : MonotoneOn h (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun u _ => (hdh u).continuousAt.continuousWithinAt
      · exact fun u _ => (hdh u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [(hdh u).deriv]
        exact mul_nonneg (interior_subset hu).1 (Real.sinh_nonneg_iff.mpr (interior_subset hu).1)
    have h0t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    simp only [h, zero_mul, Real.sinh_zero, sub_self] at h0t
    linarith
  let g : ℝ → ℝ := fun t => t ^ 2 / 2 - Real.log (Real.cosh t)
  have hdg : ∀ t, HasDerivAt g (t - Real.sinh t / Real.cosh t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      convert this using 1; ring
    have h2 : HasDerivAt (fun s => Real.log (Real.cosh s)) (Real.sinh t / Real.cosh t) t :=
      (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Icc 0 y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
    · exact fun t _ => (hdg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hdg t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hdg t).deriv, sub_nonneg, div_le_iff₀ (Real.cosh_pos t)]
      exact hsinh_le t (interior_subset ht).1
  have h0y := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.cosh_zero, Real.log_one, sub_self] at h0y
  have hlog : Real.log (Real.cosh y) ≤ y ^ 2 / 2 := by linarith
  calc Real.cosh y = Real.exp (Real.log (Real.cosh y)) := (Real.exp_log (Real.cosh_pos y)).symm
    _ ≤ Real.exp (y ^ 2 / 2) := Real.exp_le_exp.mpr hlog

/-- Convexity of `exp` on `[-λ, λ]`: for `u ∈ [-1, 1]`,
    `exp(λ u) ≤ ((1 + u)/2) exp(λ) + ((1 - u)/2) exp(-λ)`. -/
lemma exp_mul_le_convex (lam u : ℝ) (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    Real.exp (lam * u) ≤ (1 + u) / 2 * Real.exp lam + (1 - u) / 2 * Real.exp (-lam) := by
  have ha : 0 ≤ (1 + u) / 2 := by linarith
  have hb : 0 ≤ (1 - u) / 2 := by linarith
  have hab : (1 + u) / 2 + (1 - u) / 2 = 1 := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ lam) (Set.mem_univ (-lam)) ha hb hab
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hconv
  convert hconv using 2
  ring

/-- Sum of nontrivial roots of unity over `Fin N₀` vanishes:
    for `1 ≤ j < N₀`, `∑ x : Fin N₀, cos(2π j x / N₀) = 0`. -/
lemma sum_cos_roots_of_unity {N₀ j : ℕ} (hj0 : 1 ≤ j) (hjN : j < N₀) :
    ∑ x : Fin N₀, Real.cos (2 * Real.pi * (j : ℝ) * (x.1 : ℝ) / (N₀ : ℝ)) = 0 := by
  have hN0_pos : 0 < N₀ := by omega
  set θ : ℝ := 2 * Real.pi * (j : ℝ) / (N₀ : ℝ)
  set ζ : ℂ := Complex.exp (Complex.I * θ)
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hθ_eq : (θ : ℂ) = (n : ℂ) * (2 * Real.pi) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      calc Complex.I * (θ : ℂ) = n * (2 * Real.pi * Complex.I) := hn
        _ = Complex.I * ((n : ℂ) * (2 * Real.pi)) := by ring
    have hθ_real : θ = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast hθ_eq
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hdiv : (j : ℝ) / (N₀ : ℝ) = (n : ℝ) := by
      have hmul : (j : ℝ) / (N₀ : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by
        rw [← hθ_real]; simp only [θ]; ring
      exact mul_right_cancel₀ h2pi.ne' hmul
    have hpos : (0 : ℝ) < (j : ℝ) / (N₀ : ℝ) := div_pos (by positivity) (by positivity)
    have hlt1 : (j : ℝ) / (N₀ : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast hjN
    have hn0 : (0 : ℤ) < n := by exact_mod_cast (hdiv ▸ hpos)
    have hn1 : n < (1 : ℤ) := by exact_mod_cast (hdiv ▸ hlt1)
    omega
  have hζ_pow : ζ ^ N₀ = 1 := by
    rw [← Complex.exp_nat_mul]
    rw [Complex.exp_eq_one_iff]
    refine ⟨j, ?_⟩
    have hNne : (N₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [θ]
    push_cast
    field_simp [hNne]
  have hgeom : ∑ x : Fin N₀, ζ ^ x.1 = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) N₀]
    have hmul := geom_sum_mul ζ N₀
    rw [hζ_pow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
  have hre : (∑ x : Fin N₀, ζ ^ x.1).re = 0 := by rw [hgeom]; simp
  rw [Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.exp_nat_mul]
  have harg : (x.1 : ℂ) * (Complex.I * (θ : ℂ)) = ((θ * (x.1 : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    mul_zero, Complex.ofReal_im, zero_mul, sub_self, add_zero]
  congr 1
  simp only [θ]; ring

/-- Normalized transition matrix of the symmetric `2ℓ`-regular Cayley multigraph
    `Cay(ℤ_{N₀}, {±g₁, ..., ±g_ℓ})` indexed by `Fin N₀`. -/
def cayleyMatrix (N₀ ℓ : ℕ) (gs : Fin ℓ → Fin N₀) : Matrix (Fin N₀) (Fin N₀) ℝ :=
  fun x y =>
    (2 * (ℓ : ℝ))⁻¹ * ∑ r : Fin ℓ,
      ((if (y.1 : ZMod N₀) = (x.1 : ZMod N₀) + (gs r).1 then (1 : ℝ) else 0) +
       (if (y.1 : ZMod N₀) = (x.1 : ZMod N₀) - (gs r).1 then (1 : ℝ) else 0))

/-- Nontrivial Fourier eigenvalue `λ_j(gs) = ℓ⁻¹ ∑_r cos(2π j g_r / N₀)`. -/
def cayleyEig (N₀ ℓ : ℕ) (gs : Fin ℓ → Fin N₀) (j : ℕ) : ℝ :=
  ((ℓ : ℝ)⁻¹) * ∑ r : Fin ℓ, Real.cos (2 * Real.pi * (j : ℝ) * ((gs r).1 : ℝ) / (N₀ : ℝ))

/-- One-step `cosh`-pessimistic estimator inequality: averaging over `g ∈ Fin N₀` multiplies
    each `cosh` term by at most `exp(λ² / 2)`. -/
lemma avg_cosh_cos_le {N₀ j : ℕ} (hj0 : 1 ≤ j) (hjN : j < N₀) (lam a : ℝ) :
    ((N₀ : ℝ)⁻¹) * ∑ g : Fin N₀,
        Real.cosh (a + lam * Real.cos (2 * Real.pi * (j : ℝ) * (g.1 : ℝ) / (N₀ : ℝ))) ≤
      Real.exp (lam ^ 2 / 2) * Real.cosh a := by
  have hNpos : (0 : ℝ) < (N₀ : ℝ) := by
    have : 0 < N₀ := by omega
    positivity
  have hsum0 := sum_cos_roots_of_unity hj0 hjN
  -- Bound `avg(exp(c * cos(...))) ≤ exp(c^2 / 2)` for any `c`
  have havg_exp : ∀ c : ℝ,
      ((N₀ : ℝ)⁻¹) * ∑ g : Fin N₀,
          Real.exp (c * Real.cos (2 * Real.pi * (j : ℝ) * (g.1 : ℝ) / (N₀ : ℝ))) ≤
        Real.exp (c ^ 2 / 2) := by
    intro c
    calc ((N₀ : ℝ)⁻¹) * ∑ g : Fin N₀,
            Real.exp (c * Real.cos (2 * Real.pi * (j : ℝ) * (g.1 : ℝ) / (N₀ : ℝ)))
        ≤ ((N₀ : ℝ)⁻¹) * ∑ g : Fin N₀,
            ((1 + Real.cos (2 * Real.pi * (j : ℝ) * (g.1 : ℝ) / (N₀ : ℝ))) / 2 * Real.exp c +
             (1 - Real.cos (2 * Real.pi * (j : ℝ) * (g.1 : ℝ) / (N₀ : ℝ))) / 2 * Real.exp (-c)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro g _
          exact exp_mul_le_convex c _ (Real.neg_one_le_cos _) (Real.cos_le_one _)
      _ = Real.cosh c := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
            Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum0, add_zero, sub_zero,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            Real.cosh_eq]
          field_simp [hNpos.ne']
      _ ≤ Real.exp (c ^ 2 / 2) := cosh_le_exp_half_sq c
  have h1 := havg_exp lam
  have h2 := havg_exp (-lam)
  rw [neg_sq] at h2
  have hexp_split : ∀ g : Fin N₀,
      Real.cosh (a + lam * Real.cos (2 * Real.pi * (j : ℝ) * (g.1 : ℝ) / (N₀ : ℝ))) =
        (Real.exp a * Real.exp (lam * Real.cos (2 * Real.pi * (j : ℝ) * (g.1 : ℝ) / (N₀ : ℝ))) +
         Real.exp (-a) * Real.exp ((-lam) * Real.cos (2 * Real.pi * (j : ℝ) * (g.1 : ℝ) / (N₀ : ℝ)))) / 2 := by
    intro g
    rw [Real.cosh_eq, Real.exp_add, neg_add, Real.exp_add, ← neg_mul]
  simp_rw [hexp_split, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Real.cosh_eq]
  have hea : 0 < Real.exp a := Real.exp_pos a
  have hena : 0 < Real.exp (-a) := Real.exp_pos (-a)
  have hstep1 : Real.exp a * (((N₀ : ℝ)⁻¹) * ∑ g : Fin N₀,
      Real.exp (lam * Real.cos (2 * Real.pi * (j : ℝ) * (g.1 : ℝ) / (N₀ : ℝ)))) ≤
      Real.exp a * Real.exp (lam ^ 2 / 2) := mul_le_mul_of_nonneg_left h1 hea.le
  have hstep2 : Real.exp (-a) * (((N₀ : ℝ)⁻¹) * ∑ g : Fin N₀,
      Real.exp ((-lam) * Real.cos (2 * Real.pi * (j : ℝ) * (g.1 : ℝ) / (N₀ : ℝ)))) ≤
      Real.exp (-a) * Real.exp (lam ^ 2 / 2) := mul_le_mul_of_nonneg_left h2 hena.le
  linarith

set_option maxHeartbeats 600000 in
/-- **Lemma 5 (Deterministic Cayley Expander on `ℤ_{N₀}` — `lem:cayley-build`, eigenvalue bound).**
    For any `N₀ ≥ 2`, `λ ∈ (0, 1)`, and `ℓ : ℕ` with `2 ln(4 N₀) / λ² < ℓ`, there exist
    `g₁, ..., g_ℓ ∈ Fin N₀` (found by the greedy `cosh`-pessimistic estimator) such that every
    nontrivial Fourier eigenvalue satisfies `|λ_j(gs)| < λ`. -/
theorem lemma5_cayley_build_eigs {N₀ ℓ : ℕ} (hN₀ : 2 ≤ N₀) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hℓ : 2 * Real.log (4 * (N₀ : ℝ)) / lam ^ 2 < (ℓ : ℝ)) :
    ∃ gs : Fin ℓ → Fin N₀, ∀ j ∈ Finset.Icc 1 (N₀ - 1), |cayleyEig N₀ ℓ gs j| < lam := by
  have hNpos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hℓpos : 0 < ℓ := by
    have hlog : 0 < Real.log (4 * (N₀ : ℝ)) := Real.log_pos (by
      have : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
      linarith)
    have hpos : (0 : ℝ) < (ℓ : ℝ) := lt_trans (div_pos (by linarith) (sq_pos_of_pos hlam0)) hℓ
    exact_mod_cast hpos
  -- Define pessimistic estimator `Φhat t gs` for `t ≤ ℓ`
  let Φhat : (t : ℕ) → (Fin t → Fin N₀) → ℝ := fun t gs =>
    ∑ j ∈ Finset.Icc 1 (N₀ - 1),
      Real.exp (((ℓ - t : ℕ) : ℝ) * lam ^ 2 / 2) *
        Real.cosh (lam * ∑ r : Fin t, Real.cos (2 * Real.pi * (j : ℝ) * ((gs r).1 : ℝ) / (N₀ : ℝ)))
  -- Base case `t = 0`: `Φhat 0 < (1/4) * exp(ℓ λ²)`
  have hbase : Φhat 0 Fin.elim0 < (1 / 4 : ℝ) * Real.exp ((ℓ : ℝ) * lam ^ 2) := by
    have hsum : Φhat 0 Fin.elim0 = ((N₀ - 1 : ℕ) : ℝ) * Real.exp ((ℓ : ℝ) * lam ^ 2 / 2) := by
      simp [Φhat, Finset.sum_const, Nat.card_Icc]
    rw [hsum]
    have h4N : 4 * (N₀ : ℝ) < Real.exp ((ℓ : ℝ) * lam ^ 2 / 2) := by
      have h1 : Real.log (4 * (N₀ : ℝ)) < (ℓ : ℝ) * lam ^ 2 / 2 := by
        rw [div_lt_iff₀ (sq_pos_of_pos hlam0)] at hℓ
        linarith
      calc 4 * (N₀ : ℝ) = Real.exp (Real.log (4 * (N₀ : ℝ))) := (Real.exp_log (by positivity)).symm
        _ < Real.exp ((ℓ : ℝ) * lam ^ 2 / 2) := Real.exp_lt_exp.mpr h1
    have hNm1 : ((N₀ - 1 : ℕ) : ℝ) < (N₀ : ℝ) := by
      have : N₀ - 1 < N₀ := by omega
      exact_mod_cast this
    have hexp_sq : Real.exp ((ℓ : ℝ) * lam ^ 2) =
        Real.exp ((ℓ : ℝ) * lam ^ 2 / 2) * Real.exp ((ℓ : ℝ) * lam ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_sq]
    have hpos := Real.exp_pos ((ℓ : ℝ) * lam ^ 2 / 2)
    nlinarith
  -- Inductive greedy step: for `t < ℓ`, `∃ g : Fin N₀, Φhat (t + 1) (Fin.snoc gs g) ≤ Φhat t gs`
  have hstep : ∀ (t : ℕ) (ht : t < ℓ) (gs : Fin t → Fin N₀),
      ∃ g : Fin N₀, Φhat (t + 1) (Fin.snoc (α := fun _ => Fin N₀) gs g) ≤ Φhat t gs := by
    intro t ht gs
    have havg : ((N₀ : ℝ)⁻¹) * ∑ g : Fin N₀, Φhat (t + 1) (Fin.snoc (α := fun _ => Fin N₀) gs g) ≤ Φhat t gs := by
      simp only [Φhat]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjN : j < N₀ := by have := (Finset.mem_Icc.mp hj).2; omega
      have hsnoc : ∀ g : Fin N₀,
          lam * ∑ r : Fin (t + 1),
              Real.cos (2 * Real.pi * (j : ℝ) * (((Fin.snoc (α := fun _ => Fin N₀) gs g r).1) : ℝ) / (N₀ : ℝ)) =
            lam * (∑ r : Fin t, Real.cos (2 * Real.pi * (j : ℝ) * ((gs r).1 : ℝ) / (N₀ : ℝ))) +
            lam * Real.cos (2 * Real.pi * (j : ℝ) * (g.1 : ℝ) / (N₀ : ℝ)) := by
        intro g
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last, mul_add]
      set a_j : ℝ := lam * ∑ r : Fin t, Real.cos (2 * Real.pi * (j : ℝ) * ((gs r).1 : ℝ) / (N₀ : ℝ))
      have hsum_eq : ∑ g : Fin N₀,
          Real.exp (((ℓ - (t + 1) : ℕ) : ℝ) * lam ^ 2 / 2) *
            Real.cosh (lam * ∑ r : Fin (t + 1),
              Real.cos (2 * Real.pi * (j : ℝ) * (((Fin.snoc (α := fun _ => Fin N₀) gs g r).1) : ℝ) / (N₀ : ℝ))) =
          Real.exp (((ℓ - (t + 1) : ℕ) : ℝ) * lam ^ 2 / 2) *
            ∑ g : Fin N₀, Real.cosh
              (a_j + lam * Real.cos (2 * Real.pi * (j : ℝ) * (g.1 : ℝ) / (N₀ : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hsnoc g]
      rw [hsum_eq]
      have hsub : ((ℓ - t : ℕ) : ℝ) = ((ℓ - (t + 1) : ℕ) : ℝ) + 1 := by
        have : ℓ - t = (ℓ - (t + 1)) + 1 := by omega
        exact_mod_cast this
      have hexp_split : Real.exp (((ℓ - t : ℕ) : ℝ) * lam ^ 2 / 2) =
          Real.exp (((ℓ - (t + 1) : ℕ) : ℝ) * lam ^ 2 / 2) * Real.exp (lam ^ 2 / 2) := by
        rw [hsub, ← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      have hstep_j := avg_cosh_cos_le hj1 hjN lam a_j
      calc ((N₀ : ℝ)⁻¹) * (Real.exp (((ℓ - (t + 1) : ℕ) : ℝ) * lam ^ 2 / 2) *
              ∑ g : Fin N₀, Real.cosh (a_j + lam * Real.cos (2 * Real.pi * (j : ℝ) * (g.1 : ℝ) / (N₀ : ℝ))))
          = Real.exp (((ℓ - (t + 1) : ℕ) : ℝ) * lam ^ 2 / 2) *
              (((N₀ : ℝ)⁻¹) * ∑ g : Fin N₀, Real.cosh (a_j + lam * Real.cos (2 * Real.pi * (j : ℝ) * (g.1 : ℝ) / (N₀ : ℝ)))) := by
            ring
        _ ≤ Real.exp (((ℓ - (t + 1) : ℕ) : ℝ) * lam ^ 2 / 2) * (Real.exp (lam ^ 2 / 2) * Real.cosh a_j) :=
            mul_le_mul_of_nonneg_left hstep_j (Real.exp_pos _).le
        _ = Real.exp (((ℓ - (t + 1) : ℕ) : ℝ) * lam ^ 2 / 2) * Real.exp (lam ^ 2 / 2) * Real.cosh a_j := by
            ring
    by_contra hall
    push Not at hall
    have hgt : Φhat t gs < ((N₀ : ℝ)⁻¹) * ∑ g : Fin N₀, Φhat (t + 1) (Fin.snoc (α := fun _ => Fin N₀) gs g) := by
      have hsum_gt : ∑ _g : Fin N₀, Φhat t gs < ∑ g : Fin N₀, Φhat (t + 1) (Fin.snoc (α := fun _ => Fin N₀) gs g) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun g _ => hall g)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_gt
      rw [lt_inv_mul_iff₀ hNpos]
      exact hsum_gt
    linarith
  have hind : ∀ t : ℕ, t ≤ ℓ → ∃ gs : Fin t → Fin N₀, Φhat t gs ≤ Φhat 0 Fin.elim0 := by
    intro t ht
    induction t with
    | zero => exact ⟨Fin.elim0, le_rfl⟩
    | succ t ih =>
      obtain ⟨gs, hgs⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨g, hg⟩ := hstep t (Nat.lt_of_succ_le ht) gs
      exact ⟨Fin.snoc (α := fun _ => Fin N₀) gs g, le_trans hg hgs⟩
  obtain ⟨gs, hgs⟩ := hind ℓ le_rfl
  refine ⟨gs, fun j hj => ?_⟩
  have hΦlt : Φhat ℓ gs < (1 / 2 : ℝ) * Real.exp ((ℓ : ℝ) * lam ^ 2) := by
    have : 0 < Real.exp ((ℓ : ℝ) * lam ^ 2) := Real.exp_pos _
    linarith [hgs, hbase]
  have hterm_le : Real.cosh (lam * (ℓ : ℝ) * cayleyEig N₀ ℓ gs j) ≤ Φhat ℓ gs := by
    have hsingle : Real.exp (((ℓ - ℓ : ℕ) : ℝ) * lam ^ 2 / 2) *
        Real.cosh (lam * ∑ r : Fin ℓ, Real.cos (2 * Real.pi * (j : ℝ) * ((gs r).1 : ℝ) / (N₀ : ℝ))) ≤
        Φhat ℓ gs := by
      dsimp only [Φhat]
      exact Finset.single_le_sum
        (f := fun i : ℕ => Real.exp (((ℓ - ℓ : ℕ) : ℝ) * lam ^ 2 / 2) *
          Real.cosh (lam * ∑ r : Fin ℓ, Real.cos (2 * Real.pi * (i : ℝ) * ((gs r).1 : ℝ) / (N₀ : ℝ))))
        (fun i _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le) hj
    have hℓne : (ℓ : ℝ) ≠ 0 := by positivity
    have harg : lam * (ℓ : ℝ) * cayleyEig N₀ ℓ gs j =
        lam * ∑ r : Fin ℓ, Real.cos (2 * Real.pi * (j : ℝ) * ((gs r).1 : ℝ) / (N₀ : ℝ)) := by
      simp only [cayleyEig]; field_simp [hℓne]
    rw [harg]
    simpa using hsingle
  -- `(1/2) exp(|x|) ≤ cosh x`
  have hhalf_exp : (1 / 2 : ℝ) * Real.exp (lam * (ℓ : ℝ) * |cayleyEig N₀ ℓ gs j|) <
      (1 / 2 : ℝ) * Real.exp ((ℓ : ℝ) * lam ^ 2) := by
    have h1 : (1 / 2 : ℝ) * Real.exp (lam * (ℓ : ℝ) * |cayleyEig N₀ ℓ gs j|) ≤
        Real.cosh (lam * (ℓ : ℝ) * cayleyEig N₀ ℓ gs j) := by
      rw [← Real.cosh_abs, abs_mul, abs_mul, abs_of_pos hlam0, abs_of_pos (by positivity : (0 : ℝ) < (ℓ : ℝ)),
        Real.cosh_eq]
      linarith [Real.exp_pos (-(lam * (ℓ : ℝ) * |cayleyEig N₀ ℓ gs j|))]
    linarith
  have hexp_lt : Real.exp (lam * (ℓ : ℝ) * |cayleyEig N₀ ℓ gs j|) < Real.exp ((ℓ : ℝ) * lam ^ 2) := by
    linarith
  have hlin : lam * (ℓ : ℝ) * |cayleyEig N₀ ℓ gs j| < (ℓ : ℝ) * lam ^ 2 :=
    Real.exp_lt_exp.mp hexp_lt
  have hpos : 0 < lam * (ℓ : ℝ) := mul_pos hlam0 (by positivity)
  nlinarith

/-- Spectral norm bound on `1^⊥` from Fourier eigenvalues of `cayleyMatrix N₀ ℓ gs`:
    if `|λ_j| ≤ λ` for all `1 ≤ j ≤ N₀ - 1`, then for every `v : Fin N₀ → ℝ` with `∑ x, v x = 0`,
    `∑ x, ((cayleyMatrix N₀ ℓ gs).mulVec v x)^2 ≤ λ^2 * ∑ x, (v x)^2`. -/
theorem cayleyMatrix_spectral_bound {N₀ ℓ : ℕ} (hN₀ : 2 ≤ N₀) (hℓ : 0 < ℓ)
    (gs : Fin ℓ → Fin N₀) {lam : ℝ} (hlam : 0 ≤ lam)
    (heig : ∀ j ∈ Finset.Icc 1 (N₀ - 1), |cayleyEig N₀ ℓ gs j| ≤ lam)
    (v : Fin N₀ → ℝ) (hv : ∑ x : Fin N₀, v x = 0) :
    ∑ x : Fin N₀, ((cayleyMatrix N₀ ℓ gs).mulVec v x) ^ 2 ≤ lam ^ 2 * ∑ x : Fin N₀, (v x) ^ 2 := by
  -- Use Discrete Fourier Transform `v̂(j) = ∑ x, v(x) exp(-2π i j x / N₀)`.
  -- Parseval: `∑ j : Fin N₀, ‖v̂(j)‖^2 = N₀ * ∑ x, (v x)^2`.
  -- For `w = P v`, `ŵ(j) = λ_j * v̂(j)`, and `v̂(0) = ∑ x, v x = 0`.
  have hNpos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  let ω : ℕ → ℕ → ℂ := fun j x =>
    Complex.exp (-Complex.I * (2 * Real.pi * (j : ℝ) * (x : ℝ) / (N₀ : ℝ)))
  let dft : (Fin N₀ → ℝ) → Fin N₀ → ℂ := fun u j => ∑ x : Fin N₀, (u x : ℂ) * ω j.1 x.1
  -- Orthogonality of `ω`: `∑ j : Fin N₀, ω j x * conj(ω j y) = if x = y then N₀ else 0`
  have horth : ∀ x y : Fin N₀, ∑ j : Fin N₀, ω j.1 x.1 * starRingEnd ℂ (ω j.1 y.1) =
      if x = y then (N₀ : ℂ) else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [if_true]
      have h1 : ∀ j : Fin N₀, ω j.1 x.1 * starRingEnd ℂ (ω j.1 x.1) = 1 := by
        intro j
        rw [Complex.mul_conj]
        have hnorm : ‖ω j.1 x.1‖ = 1 := by
          simp only [ω]
          have : -Complex.I * (2 * Real.pi * (j.1 : ℝ) * (x.1 : ℝ) / (N₀ : ℝ)) =
              ((-(2 * Real.pi * (j.1 : ℝ) * (x.1 : ℝ) / (N₀ : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        simp [Complex.normSq_eq_norm_sq, hnorm]
      simp [h1]
    · simp only [hxy, if_false]
      -- Set `d = (y - x) mod N₀` (nonzero, `1 ≤ d < N₀`), geometric sum = 0
      set θ : ℝ := 2 * Real.pi * ((y.1 : ℝ) - (x.1 : ℝ)) / (N₀ : ℝ)
      set ζ : ℂ := Complex.exp (Complex.I * θ)
      have hterm : ∀ j : Fin N₀, ω j.1 x.1 * starRingEnd ℂ (ω j.1 y.1) = ζ ^ j.1 := by
        intro j
        rw [← Complex.exp_nat_mul]
        simp only [ω, ← Complex.exp_conj]
        rw [← Complex.exp_add]
        congr 1
        simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_div₀,
          Complex.conj_ofReal, map_ofNat, θ]
        push_cast
        ring
      simp_rw [hterm]
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have hθ_eq : (θ : ℂ) = (n : ℂ) * (2 * Real.pi) := by
          apply mul_left_cancel₀ Complex.I_ne_zero
          calc Complex.I * (θ : ℂ) = n * (2 * Real.pi * Complex.I) := hn
            _ = Complex.I * ((n : ℂ) * (2 * Real.pi)) := by ring
        have hθ_real : θ = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast hθ_eq
        have h2pi : 0 < 2 * Real.pi := by positivity
        have hdiv : ((y.1 : ℝ) - (x.1 : ℝ)) / (N₀ : ℝ) = (n : ℝ) := by
          have hmul : ((y.1 : ℝ) - (x.1 : ℝ)) / (N₀ : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by
            rw [← hθ_real]; simp only [θ]; ring
          exact mul_right_cancel₀ h2pi.ne' hmul
        have hlt1 : |((y.1 : ℝ) - (x.1 : ℝ)) / (N₀ : ℝ)| < 1 := by
          rw [abs_div, abs_of_pos hNpos, div_lt_one hNpos, abs_lt]
          have hx : (x.1 : ℝ) < (N₀ : ℝ) := by exact_mod_cast x.2
          have hy : (y.1 : ℝ) < (N₀ : ℝ) := by exact_mod_cast y.2
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) x.1, Nat.cast_nonneg (α := ℝ) y.1]
        rw [hdiv] at hlt1
        have hn0 : n = 0 := by
          rw [abs_lt] at hlt1
          have h1 : (-1 : ℤ) < n := by exact_mod_cast hlt1.1
          have h2 : n < (1 : ℤ) := by exact_mod_cast hlt1.2
          omega
        rw [hn0, Int.cast_zero, div_eq_zero_iff] at hdiv
        have hxy' : (y.1 : ℝ) = (x.1 : ℝ) := by linarith [hdiv.resolve_right hNpos.ne']
        exact hxy (Fin.ext (by exact_mod_cast hxy'.symm))
      have hζ_pow : ζ ^ N₀ = 1 := by
        rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
        refine ⟨(y.1 : ℤ) - (x.1 : ℤ), ?_⟩
        have hNne : (N₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [θ]; push_cast; field_simp [hNne]
      rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) N₀]
      have hmul := geom_sum_mul ζ N₀
      rw [hζ_pow, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
  -- Parseval identity: `∑ j, Complex.normSq (dft u j) = N₀ * ∑ x, (u x)^2`
  have hparseval : ∀ u : Fin N₀ → ℝ,
      ∑ j : Fin N₀, Complex.normSq (dft u j) = (N₀ : ℝ) * ∑ x : Fin N₀, (u x) ^ 2 := by
    intro u
    have hC : ∑ j : Fin N₀, (Complex.normSq (dft u j) : ℂ) =
        ((N₀ : ℂ) * ∑ x : Fin N₀, ((u x : ℂ) * (u x : ℂ))) := by
      have h1 : ∀ j : Fin N₀, (Complex.normSq (dft u j) : ℂ) =
          ∑ x : Fin N₀, ∑ y : Fin N₀, (u x : ℂ) * (u y : ℂ) *
            (ω j.1 x.1 * starRingEnd ℂ (ω j.1 y.1)) := by
        intro j
        rw [← Complex.mul_conj]
        simp only [dft, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [map_mul, Complex.conj_ofReal]; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      calc ∑ x : Fin N₀, ∑ j : Fin N₀, ∑ y : Fin N₀,
              (u x : ℂ) * (u y : ℂ) * (ω j.1 x.1 * starRingEnd ℂ (ω j.1 y.1))
          = ∑ x : Fin N₀, ∑ y : Fin N₀, ∑ j : Fin N₀,
              (u x : ℂ) * (u y : ℂ) * (ω j.1 x.1 * starRingEnd ℂ (ω j.1 y.1)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ x : Fin N₀, ∑ y : Fin N₀,
              (u x : ℂ) * (u y : ℂ) * (if x = y then (N₀ : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum, horth x y]
        _ = ∑ x : Fin N₀, (u x : ℂ) * (u x : ℂ) * (N₀ : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => by simp
        _ = (N₀ : ℂ) * ∑ x : Fin N₀, (u x : ℂ) * (u x : ℂ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    have hre := congrArg Complex.re hC
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero] at hre
    rw [hre]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by simp [sq]
  -- Fourier multiplier identity: `dft (P *ᵥ v) j = (cayleyEig N₀ ℓ gs j : ℂ) * dft v j`
  have hdft_P : ∀ j : Fin N₀,
      dft ((cayleyMatrix N₀ ℓ gs).mulVec v) j = (cayleyEig N₀ ℓ gs j.1 : ℂ) * dft v j := by
    intro j
    have hPv : ∀ x : Fin N₀, (cayleyMatrix N₀ ℓ gs).mulVec v x =
        (2 * (ℓ : ℝ))⁻¹ * ∑ r : Fin ℓ,
          (v ⟨(x.1 + (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ +
           v ⟨(x.1 + N₀ - (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩) := by
      intro x
      simp only [Matrix.mulVec, dotProduct, cayleyMatrix]
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      have h1 : ∑ y : Fin N₀, (if (y.1 : ZMod N₀) = (x.1 : ZMod N₀) + (gs r).1 then (1 : ℝ) else 0) * v y =
          v ⟨(x.1 + (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ := by
        set y₀ : Fin N₀ := ⟨(x.1 + (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩
        have hy₀ : ∀ y : Fin N₀, ((y.1 : ZMod N₀) = (x.1 : ZMod N₀) + (gs r).1) ↔ y = y₀ := by
          intro y
          haveI : NeZero N₀ := ⟨by omega⟩
          constructor
          · intro h
            apply Fin.ext
            have hval := congrArg ZMod.val h
            rw [ZMod.val_natCast_of_lt y.2, ← Nat.cast_add, ZMod.val_natCast] at hval
            exact hval
          · rintro rfl
            simp only [y₀, ← Nat.cast_add]
            rw [ZMod.natCast_mod]
        simp_rw [hy₀]
        simp
      have h2 : ∑ y : Fin N₀, (if (y.1 : ZMod N₀) = (x.1 : ZMod N₀) - (gs r).1 then (1 : ℝ) else 0) * v y =
          v ⟨(x.1 + N₀ - (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ := by
        set y₀ : Fin N₀ := ⟨(x.1 + N₀ - (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩
        have hy₀ : ∀ y : Fin N₀, ((y.1 : ZMod N₀) = (x.1 : ZMod N₀) - (gs r).1) ↔ y = y₀ := by
          intro y
          haveI : NeZero N₀ := ⟨by omega⟩
          have hsub_eq : (((x.1 + N₀ - (gs r).1 : ℕ) : ZMod N₀)) = (x.1 : ZMod N₀) - (gs r).1 := by
            have hle : (gs r).1 ≤ x.1 + N₀ := by omega
            rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
          constructor
          · intro h
            apply Fin.ext
            rw [← hsub_eq] at h
            have hval := congrArg ZMod.val h
            rw [ZMod.val_natCast_of_lt y.2, ZMod.val_natCast] at hval
            exact hval
          · rintro rfl
            simp only [y₀]
            rw [ZMod.natCast_mod, hsub_eq]
        simp_rw [hy₀]
        simp
      rw [h1, h2]
    -- Helper: `ω j ((a) % N₀) = ω j a`
    have hω_mod : ∀ (a : ℕ), ω j.1 (a % N₀) = ω j.1 a := by
      intro a
      simp only [ω]
      set r := a % N₀
      set q := a / N₀
      have hdiv_C : (a : ℂ) = (r : ℂ) + (N₀ : ℂ) * (q : ℂ) := by
        exact_mod_cast (Nat.mod_add_div a N₀).symm
      have hNne : (N₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : -Complex.I * (2 * Real.pi * (j.1 : ℝ) * (a : ℝ) / (N₀ : ℝ)) =
        -Complex.I * (2 * Real.pi * (j.1 : ℝ) * (r : ℝ) / (N₀ : ℝ)) +
        ((-(j.1 * q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        rw [hdiv_C]
        field_simp [hNne]
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    -- Reindex shift sums in `dft (P *ᵥ v) j`
    have hshift_pos : ∀ r : Fin ℓ,
        ∑ x : Fin N₀, (v ⟨(x.1 + (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ : ℂ) * ω j.1 x.1 =
          Complex.exp (Complex.I * (2 * Real.pi * (j.1 : ℝ) * ((gs r).1 : ℝ) / (N₀ : ℝ))) * dft v j := by
      intro r
      let e : Fin N₀ ≃ Fin N₀ :=
        { toFun := fun x => ⟨(x.1 + (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩
          invFun := fun y => ⟨(y.1 + N₀ - (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩
          left_inv := fun x => by
            apply Fin.ext
            have h1 : ((x.1 + (gs r).1) % N₀ + N₀ - (gs r).1) % N₀ = x.1 % N₀ := by
              have : NeZero N₀ := ⟨by omega⟩
              have hmod : ((((x.1 + (gs r).1) % N₀ + N₀ - (gs r).1 : ℕ) : ZMod N₀)) = (x.1 : ZMod N₀) := by
                have hle2 : (gs r).1 ≤ (x.1 + (gs r).1) % N₀ + N₀ := by omega
                rw [Nat.cast_sub hle2, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self, add_zero,
                  Nat.cast_add, add_sub_cancel_right]
              have hv := congrArg ZMod.val hmod
              simpa [ZMod.val_natCast] using hv
            rwa [Nat.mod_eq_of_lt x.2] at h1
          right_inv := fun y => by
            apply Fin.ext
            have h1 : ((y.1 + N₀ - (gs r).1) % N₀ + (gs r).1) % N₀ = y.1 % N₀ := by
              have : NeZero N₀ := ⟨by omega⟩
              have hmod : ((((y.1 + N₀ - (gs r).1) % N₀ + (gs r).1 : ℕ) : ZMod N₀)) = (y.1 : ZMod N₀) := by
                have hle2 : (gs r).1 ≤ y.1 + N₀ := by omega
                rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub hle2, Nat.cast_add,
                  ZMod.natCast_self, add_zero, sub_add_cancel]
              have hv := congrArg ZMod.val hmod
              rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
            rwa [Nat.mod_eq_of_lt y.2] at h1 }
      simp only [dft]
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv e _ _ (fun x => ?_)
      simp only [e, Equiv.coe_fn_mk]
      rw [hω_mod, mul_left_comm]
      congr 1
      simp only [ω, ← Complex.exp_add]
      congr 1
      push_cast; ring
    have hshift_neg : ∀ r : Fin ℓ,
        ∑ x : Fin N₀, (v ⟨(x.1 + N₀ - (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ : ℂ) * ω j.1 x.1 =
          Complex.exp (-Complex.I * (2 * Real.pi * (j.1 : ℝ) * ((gs r).1 : ℝ) / (N₀ : ℝ))) * dft v j := by
      intro r
      let e : Fin N₀ ≃ Fin N₀ :=
        { toFun := fun x => ⟨(x.1 + N₀ - (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩
          invFun := fun y => ⟨(y.1 + (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩
          left_inv := fun x => by
            apply Fin.ext
            have h1 : ((x.1 + N₀ - (gs r).1) % N₀ + (gs r).1) % N₀ = x.1 % N₀ := by
              have : NeZero N₀ := ⟨by omega⟩
              have hmod : ((((x.1 + N₀ - (gs r).1) % N₀ + (gs r).1 : ℕ) : ZMod N₀)) = (x.1 : ZMod N₀) := by
                have hle2 : (gs r).1 ≤ x.1 + N₀ := by omega
                rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub hle2, Nat.cast_add,
                  ZMod.natCast_self, add_zero, sub_add_cancel]
              have hv := congrArg ZMod.val hmod
              rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
            rwa [Nat.mod_eq_of_lt x.2] at h1
          right_inv := fun y => by
            apply Fin.ext
            have h1 : ((y.1 + (gs r).1) % N₀ + N₀ - (gs r).1) % N₀ = y.1 % N₀ := by
              have : NeZero N₀ := ⟨by omega⟩
              have hmod : ((((y.1 + (gs r).1) % N₀ + N₀ - (gs r).1 : ℕ) : ZMod N₀)) = (y.1 : ZMod N₀) := by
                have hle2 : (gs r).1 ≤ (y.1 + (gs r).1) % N₀ + N₀ := by omega
                rw [Nat.cast_sub hle2, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self, add_zero,
                  Nat.cast_add, add_sub_cancel_right]
              have hv := congrArg ZMod.val hmod
              simpa [ZMod.val_natCast] using hv
            rwa [Nat.mod_eq_of_lt y.2] at h1 }
      simp only [dft]
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv e _ _ (fun x => ?_)
      simp only [e, Equiv.coe_fn_mk]
      rw [hω_mod, mul_left_comm]
      congr 1
      simp only [ω, ← Complex.exp_add]
      have hle : (gs r).1 ≤ x.1 + N₀ := by omega
      have hNne : (N₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : -Complex.I * (2 * Real.pi * (j.1 : ℝ) * ((gs r).1 : ℝ) / (N₀ : ℝ)) +
          -Complex.I * (2 * Real.pi * (j.1 : ℝ) * ((x.1 + N₀ - (gs r).1 : ℕ) : ℝ) / (N₀ : ℝ)) =
        -Complex.I * (2 * Real.pi * (j.1 : ℝ) * (x.1 : ℝ) / (N₀ : ℝ)) +
        ((-(j.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [Nat.cast_sub hle, Nat.cast_add]
        push_cast; field_simp [hNne]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [dft, hPv]
    push_cast
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, ← Finset.mul_sum]
    have hinner : ∀ r : Fin ℓ,
        ∑ x : Fin N₀,
          ((v ⟨(x.1 + (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ : ℂ) +
           (v ⟨(x.1 + N₀ - (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ : ℂ)) * ω j.1 x.1 =
        (2 * (Real.cos (2 * Real.pi * (j.1 : ℝ) * ((gs r).1 : ℝ) / (N₀ : ℝ)) : ℂ)) * dft v j := by
      intro r
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hshift_pos r, hshift_neg r, ← add_mul]
      congr 1
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast
      have h1 : Complex.I * (2 * (Real.pi : ℂ) * (j.1 : ℂ) * ((gs r).1 : ℂ) / (N₀ : ℂ)) =
          (2 * (Real.pi : ℂ) * (j.1 : ℂ) * ((gs r).1 : ℂ) / (N₀ : ℂ)) * Complex.I := by ring
      have h2 : -Complex.I * (2 * (Real.pi : ℂ) * (j.1 : ℂ) * ((gs r).1 : ℂ) / (N₀ : ℂ)) =
          -(2 * (Real.pi : ℂ) * (j.1 : ℂ) * ((gs r).1 : ℂ) / (N₀ : ℂ)) * Complex.I := by ring
      rw [h1, h2]; ring
    have hrearrange : ∑ r : Fin ℓ, ∑ x : Fin N₀,
        (((v ⟨(x.1 + (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ : ℂ) +
          (v ⟨(x.1 + N₀ - (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ : ℂ)) * ω j.1 x.1) =
        (∑ r : Fin ℓ, (2 * (Real.cos (2 * Real.pi * (j.1 : ℝ) * ((gs r).1 : ℝ) / (N₀ : ℝ)) : ℂ))) * dft v j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => hinner r
    have hstep_r : ∑ r : Fin ℓ, ∑ x : Fin N₀,
        ((2 * (ℓ : ℂ))⁻¹ * ((v ⟨(x.1 + (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ : ℂ) +
          (v ⟨(x.1 + N₀ - (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ : ℂ)) * ω j.1 x.1) =
        (2 * (ℓ : ℂ))⁻¹ * ((∑ r : Fin ℓ, (2 * (Real.cos (2 * Real.pi * (j.1 : ℝ) * ((gs r).1 : ℝ) / (N₀ : ℝ)) : ℂ))) * dft v j) := by
      rw [← hrearrange, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    -- Finish `hdft_P`
    have hgoal_eq : ∑ r : Fin ℓ, ∑ x : Fin N₀,
        (2 * (ℓ : ℂ))⁻¹ * (((v ⟨(x.1 + (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ : ℂ) +
          (v ⟨(x.1 + N₀ - (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ : ℂ)) * ω j.1 x.1) =
        (cayleyEig N₀ ℓ gs j.1 : ℂ) * dft v j := by
      have hrew : ∑ r : Fin ℓ, ∑ x : Fin N₀,
          (2 * (ℓ : ℂ))⁻¹ * (((v ⟨(x.1 + (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ : ℂ) +
            (v ⟨(x.1 + N₀ - (gs r).1) % N₀, Nat.mod_lt _ (by omega)⟩ : ℂ)) * ω j.1 x.1) =
          (2 * (ℓ : ℂ))⁻¹ * ((∑ r : Fin ℓ, (2 * (Real.cos (2 * Real.pi * (j.1 : ℝ) * ((gs r).1 : ℝ) / (N₀ : ℝ)) : ℂ))) * dft v j) := by
        simpa only [mul_assoc] using hstep_r
      rw [hrew, cayleyEig]
      push_cast
      rw [← Finset.mul_sum]
      have hℓne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hℓne]
    exact hgoal_eq
  -- Finish via Parseval + `dft v 0 = 0`
  have hdft0 : dft v ⟨0, by omega⟩ = 0 := by
    simp only [dft, ω]
    have hterm : ∀ x : Fin N₀,
        (v x : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * ((0 : ℕ) : ℝ) * (x.1 : ℝ) / (N₀ : ℝ))) = (v x : ℂ) := by
      intro x; simp
    simp_rw [hterm]
    exact_mod_cast hv
  have hbound : ∑ j : Fin N₀, Complex.normSq (dft ((cayleyMatrix N₀ ℓ gs).mulVec v) j) ≤
      lam ^ 2 * ∑ j : Fin N₀, Complex.normSq (dft v j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [hdft_P j, map_mul, Complex.normSq_ofReal]
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq, hdft0, map_zero, mul_zero, mul_zero]
    · have hj_mem : j.1 ∈ Finset.Icc 1 (N₀ - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle := heig j.1 hj_mem
      have hsq : (cayleyEig N₀ ℓ gs j.1) ^ 2 ≤ lam ^ 2 := by
        rw [← sq_abs (cayleyEig N₀ ℓ gs j.1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      have : cayleyEig N₀ ℓ gs j.1 * cayleyEig N₀ ℓ gs j.1 = (cayleyEig N₀ ℓ gs j.1) ^ 2 := (sq _).symm
      rw [this]
      exact mul_le_mul_of_nonneg_right hsq (Complex.normSq_nonneg _)
  rw [hparseval, hparseval] at hbound
  nlinarith

/-! ### Lemma 6: Symmetrized `2 × 2` Transfer-Matrix Walk Bound -/

/-- Larger eigenvalue `ρ(T)` of the `2 × 2` transfer matrix `T = [[M, σ], [λσ, λB]]`. -/
def transferRho (M σ lam B : ℝ) : ℝ :=
  (M + lam * B + Real.sqrt ((M - lam * B) ^ 2 + 4 * lam * σ ^ 2)) / 2

/-- **Lemma 6 (Eigenvalue Upper Bound: `ρ(T) ≤ (1 + 2ν) M`).** -/
theorem lemma6_rho_le {M σ lam B ν : ℝ} (hM : 0 < M) (hlam : 0 < lam)
    (hvar : σ ^ 2 ≤ B * M - M ^ 2) (hν1 : lam * B / M ≤ ν) (hν2 : ν ≤ 1 / 2) :
    transferRho M σ lam B ≤ (1 + 2 * ν) * M := by
  have hB : M ≤ B := by
    have : 0 ≤ B * M - M ^ 2 := le_trans (sq_nonneg σ) hvar
    nlinarith
  have hlamB_lt_M : lam * B < M := by
    have h1 : lam * B ≤ ν * M := (div_le_iff₀ hM).mp hν1
    nlinarith
  have hdiff_pos : 0 < M - lam * B := by linarith
  -- `√((M - λB)² + 4λσ²) ≤ (M - λB) + 2λσ² / (M - λB)`
  have hsqrt_le : Real.sqrt ((M - lam * B) ^ 2 + 4 * lam * σ ^ 2) ≤
      (M - lam * B) + 2 * lam * σ ^ 2 / (M - lam * B) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hne : M - lam * B ≠ 0 := hdiff_pos.ne'
    have hsq : ((M - lam * B) + 2 * lam * σ ^ 2 / (M - lam * B)) ^ 2 =
        (M - lam * B) ^ 2 + 4 * lam * σ ^ 2 + (2 * lam * σ ^ 2 / (M - lam * B)) ^ 2 := by
      field_simp [hne]; ring
    rw [hsq]
    linarith [sq_nonneg (2 * lam * σ ^ 2 / (M - lam * B))]
  have hstep1 : transferRho M σ lam B ≤ M + lam * σ ^ 2 / (M - lam * B) := by
    rw [transferRho]
    have hdiv : 2 * lam * σ ^ 2 / (M - lam * B) / 2 = lam * σ ^ 2 / (M - lam * B) := by ring
    linarith [hsqrt_le, hdiv]
  have hstep2 : M + lam * σ ^ 2 / (M - lam * B) ≤ M / (1 - ν) := by
    have h1ν : 0 < 1 - ν := by linarith
    have hσ_le : σ ^ 2 ≤ B * M := by nlinarith [sq_nonneg M]
    have hnum : lam * σ ^ 2 ≤ lam * B * M := by nlinarith
    have hfrac : M + lam * σ ^ 2 / (M - lam * B) ≤ M + lam * B * M / (M - lam * B) := by
      linarith [div_le_div_of_nonneg_right hnum hdiff_pos.le]
    have hcomb : M + lam * B * M / (M - lam * B) = M ^ 2 / (M - lam * B) := by
      field_simp [hdiff_pos.ne']; ring
    have hden_ge : M * (1 - ν) ≤ M - lam * B := by
      have : lam * B ≤ ν * M := (div_le_iff₀ hM).mp hν1
      nlinarith
    have hdiv_le : M ^ 2 / (M - lam * B) ≤ M ^ 2 / (M * (1 - ν)) :=
      div_le_div_of_nonneg_left (sq_nonneg M) (mul_pos hM h1ν) hden_ge
    have hsimp : M ^ 2 / (M * (1 - ν)) = M / (1 - ν) := by
      field_simp [hM.ne', h1ν.ne']
    linarith
  have hstep3 : M / (1 - ν) ≤ (1 + 2 * ν) * M := by
    have h1ν : 0 < 1 - ν := by linarith
    rw [div_le_iff₀ h1ν]
    have hν0 : 0 ≤ ν := le_trans (div_nonneg (mul_nonneg hlam.le (by linarith)) hM.le) hν1
    have h1 : 1 ≤ (1 + 2 * ν) * (1 - ν) := by nlinarith
    nlinarith [hM, h1]
  linarith

/-- Helper: `2 × 2` symmetrized transfer matrix norm bound via exact sum-of-squares identity. -/
lemma symmetrized_2x2_norm_le {M σ lam B x y : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hB : 0 ≤ B) (hvar : σ ^ 2 ≤ B * M - M ^ 2) :
    (M * x + Real.sqrt lam * σ * y) ^ 2 + (Real.sqrt lam * σ * x + lam * B * y) ^ 2 ≤
      (transferRho M σ lam B) ^ 2 * (x ^ 2 + y ^ 2) := by
  set L := lam * B
  set c := Real.sqrt lam * σ
  set ρ := transferRho M σ lam B
  have hsq_lam : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam.le
  have hc2 : c ^ 2 = lam * σ ^ 2 := by rw [mul_pow, hsq_lam]
  have hdisc_nn : 0 ≤ (M - L) ^ 2 + 4 * lam * σ ^ 2 := by positivity
  have hchar : (ρ - M) * (ρ - L) = c ^ 2 := by
    rw [hc2]
    have hsq := Real.sq_sqrt hdisc_nn
    simp only [ρ, transferRho, L]
    nlinarith [hsq]
  have hα_nn : 0 ≤ ρ - M := by
    set S := Real.sqrt ((M - lam * B) ^ 2 + 4 * lam * σ ^ 2)
    have h1 : |M - lam * B| ≤ S := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg σ])
    have h2 : M - lam * B ≤ |M - lam * B| := le_abs_self _
    change 0 ≤ (M + lam * B + S) / 2 - M
    linarith
  have hβ_nn : 0 ≤ ρ - L := by
    set S := Real.sqrt ((M - lam * B) ^ 2 + 4 * lam * σ ^ 2)
    have h1 : |M - lam * B| ≤ S := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg σ])
    have h2 : -(M - lam * B) ≤ |M - lam * B| := neg_le_abs _
    change 0 ≤ (M + lam * B + S) / 2 - lam * B
    linarith
  -- Exact identity: `ρ²(x² + y²) - ((Mx + cy)² + (cx + Ly)²) = (M + L)((ρ - M)x² - 2cxy + (ρ - L)y²)`
  have hid : ρ ^ 2 * (x ^ 2 + y ^ 2) - ((M * x + c * y) ^ 2 + (c * x + L * y) ^ 2) =
      (M + L) * ((ρ - M) * x ^ 2 - 2 * c * x * y + (ρ - L) * y ^ 2) := by
    have hρ2 : ρ ^ 2 = (M + L) * ρ - (M * L - c ^ 2) := by linarith [hchar]
    nlinarith [hρ2]
  have hquad_nn : 0 ≤ (ρ - M) * x ^ 2 - 2 * c * x * y + (ρ - L) * y ^ 2 := by
    have hsq_ab : (Real.sqrt (ρ - M) * Real.sqrt (ρ - L)) ^ 2 = c ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hα_nn, Real.sq_sqrt hβ_nn, hchar]
    have hab_abs : Real.sqrt (ρ - M) * Real.sqrt (ρ - L) = |c| := by
      have h1 : 0 ≤ Real.sqrt (ρ - M) * Real.sqrt (ρ - L) := by positivity
      have h2 := congrArg Real.sqrt hsq_ab
      rwa [Real.sqrt_sq h1, Real.sqrt_sq_eq_abs] at h2
    have hcs : 2 * c * x * y ≤ 2 * (Real.sqrt (ρ - M) * |x|) * (Real.sqrt (ρ - L) * |y|) := by
      calc 2 * c * x * y ≤ |2 * c * x * y| := le_abs_self _
        _ = 2 * |c| * |x| * |y| := by simp [abs_mul]
        _ = 2 * (Real.sqrt (ρ - M) * Real.sqrt (ρ - L)) * |x| * |y| := by rw [hab_abs]
        _ = 2 * (Real.sqrt (ρ - M) * |x|) * (Real.sqrt (ρ - L) * |y|) := by ring
    have hsq_nn : 0 ≤ (Real.sqrt (ρ - M) * |x| - Real.sqrt (ρ - L) * |y|) ^ 2 := sq_nonneg _
    have h1 : (Real.sqrt (ρ - M) * |x|) ^ 2 = (ρ - M) * x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hα_nn, sq_abs]
    have h2 : (Real.sqrt (ρ - L) * |y|) ^ 2 = (ρ - L) * y ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hβ_nn, sq_abs]
    nlinarith [hsq_nn, h1, h2, hcs]
  have hML : 0 ≤ M + L := by positivity
  nlinarith [hid, mul_nonneg hML hquad_nn]

/-- Iterated contraction of `P^s` on `1^⊥`: if `P` is symmetric stochastic with `‖P|_{1^⊥}‖_2 ≤ λ`,
    then for any `s ≥ 1` and `v ⊥ 1`, `P^s v ⊥ 1` and `‖P^s v‖_2^2 ≤ λ^2 ‖v‖_2^2`. -/
lemma stochastic_pow_contract {N₀ : ℕ} (P : Matrix (Fin N₀) (Fin N₀) ℝ)
    (hsym : P.transpose = P) (hstoc : ∀ x, ∑ y : Fin N₀, P x y = 1)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hspec : ∀ v : Fin N₀ → ℝ, ∑ x : Fin N₀, v x = 0 →
      ∑ x : Fin N₀, (P.mulVec v x) ^ 2 ≤ lam ^ 2 * ∑ x : Fin N₀, (v x) ^ 2)
    (s : ℕ) (hs : 1 ≤ s) (v : Fin N₀ → ℝ) (hv : ∑ x : Fin N₀, v x = 0) :
    (∑ x : Fin N₀, ((P ^ s).mulVec v x) = 0) ∧
    ∑ x : Fin N₀, ((P ^ s).mulVec v x) ^ 2 ≤ lam ^ 2 * ∑ x : Fin N₀, (v x) ^ 2 := by
  have hsum_P : ∀ u : Fin N₀ → ℝ, ∑ x : Fin N₀, P.mulVec u x = ∑ y : Fin N₀, u y := by
    intro u
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    have hcol : ∑ x : Fin N₀, P x y = 1 := by
      have : ∀ x, P x y = P y x := fun x => by
        have := congrFun (congrFun hsym y) x; simpa [Matrix.transpose_apply] using this
      simp_rw [this]; exact hstoc y
    rw [hcol, one_mul]
  induction s with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [pow_one]
      exact ⟨by rw [hsum_P, hv], hspec v hv⟩
    | succ m =>
      obtain ⟨hsum_k, hnorm_k⟩ := ih (Nat.succ_le_succ (Nat.zero_le m))
      have hmul : (P ^ (m + 2)).mulVec v = P.mulVec ((P ^ (m + 1)).mulVec v) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hmul]
      refine ⟨by rw [hsum_P, hsum_k], ?_⟩
      calc ∑ x : Fin N₀, (P.mulVec ((P ^ (m + 1)).mulVec v) x) ^ 2
          ≤ lam ^ 2 * ∑ x : Fin N₀, ((P ^ (m + 1)).mulVec v x) ^ 2 := hspec _ hsum_k
        _ ≤ lam ^ 2 * (lam ^ 2 * ∑ x : Fin N₀, (v x) ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm_k (sq_nonneg lam)
        _ ≤ 1 * (lam ^ 2 * ∑ x : Fin N₀, (v x) ^ 2) := by
            apply mul_le_mul_of_nonneg_right
            · nlinarith
            · exact mul_nonneg (sq_nonneg lam) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = lam ^ 2 * ∑ x : Fin N₀, (v x) ^ 2 := one_mul _

/-- Helper: apply a sequence of diagonal matrices `A_t` and Markov powers `P^{s_t}` to `u₀`. -/
def walkVec {N₀ : ℕ} (P : Matrix (Fin N₀) (Fin N₀) ℝ) :
    (w : ℕ) → (Fin w → Fin N₀ → ℝ) → (Fin w → ℕ) → (Fin N₀ → ℝ) → (Fin N₀ → ℝ)
  | 0, _, _, v => v
  | w + 1, A, s, v =>
    let v' := walkVec P w (fun i => A i.castSucc) (fun i => s i.castSucc) v
    let Av := fun x => A (Fin.last w) x * v' x
    if s (Fin.last w) = 0 then Av else (P ^ s (Fin.last w)).mulVec Av

/-- **Lemma 6 (Symmetrized `2 × 2` Transfer-Matrix Walk Bound — `lem:walk-matrix`).**
    For any symmetric stochastic matrix `P` with `‖P|_{1^⊥}‖_2 ≤ λ ∈ (0, 1)`, diagonal matrices
    `A_1, ..., A_w` with entries in `[0, B]`, common mean `M > 0`, and variance `≤ σ^2 ≤ BM - M^2`,
    and positive step gaps `s_1, ..., s_{w-1} ≥ 1` (with `s_w = 0` at the final step):
    `⟨u₀, A_w P^{s_{w-1}} ⋯ P^{s_1} A_1 u₀⟩ ≤ ρ(T)^w`. -/
theorem lemma6_walk_matrix {N₀ w : ℕ} (hN₀ : 0 < N₀)
    (P : Matrix (Fin N₀) (Fin N₀) ℝ)
    (hsym : P.transpose = P) (hstoc : ∀ x, ∑ y : Fin N₀, P x y = 1)
    {lam M B σ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hM : 0 < M) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hvar_le : σ ^ 2 ≤ B * M - M ^ 2)
    (hspec : ∀ v : Fin N₀ → ℝ, ∑ x : Fin N₀, v x = 0 →
      ∑ x : Fin N₀, (P.mulVec v x) ^ 2 ≤ lam ^ 2 * ∑ x : Fin N₀, (v x) ^ 2)
    (A : Fin w → Fin N₀ → ℝ)
    (hA_nn : ∀ t x, 0 ≤ A t x) (hA_le : ∀ t x, A t x ≤ B)
    (hA_mean : ∀ t, ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, A t x = M)
    (hA_var : ∀ t, ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, (A t x - M) ^ 2 ≤ σ ^ 2)
    (s : Fin w → ℕ)
    (hs_pos : ∀ i : Fin w, i.1 + 1 < w → 1 ≤ s i) :
    let u₀ : Fin N₀ → ℝ := fun _ => (Real.sqrt (N₀ : ℝ))⁻¹
    let v_end := walkVec P w A s u₀
    |∑ x : Fin N₀, u₀ x * v_end x| ≤ (transferRho M σ lam B) ^ w := by
  intro u₀ v_end
  have hNpos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hsqN : (Real.sqrt (N₀ : ℝ)) ^ 2 = (N₀ : ℝ) := Real.sq_sqrt hNpos.le
  -- Inductively bound the weighted `D_sim`-norm `a^2 + λ⁻¹ b^2 ≤ ρ(T)^{2k}` for every prefix!
  -- Actually, at the very last step `s (Fin.last _)` might be 0 (no `P` after the last `A`),
  -- while for earlier steps `s i ≥ 1` gives a factor `λ` on the `⊥` component!
  -- Even simpler: prove for ALL `v : Fin N₀ → ℝ` that after applying `A_t`:
  -- `|⟨u₀, A_t v⟩| ≤ M |a| + σ b` and `‖(A_t v)_⊥‖_2 ≤ σ |a| + B b`!
  -- And if `s_t ≥ 1`, after `P^{s_t}`: `a' = a_after_A`, `b' ≤ λ b_after_A`,
  -- so `a'^2 + λ⁻¹ b'^2 ≤ (M |a| + σ b)^2 + λ (σ |a| + B b)^2 = (M |a| + √λ σ (λ^{-1/2} b))^2 + (√λ σ |a| + λ B (λ^{-1/2} b))^2 ≤ ρ^2 (a^2 + λ⁻¹ b^2)`!
  -- And at the final step (even if `s = 0`): `|⟨u₀, A_w v⟩| ≤ M |a| + σ b`
  -- Wait: `(M |a| + σ b)^2 ≤ (M |a| + σ b)^2 + λ (σ |a| + B b)^2 ≤ ρ^2 (a^2 + λ⁻¹ b^2)` STILL HOLDS!
  -- So we ONLY need `a^2 + λ⁻¹ b^2 ≤ ρ^{2k}` for `k < w`, and for `k = w` we just take `|a_w| ≤ √(a_w^2) ≤ ρ^w`!
  -- Let's prove the one-step decomposition lemma first:
  have hdecomp : ∀ (v : Fin N₀ → ℝ) (t : Fin w),
      let a := ∑ x : Fin N₀, u₀ x * v x
      let vperp : Fin N₀ → ℝ := fun x => v x - a * u₀ x
      let b := Real.sqrt (∑ x : Fin N₀, (vperp x) ^ 2)
      let Av : Fin N₀ → ℝ := fun x => A t x * v x
      let a' := ∑ x : Fin N₀, u₀ x * Av x
      let Avperp : Fin N₀ → ℝ := fun x => Av x - a' * u₀ x
      |a'| ≤ M * |a| + σ * b ∧
      Real.sqrt (∑ x : Fin N₀, (Avperp x) ^ 2) ≤ σ * |a| + B * b := by
    intro v t a vperp b Av a' Avperp
    have hu0_sq : ∑ x : Fin N₀, (u₀ x) ^ 2 = 1 := by
      simp only [u₀, inv_pow, hsqN, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hNpos.ne']
    have hvperp_orth : ∑ x : Fin N₀, u₀ x * vperp x = 0 := by
      simp only [vperp, mul_sub, Finset.sum_sub_distrib]
      have : ∑ x : Fin N₀, u₀ x * (a * u₀ x) = a * ∑ x : Fin N₀, (u₀ x) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [this, hu0_sq, mul_one, sub_self]
    have hvperp_sum0 : ∑ x : Fin N₀, vperp x = 0 := by
      have h1 : (Real.sqrt (N₀ : ℝ))⁻¹ * ∑ x : Fin N₀, vperp x = 0 := by
        simpa [u₀, Finset.mul_sum] using hvperp_orth
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hNpos).ne')
    -- Bound on `‖(A t - M) u₀‖_2 ≤ σ`
    have hAu0_perp : ∑ x : Fin N₀, ((A t x - M) * u₀ x) ^ 2 ≤ σ ^ 2 := by
      have h1 : ∑ x : Fin N₀, ((A t x - M) * u₀ x) ^ 2 =
          ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, (A t x - M) ^ 2 := by
        simp only [u₀, mul_pow, inv_pow, hsqN, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1]; exact hA_var t
    constructor
    · -- `|a'| ≤ M |a| + σ b`
      have ha'_eq : a' = M * a + ∑ x : Fin N₀, ((A t x - M) * u₀ x) * vperp x := by
        have h1 : ∀ x : Fin N₀, u₀ x * (A t x * v x) =
            a * (A t x * (u₀ x) ^ 2) + ((A t x - M) * u₀ x) * vperp x + M * (u₀ x * vperp x) := by
          intro x; simp only [vperp]; ring
        simp only [a', Av, h1, Finset.sum_add_distrib, ← Finset.mul_sum, hvperp_orth, mul_zero,
          add_zero]
        congr 1
        have h2 : ∑ x : Fin N₀, A t x * (u₀ x) ^ 2 = M := by
          simp only [u₀, inv_pow, hsqN, mul_comm _ ((N₀ : ℝ)⁻¹)]
          rw [← Finset.mul_sum]
          exact hA_mean t
        rw [h2, mul_comm]
      rw [ha'_eq]
      have hcs : |∑ x : Fin N₀, ((A t x - M) * u₀ x) * vperp x| ≤ σ * b := by
        have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun x => (A t x - M) * u₀ x) vperp
        have hle : (∑ x : Fin N₀, ((A t x - M) * u₀ x) * vperp x) ^ 2 ≤ (σ * b) ^ 2 := by
          calc (∑ x : Fin N₀, ((A t x - M) * u₀ x) * vperp x) ^ 2
              ≤ (∑ x : Fin N₀, ((A t x - M) * u₀ x) ^ 2) * (∑ x : Fin N₀, (vperp x) ^ 2) := hcs2
            _ ≤ σ ^ 2 * (∑ x : Fin N₀, (vperp x) ^ 2) :=
                mul_le_mul_of_nonneg_right hAu0_perp (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            _ = (σ * b) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hnn : 0 ≤ σ * b := mul_nonneg hσ (Real.sqrt_nonneg _)
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt hle
      calc |M * a + ∑ x : Fin N₀, ((A t x - M) * u₀ x) * vperp x|
          ≤ |M * a| + |∑ x : Fin N₀, ((A t x - M) * u₀ x) * vperp x| := abs_add_le _ _
        _ = M * |a| + |∑ x : Fin N₀, ((A t x - M) * u₀ x) * vperp x| := by
            rw [abs_mul, abs_of_pos hM]
        _ ≤ M * |a| + σ * b := by linarith
    · -- `‖(Av)_⊥‖_2 ≤ σ |a| + B b`
      -- Since `Avperp` is the orthogonal projection of `Av - M * a * u₀` onto `u₀^⊥`,
      -- `‖Avperp‖_2 ≤ ‖Av - M * a * u₀‖_2 = ‖a * (A t - M) u₀ + A t vperp‖_2 ≤ |a| ‖(A t - M) u₀‖_2 + ‖A t vperp‖_2 ≤ σ |a| + B b`!
      let w1 : Fin N₀ → ℝ := fun x => a * ((A t x - M) * u₀ x)
      let w2 : Fin N₀ → ℝ := fun x => A t x * vperp x
      have hproj : ∑ x : Fin N₀, (Avperp x) ^ 2 ≤ ∑ x : Fin N₀, (w1 x + w2 x) ^ 2 := by
        have hdiff : ∀ x : Fin N₀, w1 x + w2 x = Avperp x + (a' - M * a) * u₀ x := by
          intro x; simp only [w1, w2, Avperp, Av, vperp]; ring
        have horth' : ∑ x : Fin N₀, Avperp x * u₀ x = 0 := by
          simp only [Avperp, sub_mul, Finset.sum_sub_distrib]
          have : ∑ x : Fin N₀, a' * u₀ x * u₀ x = a' * ∑ x : Fin N₀, (u₀ x) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          rw [this, hu0_sq, mul_one]
          have : ∑ x : Fin N₀, Av x * u₀ x = a' := by
            simp only [a']; refine Finset.sum_congr rfl fun x _ => mul_comm _ _
          rw [this, sub_self]
        have hexp : ∑ x : Fin N₀, (w1 x + w2 x) ^ 2 =
            ∑ x : Fin N₀, (Avperp x) ^ 2 + (a' - M * a) ^ 2 := by
          simp_rw [hdiff, add_sq, Finset.sum_add_distrib]
          have hcross : ∑ x : Fin N₀, 2 * Avperp x * ((a' - M * a) * u₀ x) = 0 := by
            have hfac : ∑ x : Fin N₀, 2 * Avperp x * ((a' - M * a) * u₀ x) =
                2 * (a' - M * a) * ∑ x : Fin N₀, Avperp x * u₀ x := by
              conv_rhs => rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
            rw [hfac, horth', mul_zero]
          have hlast : ∑ x : Fin N₀, ((a' - M * a) * u₀ x) ^ 2 = (a' - M * a) ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum, hu0_sq, mul_one]
          rw [hcross, add_zero, hlast]
        linarith [sq_nonneg (a' - M * a)]
      -- Triangle inequality `‖w1 + w2‖_2 ≤ ‖w1‖_2 + ‖w2‖_2`
      have hw1 : ∑ x : Fin N₀, (w1 x) ^ 2 ≤ (σ * |a|) ^ 2 := by
        have h1 : ∑ x : Fin N₀, (w1 x) ^ 2 = a ^ 2 * ∑ x : Fin N₀, ((A t x - M) * u₀ x) ^ 2 := by
          simp only [w1, mul_pow, ← Finset.mul_sum]
        rw [h1]
        calc a ^ 2 * ∑ x : Fin N₀, ((A t x - M) * u₀ x) ^ 2
            ≤ a ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_left hAu0_perp (sq_nonneg a)
          _ = (σ * |a|) ^ 2 := by rw [mul_pow, sq_abs]; ring
      have hw2 : ∑ x : Fin N₀, (w2 x) ^ 2 ≤ (B * b) ^ 2 := by
        calc ∑ x : Fin N₀, (A t x * vperp x) ^ 2
            ≤ ∑ x : Fin N₀, B ^ 2 * (vperp x) ^ 2 := by
              apply Finset.sum_le_sum
              intro x _
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (hA_nn t x) (hA_le t x) 2) (sq_nonneg _)
          _ = B ^ 2 * ∑ x : Fin N₀, (vperp x) ^ 2 := by rw [← Finset.mul_sum]
          _ = (B * b) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have htri : ∑ x : Fin N₀, (w1 x + w2 x) ^ 2 ≤ (σ * |a| + B * b) ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w1 w2
        have hcross_sq : (∑ x : Fin N₀, w1 x * w2 x) ^ 2 ≤ ((σ * |a|) * (B * b)) ^ 2 := by
          calc (∑ x : Fin N₀, w1 x * w2 x) ^ 2
              ≤ (∑ x : Fin N₀, (w1 x) ^ 2) * (∑ x : Fin N₀, (w2 x) ^ 2) := hcs
            _ ≤ (σ * |a|) ^ 2 * (B * b) ^ 2 :=
                mul_le_mul hw1 hw2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
            _ = ((σ * |a|) * (B * b)) ^ 2 := by ring
        have hcross : ∑ x : Fin N₀, w1 x * w2 x ≤ (σ * |a|) * (B * b) := by
          have hnn : 0 ≤ (σ * |a|) * (B * b) := by positivity
          have := Real.sqrt_le_sqrt hcross_sq
          rw [Real.sqrt_sq hnn] at this
          exact le_trans (le_abs_self _) (by rwa [← Real.sqrt_sq_eq_abs])
        have hexp : ∑ x : Fin N₀, (w1 x + w2 x) ^ 2 =
            (∑ x : Fin N₀, (w1 x) ^ 2) + 2 * (∑ x : Fin N₀, w1 x * w2 x) + (∑ x : Fin N₀, (w2 x) ^ 2) := by
          simp_rw [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; congr 1; refine Finset.sum_congr rfl fun x _ => by ring
        nlinarith [hexp, hw1, hw2, hcross]
      have hnn : 0 ≤ σ * |a| + B * b := by positivity
      calc Real.sqrt (∑ x : Fin N₀, (Avperp x) ^ 2)
          ≤ Real.sqrt ((σ * |a| + B * b) ^ 2) := Real.sqrt_le_sqrt (le_trans hproj htri)
        _ = σ * |a| + B * b := Real.sqrt_sq hnn
  -- Now prove by induction on `k ≤ w`:
  -- For `k < w`, `a_k^2 + λ⁻¹ b_k^2 ≤ ρ^{2k}`, and for `k = w`, `|a_w| ≤ ρ^w`.
  have hρ_pos : 0 < transferRho M σ lam B := by
    rw [transferRho]
    have : 0 ≤ Real.sqrt ((M - lam * B) ^ 2 + 4 * lam * σ ^ 2) := Real.sqrt_nonneg _
    have : 0 ≤ lam * B := mul_nonneg hlam0.le hB
    linarith
  have hmain : ∀ (k : ℕ) (hk : k ≤ w),
      let vk := walkVec P k (fun i => A ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
          (fun i => s ⟨i.1, lt_of_lt_of_le i.2 hk⟩) u₀
      let ak := ∑ x : Fin N₀, u₀ x * vk x
      let bk := Real.sqrt (∑ x : Fin N₀, (vk x - ak * u₀ x) ^ 2)
      (k < w → ak ^ 2 + lam⁻¹ * bk ^ 2 ≤ (transferRho M σ lam B) ^ (2 * k)) ∧
      |ak| ≤ (transferRho M σ lam B) ^ k := by
    intro k hk
    induction k with
    | zero =>
      intro vk ak bk
      have hvk : vk = u₀ := rfl
      have hak : ak = 1 := by
        simp only [ak, hvk, u₀, ← sq, inv_pow, hsqN, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']
      have hbk : bk = 0 := by
        simp [bk, hvk, hak]
      rw [hak, hbk]
      simp
    | succ k ih =>
      intro vk ak bk
      obtain ⟨ih_norm, _⟩ := ih (Nat.le_of_succ_le hk)
      have hk_lt : k < w := Nat.lt_of_succ_le hk
      have hprev := ih_norm hk_lt
      set vprev := walkVec P k (fun i => A ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩)
          (fun i => s ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) u₀
      set aprev := ∑ x : Fin N₀, u₀ x * vprev x
      set bprev := Real.sqrt (∑ x : Fin N₀, (vprev x - aprev * u₀ x) ^ 2)
      have hstep := hdecomp vprev ⟨k, hk_lt⟩
      set Av : Fin N₀ → ℝ := fun x => A ⟨k, hk_lt⟩ x * vprev x
      set a' := ∑ x : Fin N₀, u₀ x * Av x
      set b' := Real.sqrt (∑ x : Fin N₀, (Av x - a' * u₀ x) ^ 2)
      -- Note `vk` is either `Av` (if `s ⟨k, hk_lt⟩ = 0`) or `(P ^ s ⟨k, hk_lt⟩).mulVec Av`
      have hsum_P_u0 : ∀ (m : ℕ) (u : Fin N₀ → ℝ),
          ∑ x : Fin N₀, u₀ x * ((P ^ m).mulVec u x) = ∑ x : Fin N₀, u₀ x * u x := by
        intro m u
        simp only [u₀, ← Finset.mul_sum]
        congr 1
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          have hsum_P : ∀ w : Fin N₀ → ℝ, ∑ x : Fin N₀, P.mulVec w x = ∑ y : Fin N₀, w y := by
            intro w
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.sum_mul]
            have hcol : ∑ x : Fin N₀, P x y = 1 := by
              have : ∀ x, P x y = P y x := fun x => by
                have := congrFun (congrFun hsym y) x; simpa [Matrix.transpose_apply] using this
              simp_rw [this]; exact hstoc y
            rw [hcol, one_mul]
          rw [hsum_P, ihm]
      have hak_eq : ak = a' := by
        dsimp only [ak, vk, walkVec]
        split_ifs with hs0
        · rfl
        · exact hsum_P_u0 _ Av
      -- Applying `symmetrized_2x2_norm_le` to `x = |aprev|`, `y = lam^{-1/2} * bprev`
      have h2x2 := symmetrized_2x2_norm_le (x := |aprev|) (y := (Real.sqrt lam)⁻¹ * bprev)
        hM hlam0 hB hvar_le
      have hsq_lam : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam0.le
      have hy_sq : ((Real.sqrt lam)⁻¹ * bprev) ^ 2 = lam⁻¹ * bprev ^ 2 := by
        rw [mul_pow, inv_pow, hsq_lam]
      have hterm1 : M * |aprev| + Real.sqrt lam * σ * ((Real.sqrt lam)⁻¹ * bprev) =
          M * |aprev| + σ * bprev := by
        have hne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam0).ne'
        field_simp [hne]
      have hterm2 : (Real.sqrt lam * σ * |aprev| + lam * B * ((Real.sqrt lam)⁻¹ * bprev)) ^ 2 =
          lam * (σ * |aprev| + B * bprev) ^ 2 := by
        have hne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam0).ne'
        have : Real.sqrt lam * σ * |aprev| + lam * B * ((Real.sqrt lam)⁻¹ * bprev) =
            Real.sqrt lam * (σ * |aprev| + B * bprev) := by
          field_simp [hne]; rw [hsq_lam]; ring
        rw [this, mul_pow, hsq_lam]
      rw [hterm1, hterm2, sq_abs, hy_sq] at h2x2
      have hstep_bound : (M * |aprev| + σ * bprev) ^ 2 + lam * (σ * |aprev| + B * bprev) ^ 2 ≤
          (transferRho M σ lam B) ^ (2 * (k + 1)) := by
        calc (M * |aprev| + σ * bprev) ^ 2 + lam * (σ * |aprev| + B * bprev) ^ 2
            ≤ (transferRho M σ lam B) ^ 2 * (aprev ^ 2 + lam⁻¹ * bprev ^ 2) := h2x2
          _ ≤ (transferRho M σ lam B) ^ 2 * (transferRho M σ lam B) ^ (2 * k) :=
              mul_le_mul_of_nonneg_left hprev (sq_nonneg _)
          _ = (transferRho M σ lam B) ^ (2 * (k + 1)) := by
              rw [← pow_add]; congr 1; ring
      constructor
      · intro hk1_lt
        have hs_ge1 : 1 ≤ s ⟨k, hk_lt⟩ := hs_pos ⟨k, hk_lt⟩ hk1_lt
        have hs_ne0 : s ⟨k, hk_lt⟩ ≠ 0 := by omega
        -- Since `s ≥ 1`, `vk = (P ^ s).mulVec Av`, so `bk ≤ lam * b'`!
        have hbk_le : bk ^ 2 ≤ lam ^ 2 * b' ^ 2 := by
          have hvk_eq : vk = (P ^ s ⟨k, hk_lt⟩).mulVec Av := by
            dsimp only [vk, walkVec, Fin.last, Fin.castSucc]
            rw [if_neg hs_ne0]
            rfl
          have hP_u0 : (P ^ s ⟨k, hk_lt⟩).mulVec u₀ = u₀ := by
            have hP1 : P.mulVec u₀ = u₀ := by
              ext x; simp only [Matrix.mulVec, dotProduct, u₀, ← Finset.sum_mul, hstoc x, one_mul]
            induction (s ⟨k, hk_lt⟩) with
            | zero => simp
            | succ m ihm => rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, hP1]
          have hperp_eq : (fun x => vk x - ak * u₀ x) =
              (P ^ s ⟨k, hk_lt⟩).mulVec (fun x => Av x - a' * u₀ x) := by
            have hsmul : (fun x => Av x - a' * u₀ x) = Av - a' • u₀ := rfl
            have hsmul2 : (fun x => vk x - ak * u₀ x) = vk - ak • u₀ := rfl
            rw [hsmul, hsmul2, hvk_eq, hak_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hP_u0]
          have hAvperp_sum0 : ∑ x : Fin N₀, (Av x - a' * u₀ x) = 0 := by
            have h1 : (Real.sqrt (N₀ : ℝ))⁻¹ * ∑ x : Fin N₀, (Av x - a' * u₀ x) = 0 := by
              rw [Finset.mul_sum]
              have h2 : ∑ x : Fin N₀, u₀ x * (Av x - a' * u₀ x) = 0 := by
                simp only [mul_sub, Finset.sum_sub_distrib]
                have hu0_sq : ∑ x : Fin N₀, (u₀ x) ^ 2 = 1 := by
                  simp only [u₀, inv_pow, hsqN, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul]
                  field_simp [hNpos.ne']
                have : ∑ x : Fin N₀, u₀ x * (a' * u₀ x) = a' * ∑ x : Fin N₀, (u₀ x) ^ 2 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
                rw [this, hu0_sq, mul_one, sub_self]
              exact h2
            exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hNpos).ne')
          have hcont := (stochastic_pow_contract P hsym hstoc hlam0.le hlam1.le hspec
            (s ⟨k, hk_lt⟩) hs_ge1 (fun x => Av x - a' * u₀ x) hAvperp_sum0).2
          simp only [bk, b']
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          have hpt : ∀ x : Fin N₀, (vk x - ak * u₀ x) ^ 2 =
              ((P ^ s ⟨k, hk_lt⟩).mulVec (fun y => Av y - a' * u₀ y) x) ^ 2 := by
            intro x; rw [congrFun hperp_eq x]
          simp_rw [hpt]
          exact hcont
        have ha_sq : ak ^ 2 ≤ (M * |aprev| + σ * bprev) ^ 2 := by
          rw [hak_eq, ← sq_abs a']
          exact pow_le_pow_left₀ (abs_nonneg _) hstep.1 2
        have hb'_sq : b' ^ 2 ≤ (σ * |aprev| + B * bprev) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hstep.2 2
        have hlam_bk : lam⁻¹ * bk ^ 2 ≤ lam * (σ * |aprev| + B * bprev) ^ 2 := by
          calc lam⁻¹ * bk ^ 2 ≤ lam⁻¹ * (lam ^ 2 * b' ^ 2) :=
                mul_le_mul_of_nonneg_left hbk_le (inv_nonneg.mpr hlam0.le)
            _ = lam * b' ^ 2 := by field_simp [hlam0.ne']
            _ ≤ lam * (σ * |aprev| + B * bprev) ^ 2 :=
                mul_le_mul_of_nonneg_left hb'_sq hlam0.le
        linarith
      · -- `|ak| ≤ ρ^(k+1)`
        have ha_sq : ak ^ 2 ≤ (transferRho M σ lam B) ^ (2 * (k + 1)) := by
          have h1 : ak ^ 2 ≤ (M * |aprev| + σ * bprev) ^ 2 := by
            rw [hak_eq, ← sq_abs a']
            exact pow_le_pow_left₀ (abs_nonneg _) hstep.1 2
          have h2 : 0 ≤ lam * (σ * |aprev| + B * bprev) ^ 2 := by positivity
          linarith
        have hpow_eq : (transferRho M σ lam B) ^ (2 * (k + 1)) =
            ((transferRho M σ lam B) ^ (k + 1)) ^ 2 := by
          rw [← pow_mul, mul_comm]
        rw [hpow_eq] at ha_sq
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (pow_nonneg hρ_pos.le (k + 1))]
        exact Real.sqrt_le_sqrt ha_sq
  exact (hmain w le_rfl).2

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation
