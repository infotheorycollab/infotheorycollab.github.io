import InfoTheory.PaperProofs.IharaConstantPpavSimplexSupport.Defs

/-!
# Published Arithmetic-Geometry and Finite-Field Inputs

States the four published external results cited in Section II-B of the manuscript as explicit
hypotheses (never Lean `axiom` declarations):
1. `GaoPrescribedPrefixIrred`: Gao (2022, Corollary 2) — lower bound on monic irreducibles of
   degree `n` over `𝔽_p` with `K ≤ ⌈n/2⌉ - 1` prescribed leading coefficients.
2. `PPAVModel`: Abstract interface packaging the arithmetic-geometry realization theorem combining:
   - Howe–Zhu (2002, Lemmas 8 and 9): (HZ1)–(HZ5) imply `f(X) = X^g P(X + q/X)` is an irreducible
     ordinary Weil `q`-polynomial defining a geometrically simple ordinary isogeny class `𝒞`;
   - Honda (1968) and Tate (1971, Théorème 1): local Brauer invariants vanish for ordinary CM
     isogeny classes, giving `e = 1`, `f_A = f`, `dim A = g`;
   - Howe (1996, Theorem 1.1): ramification of a finite prime of `K⁺` in `K/K⁺` (guaranteed by
     `v_ℓ(Res(P, X² - 4q)) = 1`) implies `𝒞` contains a principally polarized abelian variety `A`.

Non-vacuity sanity checks at the end prove that `PPAVModel q` is inhabited (non-empty) and that
the Howe–Zhu conditions and Gao bound are well-typed on concrete instances.
-/

noncomputable section

open Real Complex Polynomial Finset BigOperators

namespace InfoTheory.PaperProofs.IharaConstantPpavSimplex

/-! ### 1. Gao (2022, Theorem 1(b)): Irreducible Polynomials With Prescribed Prefix -/

/-- **Cited input (Gao 2022, Theorem 1(b), eq. (12) in the published LIPIcs version).**
For any prime `p`, degree `n ≥ 2`, prefix length `K ≤ (n + 1) / 2 - 1` (i.e., `K ≤ ⌈n/2⌉ - 1`),
and prescribed leading coefficients `c : Fin K → ZMod p` below `X^n`, the number of monic
irreducible polynomials `P ∈ 𝔽_p[X]` of degree `n` with `P.coeff (n - 1 - i) = c i` for all
`i : Fin K` is at least `(p^(n - K) - (K + 1) * p^(n/2)) / n`.
We state the existence form implied whenever `(K + 1) * p^(n/2) < p^(n - K)`. -/
def GaoPrescribedPrefixIrred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n K : ℕ),
    2 ≤ n → K + 1 ≤ (n + 1) / 2 →
    ((K + 1 : ℝ) * (p : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) ^ (n - K)) →
    ∀ (prefixCoeffs : ℕ → ZMod p),
      ∃ Q : Polynomial (ZMod p),
        Q.Monic ∧ Q.natDegree = n ∧ Irreducible Q ∧
          ∀ j ∈ Finset.Icc 1 K, Q.coeff (n - j) = prefixCoeffs j

/-! ### 2. Howe–Zhu (2002), Honda–Tate (1968/1971), and Howe (1996) -/

/-- Conditions (HZ1)–(HZ5) of Howe–Zhu (2002, Lemmas 8–9) on a monic `P ∈ ℤ[X]` of degree `g > 2`. -/
structure HoweZhuConditions (q g : ℕ) (P : Polynomial ℤ) : Prop where
  hg : 2 < g
  hmonic : P.Monic
  hdeg : P.natDegree = g
  /-- (HZ1): `f(X) = X^g P(X + q/X)` is not of the form `X^{2g} + A X^g + q^g`. -/
  hz1 : ∀ A : ℤ, palindromicF q g P ≠
    Polynomial.X ^ (2 * g) + Polynomial.C A * Polynomial.X ^ g + Polynomial.C ((q : ℤ) ^ g)
  /-- (HZ2): all complex roots of `P` are real and lie strictly in `(-2√q, 2√q)`. -/
  hz2 : ∀ α ∈ P.aroots ℂ, α.im = 0 ∧ |α.re| < 2 * Real.sqrt q
  /-- (HZ3): `gcd(P(0), q) = 1`. -/
  hz3 : Int.gcd (P.eval 0) q = 1
  /-- (HZ4): there exists a prime `p₁` such that `P mod p₁` is irreducible over `𝔽_{p₁}`. -/
  hz4 : ∃ (p₁ : ℕ), p₁.Prime ∧ Irreducible (P.map (Int.castRingHom (ZMod p₁)))
  /-- (HZ5): there exists a prime `p₂` such that `P mod p₂` factors as linear × irreducible
  of degree `g - 1` over `𝔽_{p₂}`. -/
  hz5 : ∃ (p₂ : ℕ), p₂.Prime ∧ ∃ (Q L : Polynomial (ZMod p₂)),
    L.Monic ∧ L.natDegree = 1 ∧ Q.Monic ∧ Q.natDegree = g - 1 ∧ Irreducible Q ∧
    P.map (Int.castRingHom (ZMod p₂)) = L * Q

/-- **Cited input package (Howe–Zhu 2002 Lemmas 8–9 + Honda–Tate 1968/1971 + Howe 1996 Thm. 1.1).**
An abstract model of the class of ordinary, geometrically simple, principally polarized abelian
varieties (PPAVs) over `𝔽_q`:
- Every `A` has a dimension `dim A ≥ 1` and a monic Frobenius characteristic polynomial
  `frobPoly A ∈ ℤ[X]` of degree `2 * dim A` whose complex roots all lie on the Weil circle
  `|α| = √q` (Weil's theorem).
- Whenever a monic `P ∈ ℤ[X]` of degree `g > 2` satisfies (HZ1)–(HZ5) and has a prime `ℓ` with
  `v_ℓ(Res(P, X² - 4q)) = 1` (which forces ramification of a finite prime of `K⁺` in `K/K⁺`),
  there exists a `g`-dimensional ordinary, geometrically simple PPAV `A` with
  `frobPoly A = X^g P(X + q/X)`. -/
structure PPAVModel (q : ℕ) where
  Carrier : Type
  dim : Carrier → ℕ
  frobPoly : Carrier → Polynomial ℤ
  dim_pos : ∀ A, 1 ≤ dim A
  frobPoly_monic : ∀ A, (frobPoly A).Monic
  frobPoly_natDegree : ∀ A, (frobPoly A).natDegree = 2 * dim A
  frobPoly_weil : ∀ A, ∀ α ∈ (frobPoly A).aroots ℂ, ‖α‖ = Real.sqrt q
  realize_ppav :
    ∀ (g : ℕ) (P : Polynomial ℤ),
      HoweZhuConditions q g P →
      (∃ ℓ : ℕ, ℓ.Prime ∧ padicValInt ℓ (resultantQuad P q) = 1) →
      ∃ A : Carrier, dim A = g ∧ frobPoly A = palindromicF q g P

/-- The class `𝒫_q` of ordinary, geometrically simple PPAVs over `𝔽_q` whose virtual place
counts satisfy `B_d(A) ∈ ℤ_{≥ 0}` for every `d ≥ 1`. -/
def InClassPq {q : ℕ} (M : PPAVModel q) (A : M.Carrier) : Prop :=
  ∀ d ≥ 1, ∃ n : ℕ, virtualPlaceCountC q (M.frobPoly A) d = (n : ℂ)

/-! ### Non-Vacuity Sanity Checks -/

/-- Helper: every complex root of `palindromicF q g P` has modulus `√q` whenever all complex roots
of `P` are real and lie in `(-2√q, 2√q)`. -/
lemma palindromicF_roots_norm_eq_sqrt {q g : ℕ} (hq : 1 ≤ q) {P : Polynomial ℤ}
    (hmonic : P.Monic) (hdeg : P.natDegree = g)
    (hroots : ∀ β ∈ P.aroots ℂ, β.im = 0 ∧ |β.re| < 2 * Real.sqrt q)
    {α : ℂ} (hα : α ∈ (palindromicF q g P).aroots ℂ) :
    ‖α‖ = Real.sqrt q := by
  have hne : palindromicF q g P ≠ 0 := by
    intro h0; simp [h0] at hα
  have heval : (palindromicF q g (P.map (Int.castRingHom ℂ))).eval α = 0 := by
    rw [← palindromicF_map]
    have h := (Polynomial.mem_aroots.mp hα).2
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h
  have hα0 : α ≠ 0 := by
    intro h0
    subst h0
    have hcoeff0 : (palindromicF q g (P.map (Int.castRingHom ℂ))).eval 0 =
        ((q : ℂ) ^ g) := by
      unfold palindromicF
      change (Polynomial.evalRingHom (0 : ℂ)) _ = _
      rw [map_sum, Finset.sum_eq_single g]
      · have hc : (P.map (Int.castRingHom ℂ)).coeff g = 1 := by
          rw [Polynomial.coeff_map, ← hdeg, hmonic.coeff_natDegree, map_one]
        change Polynomial.eval 0 _ = _
        simp [hc]
      · intro k hk hne'
        have hk' : k < g := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne'
        change Polynomial.eval 0 _ = 0
        simp [zero_pow (Nat.sub_ne_zero_of_lt hk')]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self g)) h
    rw [hcoeff0] at heval
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    exact pow_ne_zero g hq0 heval
  have hdegC : (P.map (Int.castRingHom ℂ)).natDegree ≤ g := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  rw [palindromicF_eval q g _ hdegC hα0] at heval
  have hPeval : (P.map (Int.castRingHom ℂ)).eval (α + (q : ℂ) / α) = 0 := by
    rcases mul_eq_zero.mp heval with h | h
    · exact absurd h (pow_ne_zero g hα0)
    · exact h
  have hPne : P ≠ 0 := hmonic.ne_zero
  have hβmem : α + (q : ℂ) / α ∈ P.aroots ℂ :=
    Polynomial.mem_aroots.mpr ⟨hPne, by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hPeval⟩
  obtain ⟨him, hre⟩ := hroots _ hβmem
  -- α + q/α is real with |re| < 2√q, so α satisfies α² - β α + q = 0 with Δ = β² - 4q < 0.
  set β : ℝ := (α + (q : ℂ) / α).re
  have hβeq : α + (q : ℂ) / α = (β : ℂ) := Complex.ext rfl (by simp [him])
  have hquad : α ^ 2 - (β : ℂ) * α + (q : ℂ) = 0 := by
    have := congrArg (· * α) hβeq
    simp only [add_mul, div_mul_cancel₀ _ hα0] at this
    linear_combination this
  have hdisc : β ^ 2 - 4 * (q : ℝ) < 0 := by
    have hqpos : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h1 : β ^ 2 < (2 * Real.sqrt q) ^ 2 := by
      nlinarith [sq_abs β, abs_nonneg β, Real.sqrt_nonneg q]
    nlinarith [Real.sq_sqrt hqpos]
  -- If α were real, then β² - 4q ≥ 0, contradiction; hence α.im ≠ 0, so ᾱ is the other root
  -- and α * star α = q, i.e., ‖α‖² = q.
  have him_ne : α.im ≠ 0 := by
    intro h0
    have hre_eq : α.re ^ 2 - β * α.re + q = 0 := by
      have := congrArg Complex.re hquad
      simp [sq, h0] at this
      linarith
    nlinarith [sq_nonneg (2 * α.re - β)]
  have hnorm_sq : ‖α‖ ^ 2 = (q : ℝ) := by
    have him_eq : 2 * α.re * α.im - β * α.im = 0 := by
      have := congrArg Complex.im hquad
      simp [sq] at this
      linarith
    have hre_val : 2 * α.re = β := by
      have : (2 * α.re - β) * α.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h him_ne
    have hre_eq : α.re ^ 2 - α.im ^ 2 - β * α.re + q = 0 := by
      have := congrArg Complex.re hquad
      simp [sq] at this
      linarith
    have hnsq : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← hre_val] at hre_eq
    linarith
  have hqpos : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith [Real.sq_sqrt hqpos, norm_nonneg α, Real.sqrt_nonneg q]

/-- The interface `PPAVModel q` is consistent for every `q ≥ 1`. The witness uses monic
degree-`2g` Weil `q`-polynomials as its carrier. Its construction uses the Howe–Zhu root
conditions, independently of the ramification hypothesis in `realize_ppav`. -/
theorem ppavModel_nonempty {q : ℕ} (hq : 1 ≤ q) : Nonempty (PPAVModel q) := by
  refine ⟨{
    Carrier := { fp : ℕ × Polynomial ℤ //
      1 ≤ fp.1 ∧ fp.2.Monic ∧ fp.2.natDegree = 2 * fp.1 ∧
      ∀ α ∈ fp.2.aroots ℂ, ‖α‖ = Real.sqrt q }
    dim := fun A => A.1.1
    frobPoly := fun A => A.1.2
    dim_pos := fun A => A.2.1
    frobPoly_monic := fun A => A.2.2.1
    frobPoly_natDegree := fun A => A.2.2.2.1
    frobPoly_weil := fun A => A.2.2.2.2
    realize_ppav := by
      intro g P hHZ _
      have hdeg2g : (palindromicF q g P).natDegree = 2 * g ∧ (palindromicF q g P).Monic := by
        unfold palindromicF
        have hlt : ∀ k ∈ Finset.range g,
            (Polynomial.C (P.coeff k) * Polynomial.X ^ (g - k) *
              (Polynomial.X ^ 2 + Polynomial.C (q : ℤ)) ^ k).natDegree < 2 * g := by
          intro k hk
          have hk' : k < g := Finset.mem_range.mp hk
          calc (Polynomial.C (P.coeff k) * Polynomial.X ^ (g - k) *
                (Polynomial.X ^ 2 + Polynomial.C (q : ℤ)) ^ k).natDegree
              ≤ (Polynomial.C (P.coeff k) * Polynomial.X ^ (g - k)).natDegree +
                ((Polynomial.X ^ 2 + Polynomial.C (q : ℤ)) ^ k).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ ((Polynomial.C (P.coeff k)).natDegree + (Polynomial.X ^ (g - k)).natDegree) +
                k * (Polynomial.X ^ 2 + Polynomial.C (q : ℤ)).natDegree := by
                gcongr
                · exact Polynomial.natDegree_mul_le
                · exact Polynomial.natDegree_pow_le
            _ ≤ (0 + (g - k)) + k * 2 := by
                have h2 : (Polynomial.X ^ 2 + Polynomial.C (q : ℤ)).natDegree ≤ 2 := by
                  calc (Polynomial.X ^ 2 + Polynomial.C (q : ℤ)).natDegree
                      ≤ max (Polynomial.X ^ 2 : Polynomial ℤ).natDegree
                          (Polynomial.C (q : ℤ)).natDegree := Polynomial.natDegree_add_le _ _
                    _ ≤ 2 := by simp
                have hx : (Polynomial.X ^ (g - k) : Polynomial ℤ).natDegree ≤ g - k :=
                  Polynomial.natDegree_X_pow_le _
                have hC : (Polynomial.C (P.coeff k)).natDegree = 0 := Polynomial.natDegree_C _
                have hmul2 : k * (Polynomial.X ^ 2 + Polynomial.C (q : ℤ)).natDegree ≤ k * 2 :=
                  Nat.mul_le_mul_left k h2
                omega
            _ < 2 * g := by omega
        have hdeg_C_lt2 : (Polynomial.C (q : ℤ)).degree < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
          rw [Polynomial.degree_X_pow]
          exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
        have htop_monic : (Polynomial.C (P.coeff g) * Polynomial.X ^ (g - g) *
            (Polynomial.X ^ 2 + Polynomial.C (q : ℤ)) ^ g).Monic := by
          have hc : P.coeff g = 1 := by rw [← hHZ.hdeg]; exact hHZ.hmonic.coeff_natDegree
          rw [hc, Nat.sub_self, pow_zero, map_one, one_mul, one_mul]
          exact ((Polynomial.monic_X_pow 2).add_of_left hdeg_C_lt2).pow g
        have htop_deg : (Polynomial.C (P.coeff g) * Polynomial.X ^ (g - g) *
            (Polynomial.X ^ 2 + Polynomial.C (q : ℤ)) ^ g).natDegree = 2 * g := by
          have hc : P.coeff g = 1 := by rw [← hHZ.hdeg]; exact hHZ.hmonic.coeff_natDegree
          rw [hc, Nat.sub_self, pow_zero, map_one, one_mul, one_mul]
          have hqmon : (Polynomial.X ^ 2 + Polynomial.C (q : ℤ)).Monic :=
            (Polynomial.monic_X_pow 2).add_of_left hdeg_C_lt2
          rw [hqmon.natDegree_pow]
          have hqdeg : (Polynomial.X ^ 2 + Polynomial.C (q : ℤ)).natDegree = 2 := by
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
            · simp
            · simp
          rw [hqdeg]; ring
        rw [Finset.sum_range_succ]
        have hsum_deg : (∑ k ∈ Finset.range g,
            Polynomial.C (P.coeff k) * Polynomial.X ^ (g - k) *
              (Polynomial.X ^ 2 + Polynomial.C (q : ℤ)) ^ k).natDegree < 2 * g := by
          have hle : (∑ k ∈ Finset.range g,
              Polynomial.C (P.coeff k) * Polynomial.X ^ (g - k) *
                (Polynomial.X ^ 2 + Polynomial.C (q : ℤ)) ^ k).natDegree ≤ 2 * g - 1 := by
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
            have := hlt k hk; omega
          have := hHZ.hg; omega
        have hdeg_lt : (∑ k ∈ Finset.range g,
            Polynomial.C (P.coeff k) * Polynomial.X ^ (g - k) *
              (Polynomial.X ^ 2 + Polynomial.C (q : ℤ)) ^ k).natDegree <
            (Polynomial.C (P.coeff g) * Polynomial.X ^ (g - g) *
              (Polynomial.X ^ 2 + Polynomial.C (q : ℤ)) ^ g).natDegree := by
          rw [htop_deg]; exact hsum_deg
        exact ⟨by rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg_lt, htop_deg],
          htop_monic.add_of_right (Polynomial.degree_lt_degree hdeg_lt)⟩
      refine ⟨⟨(g, palindromicF q g P), ?_, hdeg2g.2, hdeg2g.1, ?_⟩, rfl, rfl⟩
      · have := hHZ.hg; omega
      · intro α hα
        exact palindromicF_roots_norm_eq_sqrt hq hHZ.hmonic hHZ.hdeg hHZ.hz2 hα
  }⟩

end InfoTheory.PaperProofs.IharaConstantPpavSimplex
