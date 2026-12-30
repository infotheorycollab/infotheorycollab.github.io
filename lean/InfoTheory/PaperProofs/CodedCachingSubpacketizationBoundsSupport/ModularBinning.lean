import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.AsymptoticConverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Asymmetric Modular-Binning PDAs and Universal Phase Transition (Section 5)

Proves:
- **Theorem 4** (`thm:modbin`): For every fixed `γ ∈ (0, 1)` and `c > c₀(γ) = (1 - γ)/γ`,
  there exists `C_{γ,c} > 0` such that `F^*_{γ, c}(K) ≤ K^{C_{γ,c} log log(K + 2)}`
  for all integers `K ≥ 2`.
- **Corollary 3** (`cor:phase`): Universal discontinuous phase transition across `c = c₀(γ)`
  and refutation of stretched-exponential lower bounds `exp(Ω(K^β))` (`β > 0`) everywhere
  in `c > c₀(γ)`.
-/

namespace InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds

open scoped BigOperators
open Filter Topology

/-! ## Section 5.1: Hoeffding Bound and Existence of Near-Orthogonal Sign Vectors -/

/-- Elementary calculus inequality: `cosh x ≤ exp (x^2 / 2)` for all `x : ℝ`. -/
lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cosh y ≤ Real.exp (y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have := hnonneg (-x) (by linarith)
      simpa [Real.cosh_neg] using this
  intro y hy
  -- Step 1: h(t) = sinh t - t * cosh t ≤ 0 on [0, y]
  have hsinh_le : ∀ t : ℝ, 0 ≤ t → Real.sinh t - t * Real.cosh t ≤ 0 := by
    intro t ht
    let h : ℝ → ℝ := fun s => Real.sinh s - s * Real.cosh s
    have hderiv : ∀ s : ℝ, HasDerivAt h (-s * Real.sinh s) s := fun s => by
      have h1 : HasDerivAt Real.sinh (Real.cosh s) s := Real.hasDerivAt_sinh s
      have h2 : HasDerivAt (fun z => z * Real.cosh z) (1 * Real.cosh s + s * Real.sinh s) s :=
        (hasDerivAt_id' s).fun_mul (Real.hasDerivAt_cosh s)
      convert h1.fun_sub h2 using 1; ring
    have hanti : AntitoneOn h (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      · exact fun s _ => (hderiv s).continuousAt.continuousWithinAt
      · exact fun s _ => (hderiv s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hderiv s).deriv]
        have hsinh_nn : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs.1.le
        nlinarith [hs.1]
    have h0 : h 0 = 0 := by simp [h]
    have hle := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    linarith
  -- Step 2: f(t) = exp(-t^2 / 2) * cosh t ≤ 1 on [0, y]
  let f : ℝ → ℝ := fun s => Real.exp (-(s ^ 2 / 2)) * Real.cosh s
  have hf_deriv : ∀ s : ℝ,
      HasDerivAt f (Real.exp (-(s ^ 2 / 2)) * (Real.sinh s - s * Real.cosh s)) s := fun s => by
    have hsq : HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-s) s := by
      have h1 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      convert (h1.div_const 2).neg using 1; ring
    have hexp : HasDerivAt (fun z : ℝ => Real.exp (-(z ^ 2 / 2)))
        (Real.exp (-(s ^ 2 / 2)) * (-s)) s := hsq.exp
    convert hexp.fun_mul (Real.hasDerivAt_cosh s) using 1; ring
  have hf_anti : AntitoneOn f (Set.Icc 0 y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 y)
    · exact fun s _ => (hf_deriv s).continuousAt.continuousWithinAt
    · exact fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hf_deriv s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hsinh_le s hs.1.le)
  have hf0 : f 0 = 1 := by simp [f]
  have hfy : f y ≤ 1 := by rw [← hf0]; exact hf_anti ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  have hmul := mul_le_mul_of_nonneg_right hfy (Real.exp_pos (y ^ 2 / 2)).le
  dsimp [f] at hmul
  rw [mul_assoc, mul_comm (Real.cosh y), ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul, one_mul] at hmul
  exact hmul

/-- Sign map `Bool → ℤ`: `true ↦ 1`, `false ↦ -1`. -/
def boolSign (b : Bool) : ℤ := if b then 1 else -1

lemma boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> rfl

/-- Integer inner product of two Boolean sign vectors in `{-1, +1}^d`. -/
def signDot {d : ℕ} (u w : Fin d → Bool) : ℤ :=
  ∑ t : Fin d, boolSign (u t) * boolSign (w t)

/-- Finite-counting Rademacher Hoeffding bound for a fixed vector `u : Fin d → Bool`:
`#{w | d/l ≤ |⟨u, w⟩|} ≤ 2 * 2^d * exp(-d / (2 l^2))`. -/
lemma card_bad_signDot_le {d l : ℕ} (hl : 0 < l) (u : Fin d → Bool) :
    ((Finset.univ.filter fun w : Fin d → Bool =>
        (d : ℤ) ≤ (l : ℤ) * |signDot u w|).card : ℝ) ≤
      2 * (2 : ℝ) ^ d * Real.exp (-(d : ℝ) / (2 * (l : ℝ) ^ 2)) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  set lam : ℝ := 1 / (l : ℝ)
  have hlam_pos : 0 < lam := by positivity
  -- MGF sum: ∑ w, exp(± lam * ⟨u, w⟩) ≤ 2^d * exp(d / (2 l^2))
  have hmgf : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∑ w : Fin d → Bool, Real.exp (sgn * lam * (signDot u w : ℝ)) ≤
        (2 : ℝ) ^ d * Real.exp ((d : ℝ) / (2 * (l : ℝ) ^ 2)) := by
    intro sgn hsgn
    have hprod : ∑ w : Fin d → Bool, Real.exp (sgn * lam * (signDot u w : ℝ)) =
        ∏ t : Fin d, ∑ b : Bool,
          Real.exp (sgn * lam * ((boolSign (u t) * boolSign b : ℤ) : ℝ)) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold signDot
      push_cast
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hprod]
    have hfactor : ∀ t : Fin d,
        ∑ b : Bool, Real.exp (sgn * lam * ((boolSign (u t) * boolSign b : ℤ) : ℝ)) =
          2 * Real.cosh lam := fun t => by
      rw [Fintype.sum_bool, Real.cosh_eq]
      cases u t <;> rcases hsgn with rfl | rfl <;> simp [boolSign] <;> ring
    simp_rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    have hcosh : Real.cosh lam ≤ Real.exp (lam ^ 2 / 2) := cosh_le_exp_half_sq lam
    have hpow : Real.cosh lam ^ d ≤ Real.exp (lam ^ 2 / 2) ^ d :=
      pow_le_pow_left₀ (Real.cosh_pos lam).le hcosh d
    have hexp_eq : Real.exp (lam ^ 2 / 2) ^ d = Real.exp ((d : ℝ) / (2 * (l : ℝ) ^ 2)) := by
      rw [← Real.exp_nat_mul]
      congr 1; dsimp [lam]; field_simp [hl_pos.ne']
    rw [← hexp_eq]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  -- Markov inequality with exp(lam * ⟨u, w⟩) + exp(-lam * ⟨u, w⟩)
  let bad := Finset.univ.filter fun w : Fin d → Bool => (d : ℤ) ≤ (l : ℤ) * |signDot u w|
  have hmarkov : (bad.card : ℝ) * Real.exp ((d : ℝ) / (l : ℝ) ^ 2) ≤
      ∑ w : Fin d → Bool, (Real.exp (1 * lam * (signDot u w : ℝ)) +
        Real.exp ((-1) * lam * (signDot u w : ℝ))) := by
    have hle1 : (bad.card : ℝ) * Real.exp ((d : ℝ) / (l : ℝ) ^ 2) ≤
        ∑ w ∈ bad, (Real.exp (1 * lam * (signDot u w : ℝ)) +
          Real.exp ((-1) * lam * (signDot u w : ℝ))) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun w hw => ?_
      have hbad : (d : ℤ) ≤ (l : ℤ) * |signDot u w| := (Finset.mem_filter.mp hw).2
      have hbadR : (d : ℝ) ≤ (l : ℝ) * |(signDot u w : ℝ)| := by exact_mod_cast hbad
      have hdiv : (d : ℝ) / (l : ℝ) ^ 2 ≤ lam * |(signDot u w : ℝ)| := by
        dsimp [lam]; rw [div_le_iff₀ (by positivity)]
        have : (1 / (l : ℝ)) * |(signDot u w : ℝ)| * (l : ℝ) ^ 2 = (l : ℝ) * |(signDot u w : ℝ)| := by
          field_simp [hl_pos.ne']
        linarith
      rcases le_total 0 (signDot u w : ℝ) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hdiv
        have h1 : Real.exp ((d : ℝ) / (l : ℝ) ^ 2) ≤ Real.exp (1 * lam * (signDot u w : ℝ)) := by
          apply Real.exp_le_exp.mpr; linarith
        linarith [Real.exp_pos ((-1) * lam * (signDot u w : ℝ))]
      · rw [abs_of_nonpos hneg] at hdiv
        have h1 : Real.exp ((d : ℝ) / (l : ℝ) ^ 2) ≤ Real.exp ((-1) * lam * (signDot u w : ℝ)) := by
          apply Real.exp_le_exp.mpr; linarith
        linarith [Real.exp_pos (1 * lam * (signDot u w : ℝ))]
    refine le_trans hle1 (Finset.sum_le_univ_sum_of_nonneg fun w => ?_)
    positivity
  rw [Finset.sum_add_distrib] at hmarkov
  have hsum_ub : (bad.card : ℝ) * Real.exp ((d : ℝ) / (l : ℝ) ^ 2) ≤
      2 * (2 : ℝ) ^ d * Real.exp ((d : ℝ) / (2 * (l : ℝ) ^ 2)) := by
    linarith [hmgf 1 (Or.inl rfl), hmgf (-1) (Or.inr rfl)]
  have hexp_pos : 0 < Real.exp ((d : ℝ) / (l : ℝ) ^ 2) := Real.exp_pos _
  rw [← le_div_iff₀ hexp_pos] at hsum_ub
  have hdiv_eq : 2 * (2 : ℝ) ^ d * Real.exp ((d : ℝ) / (2 * (l : ℝ) ^ 2)) /
      Real.exp ((d : ℝ) / (l : ℝ) ^ 2) =
      2 * (2 : ℝ) ^ d * Real.exp (-(d : ℝ) / (2 * (l : ℝ) ^ 2)) := by
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2; ring
  rwa [hdiv_eq] at hsum_ub

/-- Existence of `K` sign vectors `v : Fin K → Fin d → Bool` with pairwise inner product
`|⟨v_r, v_s⟩| < d / l` whenever `K ≥ 2`, `l ≥ 2`, and `d ≥ 8 l^2 log(2K)`. -/
lemma exists_near_orthogonal_signs {K l d : ℕ} (hK : 2 ≤ K) (hl : 2 ≤ l)
    (hd : 8 * (l : ℝ) ^ 2 * Real.log (2 * (K : ℝ)) ≤ (d : ℝ)) :
    ∃ v : Fin K → Fin d → Bool, ∀ r s : Fin K, r ≠ s →
      (l : ℤ) * |signDot (v r) (v s)| < (d : ℤ) := by
  classical
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  let Ω := Fin K → Fin d → Bool
  let BadPair : Fin K → Fin K → Finset Ω := fun r s =>
    Finset.univ.filter fun ω : Ω => (d : ℤ) ≤ (l : ℤ) * |signDot (ω r) (ω s)|
  -- Bound #BadPair r s for r ≠ s by factoring out coordinate s
  have hBad_card : ∀ r s : Fin K, r ≠ s →
      ((BadPair r s).card : ℝ) ≤
        2 * (Fintype.card Ω : ℝ) * Real.exp (-(d : ℝ) / (2 * (l : ℝ) ^ 2)) := by
    intro r s hrs
    -- Decompose Ω ≃ (Fin d → Bool) × ({t : Fin K // t ≠ s} → Fin d → Bool)
    let e : Ω ≃ (Fin d → Bool) × ({t : Fin K // t ≠ s} → Fin d → Bool) :=
      { toFun := fun ω => (ω s, fun t => ω t.1)
        invFun := fun p t => if h : t = s then p.1 else p.2 ⟨t, h⟩
        left_inv := fun ω => by ext t j; by_cases h : t = s <;> simp [h]
        right_inv := fun p => by
          ext
          · simp
          · rename_i t j; simp [t.2] }
    have hcard_eq : (BadPair r s).card =
        ∑ ω' : {t : Fin K // t ≠ s} → Fin d → Bool,
          (Finset.univ.filter fun w : Fin d → Bool =>
            (d : ℤ) ≤ (l : ℤ) * |signDot (ω' ⟨r, hrs⟩) w|).card := by
      have h1 : (BadPair r s).card =
          (Finset.univ.filter fun p : (Fin d → Bool) × ({t : Fin K // t ≠ s} → Fin d → Bool) =>
            (d : ℤ) ≤ (l : ℤ) * |signDot (p.2 ⟨r, hrs⟩) p.1|).card := by
        refine Finset.card_bij (fun ω _ => e ω)
          (fun ω hω => by
            have h := (Finset.mem_filter.mp hω).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          (fun ω₁ _ ω₂ _ h => e.injective h)
          (fun p hp => ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h := (Finset.mem_filter.mp hp).2
            simpa [e, hrs] using h⟩, e.apply_symm_apply p⟩)
      rw [h1]
      simp_rw [Finset.card_filter]
      rw [Fintype.sum_prod_type_right]
    rw [hcard_eq, Nat.cast_sum]
    have hle_sum : ∑ ω' : {t : Fin K // t ≠ s} → Fin d → Bool,
        ((Finset.univ.filter fun w : Fin d → Bool =>
          (d : ℤ) ≤ (l : ℤ) * |signDot (ω' ⟨r, hrs⟩) w|).card : ℝ) ≤
        ∑ _ω' : {t : Fin K // t ≠ s} → Fin d → Bool,
          2 * (2 : ℝ) ^ d * Real.exp (-(d : ℝ) / (2 * (l : ℝ) ^ 2)) :=
      Finset.sum_le_sum fun ω' _ => card_bad_signDot_le (by omega) (ω' ⟨r, hrs⟩)
    refine le_trans hle_sum ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_Ω : (Fintype.card Ω : ℝ) =
        (Fintype.card ({t : Fin K // t ≠ s} → Fin d → Bool) : ℝ) * (2 : ℝ) ^ d := by
      have h2 : Fintype.card Ω = Fintype.card (Fin d → Bool) *
          Fintype.card ({t : Fin K // t ≠ s} → Fin d → Bool) := by
        rw [← Fintype.card_prod]; exact Fintype.card_congr e
      rw [h2, Nat.cast_mul]
      have hc : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by simp
      rw [hc, mul_comm]
    exact le_of_eq (by rw [hcard_Ω]; ring)
  -- Union bound over all pairs (r, s) with r ≠ s
  let pairs := (Finset.univ : Finset (Fin K × Fin K)).filter fun p => p.1 ≠ p.2
  let BadAll : Finset Ω := pairs.biUnion fun p => BadPair p.1 p.2
  have hBadAll_lt : (BadAll.card : ℝ) < (Fintype.card Ω : ℝ) := by
    have hcard_le : (BadAll.card : ℝ) ≤ ∑ p ∈ pairs, ((BadPair p.1 p.2).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_le : ∑ p ∈ pairs, ((BadPair p.1 p.2).card : ℝ) ≤
        (pairs.card : ℝ) * (2 * (Fintype.card Ω : ℝ) * Real.exp (-(d : ℝ) / (2 * (l : ℝ) ^ 2))) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun p hp => hBad_card p.1 p.2 (Finset.mem_filter.mp hp).2
    have hpairs_le : (pairs.card : ℝ) ≤ (K : ℝ) ^ 2 := by
      have h1 : pairs.card ≤ (Finset.univ : Finset (Fin K × Fin K)).card :=
        Finset.card_filter_le _ _
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
      have : (pairs.card : ℝ) ≤ ((K * K : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this; linarith
    have hexp_le : Real.exp (-(d : ℝ) / (2 * (l : ℝ) ^ 2)) ≤ 1 / (16 * (K : ℝ) ^ 4) := by
      have h1 : -(d : ℝ) / (2 * (l : ℝ) ^ 2) ≤ -4 * Real.log (2 * (K : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h2 := Real.exp_le_exp.mpr h1
      have h3 : Real.exp (-4 * Real.log (2 * (K : ℝ))) = 1 / (16 * (K : ℝ) ^ 4) := by
        rw [show -4 * Real.log (2 * (K : ℝ)) = -(4 * Real.log (2 * (K : ℝ))) by ring,
          Real.exp_neg, show (4 : ℝ) * Real.log (2 * (K : ℝ)) = Real.log ((2 * (K : ℝ)) ^ 4) by
            rw [Real.log_pow]; ring]
        rw [Real.exp_log (by positivity), one_div]
        congr 1; ring
      linarith
    have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
      have : 0 < Fintype.card Ω := Fintype.card_pos
      exact_mod_cast this
    have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hprod_lt : (K : ℝ) ^ 2 * (2 * (Fintype.card Ω : ℝ) * (1 / (16 * (K : ℝ) ^ 4))) <
        (Fintype.card Ω : ℝ) := by
      have hfac : (K : ℝ) ^ 2 * (2 * (1 / (16 * (K : ℝ) ^ 4))) = 1 / (8 * (K : ℝ) ^ 2) := by
        field_simp [hK_pos.ne']; ring
      have h18 : 1 / (8 * (K : ℝ) ^ 2) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith
      have hrewrite : (K : ℝ) ^ 2 * (2 * (Fintype.card Ω : ℝ) * (1 / (16 * (K : ℝ) ^ 4))) =
          (1 / (8 * (K : ℝ) ^ 2)) * (Fintype.card Ω : ℝ) := by
        rw [← hfac]; ring
      rw [hrewrite]; nlinarith
    have hstep1 : (pairs.card : ℝ) * (2 * (Fintype.card Ω : ℝ) * Real.exp (-(d : ℝ) / (2 * (l : ℝ) ^ 2))) ≤
        (K : ℝ) ^ 2 * (2 * (Fintype.card Ω : ℝ) * (1 / (16 * (K : ℝ) ^ 4))) := by
      apply mul_le_mul hpairs_le
        (mul_le_mul_of_nonneg_left hexp_le (by positivity))
        (by positivity) (by positivity)
    linarith
  have hcard_lt : BadAll.card < (Finset.univ : Finset Ω).card := by
    rw [Finset.card_univ]; exact_mod_cast hBadAll_lt
  obtain ⟨ω, _, hω_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨ω, fun r s hrs => ?_⟩
  by_contra hge
  push Not at hge
  apply hω_not
  refine Finset.mem_biUnion.mpr ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩

/-! ## Section 5.2: Asymmetric Modular-Binning PDA and Theorem 4 (`thm:modbin`) -/

/-- Choose integer parameters `(l, h)` for Theorem 4 satisfying `h ≥ 3`, `l - h ≥ 1`,
`h / l ≤ γ`, and `(l - h) / (h - 2) < c`. -/
lemma exists_modbin_params {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : c0 γ < c) :
    ∃ l h : ℕ, 3 ≤ h ∧ 1 ≤ l - h ∧ h < l ∧ 2 ≤ l ∧
      (h : ℝ) / (l : ℝ) ≤ γ ∧ ((l - h : ℕ) : ℝ) / ((h - 2 : ℕ) : ℝ) < c := by
  have hden_pos : 0 < γ * c - (1 - γ) := by
    unfold c0 at hc
    have := (div_lt_iff₀ hγ0).mp hc
    linarith
  have hc_pos : 0 < c := lt_trans (div_pos (by linarith) hγ0) hc
  let l : ℕ := max (Nat.ceil (1 / (1 - γ))) (Nat.floor ((3 * c + 1) / (γ * c - (1 - γ))) + 1)
  let h : ℕ := Nat.floor (γ * (l : ℝ))
  have hl_ge1 : 1 / (1 - γ) ≤ (l : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_left _ _)
  have hl_gt2 : (3 * c + 1) / (γ * c - (1 - γ)) < (l : ℝ) := by
    have h1 : (3 * c + 1) / (γ * c - (1 - γ)) <
        ((Nat.floor ((3 * c + 1) / (γ * c - (1 - γ))) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    exact lt_of_lt_of_le h1 (by exact_mod_cast le_max_right _ _)
  have hl_ineq : 3 * c + 1 < (l : ℝ) * (γ * c - (1 - γ)) := (div_lt_iff₀ hden_pos).mp hl_gt2
  have hγl_gt3 : 3 < γ * (l : ℝ) := by
    have : 3 * c < γ * (l : ℝ) * c := by nlinarith
    nlinarith
  have hh_ge3 : 3 ≤ h := by
    dsimp [h]; exact Nat.le_floor (by push_cast; linarith)
  have hh_le : (h : ℝ) ≤ γ * (l : ℝ) := Nat.floor_le (by positivity)
  have hh_gt : γ * (l : ℝ) - 1 < (h : ℝ) := by
    have := Nat.lt_floor_add_one (γ * (l : ℝ)); linarith
  have h1γl_ge1 : 1 ≤ (1 - γ) * (l : ℝ) := by
    have := (div_le_iff₀ (by linarith : 0 < 1 - γ)).mp hl_ge1
    linarith
  have hlh_ge1R : 1 ≤ (l : ℝ) - (h : ℝ) := by linarith
  have hlh_ge1 : 1 ≤ l - h := by
    have : h + 1 ≤ l := by
      have : ((h + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hh_lt_l : h < l := by omega
  have hl_ge2 : 2 ≤ l := by omega
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hh2_pos : (0 : ℝ) < ((h - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 2)
  refine ⟨l, h, hh_ge3, hlh_ge1, hh_lt_l, hl_ge2, ?_, ?_⟩
  · exact (div_le_iff₀ hl_pos).mpr (by linarith)
  · rw [div_lt_iff₀ hh2_pos]
    rw [Nat.cast_sub hh_lt_l.le, Nat.cast_sub (by omega : 2 ≤ h), Nat.cast_ofNat]
    nlinarith

/-- Restrict a PDA-like table (without symbol surjectivity) to its actually used symbols,
producing a genuine `PDA` with `S ≤ Fintype.card α`. -/
lemma pda_of_entry_restrict {K F Z : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hK : 0 < K) (hF : 0 < F) (hZ : Z < F)
    (entry : Fin F → Fin K → Option α)
    (hc1 : ∀ k : Fin K, (Finset.univ.filter fun j => entry j k = none).card = Z)
    (hc2 : ∀ j₁ k₁ j₂ k₂ s,
      (j₁, k₁) ≠ (j₂, k₂) →
      entry j₁ k₁ = some s →
      entry j₂ k₂ = some s →
      j₁ ≠ j₂ ∧ k₁ ≠ k₂ ∧ entry j₁ k₂ = none ∧ entry j₂ k₁ = none) :
    ∃ S : ℕ, S ≤ Fintype.card α ∧ Nonempty (PDA K F Z S) := by
  classical
  let Used : Finset α := Finset.univ.filter fun a : α => ∃ j k, entry j k = some a
  have hUsed_pos : 0 < Used.card := by
    have hk0 : Fin K := ⟨0, hK⟩
    have hlt : (Finset.univ.filter fun j : Fin F => entry j hk0 = none).card <
        (Finset.univ : Finset (Fin F)).card := by
      rw [hc1 hk0, Finset.card_univ, Fintype.card_fin]; exact hZ
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hne : entry j₀ hk0 ≠ none := fun h => hj₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    cases hval : entry j₀ hk0 with
    | none => exact False.elim (hne hval)
    | some a => exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₀, hk0, hval⟩⟩
  have hUsed_le : Used.card ≤ Fintype.card α := by
    simpa [Finset.card_univ] using Finset.card_filter_le (Finset.univ : Finset α) _
  let eU : {a : α // a ∈ Used} ≃ Fin Used.card :=
    Fintype.equivOfCardEq (by simp)
  let entry' : Fin F → Fin K → Option (Fin Used.card) := fun j k =>
    match h : entry j k with
    | none => none
    | some a => some (eU ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, k, h⟩⟩)
  refine ⟨Used.card, hUsed_le, ⟨{
    hK := hK
    hF := hF
    hS := hUsed_pos
    hZ := hZ
    entry := entry'
    surj := fun s => by
      obtain ⟨j, k, hjk⟩ := (Finset.mem_filter.mp (eU.symm s).2).2
      refine ⟨j, k, ?_⟩
      dsimp [entry']; split
      · rename_i h; rw [hjk] at h; cases h
      · rename_i a h; rw [hjk] at h; cases h
        congr 1; exact eU.apply_symm_apply s
    c1 := fun k => by
      rw [← hc1 k]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, entry']
      split <;> simp_all
    c2 := fun j₁ k₁ j₂ k₂ s hne h1 h2 => by
      dsimp [entry'] at h1 h2
      split at h1; · cases h1
      rename_i a₁ ha₁
      split at h2; · cases h2
      rename_i a₂ ha₂
      have ha_eq : a₁ = a₂ := by
        have hsub : (⟨a₁, _⟩ : {a : α // a ∈ Used}) = ⟨a₂, _⟩ :=
          eU.injective ((Option.some.inj h1).trans (Option.some.inj h2).symm)
        exact congrArg Subtype.val hsub
      subst ha_eq
      obtain ⟨hj, hk, hn1, hn2⟩ := hc2 j₁ k₁ j₂ k₂ a₁ hne ha₁ ha₂
      refine ⟨hj, hk, ?_, ?_⟩
      · dsimp [entry']; split
        · rfl
        · rename_i h; rw [hn1] at h; cases h
      · dsimp [entry']; split
        · rfl
        · rename_i h; rw [hn2] at h; cases h
  }⟩⟩

set_option maxHeartbeats 600000 in
/-- Explicit asymmetric modular-binning PDA existence given near-orthogonal sign vectors. -/
lemma modBinPDA_exists {K l h d : ℕ} (hK : 0 < K)
    (hh3 : 3 ≤ h) (hlh : 1 ≤ l - h) (hhl : h < l) (hd : 1 ≤ d)
    (v : Fin K → Fin d → Bool)
    (hdot : ∀ r s : Fin K, r ≠ s → (l : ℤ) * |signDot (v r) (v s)| < (d : ℤ)) :
    ∃ S : ℕ, S ≤ (l - h) * (l * d) ^ d ∧
      Nonempty (PDA K ((h - 2) * (l * d) ^ d) (h * (h - 2) * d * (l * d) ^ (d - 1)) S) := by
  classical
  have hl2 : 2 ≤ l := by omega
  have hld_pos : 0 < l * d := Nat.mul_pos (by omega) (by omega)
  haveI : NeZero (l * d) := ⟨hld_pos.ne'⟩
  let G := Fin d → ZMod (l * d)
  let eRow : Fin ((h - 2) * (l * d) ^ d) ≃ G × Fin (h - 2) :=
    Fintype.equivOfCardEq (by simp [G, ZMod.card, mul_comm])
  let eSym : Fin ((l - h) * (l * d) ^ d) ≃ G × Fin (l - h) :=
    Fintype.equivOfCardEq (by simp [G, ZMod.card, mul_comm])
  let vVec : Fin K → G := fun r t => (boolSign (v r t) : ZMod (l * d))
  let vDot : Fin K → G → ZMod (l * d) := fun r x => ∑ t : Fin d, vVec r t * x t
  let bin : Fin K → G → ℕ := fun r x => (vDot r x).val / d
  let iVal : Fin (h - 2) → ℕ := fun i => l - h + 1 + i.val
  have hiVal_lt : ∀ i : Fin (h - 2), iVal i < l - 1 := fun i => by dsimp [iVal]; omega
  have hiVal_ge : ∀ i : Fin (h - 2), l - h + 1 ≤ iVal i := fun i => by dsimp [iVal]; omega
  let entryFun : Fin ((h - 2) * (l * d) ^ d) → Fin K → Option (Fin ((l - h) * (l * d) ^ d)) :=
    fun row r =>
      let xi := eRow row
      let j := bin r xi.1
      if hj : j < l - h then
        let shift : ℤ := (iVal xi.2 : ℤ) - (j : ℤ)
        let y : G := fun t => xi.1 t + (shift : ZMod (l * d)) * vVec r t
        some (eSym.symm (y, ⟨j, hj⟩))
      else none
  -- Helper: vDot r (vVec r) = d
  have hvDot_self : ∀ r : Fin K, vDot r (vVec r) = (d : ZMod (l * d)) := fun r => by
    dsimp [vDot, vVec]
    have h1 : ∀ t : Fin d, (boolSign (v r t) : ZMod (l * d)) * (boolSign (v r t) : ZMod (l * d)) = 1 := fun t => by
      rw [← Int.cast_mul, boolSign_sq]; simp
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  -- Helper: vDot r2 (vVec r1) = signDot (v r2) (v r1)
  have hvDot_pair : ∀ r1 r2 : Fin K, vDot r2 (vVec r1) = (signDot (v r2) (v r1) : ZMod (l * d)) := fun r1 r2 => by
    dsimp [vDot, vVec, signDot]
    push_cast
    rfl
  -- Helper: vDot is linear in x
  have hvDot_add_smul : ∀ r1 r2 : Fin K, ∀ x : G, ∀ s : ZMod (l * d),
      vDot r2 (fun t => x t + s * vVec r1 t) =
        vDot r2 x + s * vDot r2 (vVec r1) := fun r1 r2 x s => by
    dsimp [vDot]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  -- Helper: if y = x + (iVal i - bin r x) * v_r, then bin r y = iVal i
  have hbin_shift : ∀ (r : Fin K) (x : G) (i : Fin (h - 2)),
      bin r x < l - h →
      bin r (fun t => x t + ((((iVal i : ℤ) - (bin r x : ℤ)) : ℤ) : ZMod (l * d)) * vVec r t) = iVal i := by
    intro r x i hbx
    change (vDot r (fun t => x t + ((((iVal i : ℤ) - (bin r x : ℤ)) : ℤ) : ZMod (l * d)) * vVec r t)).val / d = iVal i
    rw [hvDot_add_smul r r x, hvDot_self]
    set q := bin r x
    set rem := (vDot r x).val % d
    have hrem_lt : rem < d := Nat.mod_lt _ (by omega)
    have hdiv_eq : (vDot r x).val = d * q + rem := (Nat.div_add_mod _ _).symm
    have hcast_x : vDot r x = ((d * q + rem : ℕ) : ZMod (l * d)) := by
      rw [← hdiv_eq, ZMod.natCast_zmod_val]
    have hval_eq : vDot r x + ((((iVal i : ℤ) - (q : ℤ)) : ℤ) : ZMod (l * d)) * (d : ZMod (l * d)) =
        ((iVal i * d + rem : ℕ) : ZMod (l * d)) := by
      rw [hcast_x]; push_cast; ring
    rw [hval_eq]
    have hlt_ld : iVal i * d + rem < l * d := by
      have hi_lt : iVal i < l := by have := hiVal_lt i; omega
      nlinarith
    rw [ZMod.val_natCast_of_lt hlt_ld]
    have : (iVal i * d + rem) / d = iVal i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hrem_lt, zero_add]
    exact this
  have hF_pos : 0 < (h - 2) * (l * d) ^ d := Nat.mul_pos (by omega) (pow_pos hld_pos d)
  have hZ_lt : h * (h - 2) * d * (l * d) ^ (d - 1) < (h - 2) * (l * d) ^ d := by
    have hpow : (l * d) ^ d = l * d * (l * d) ^ (d - 1) := by
      rw [← pow_succ', show d - 1 + 1 = d by omega]
    rw [hpow]
    have hpos : 0 < (h - 2) * d * (l * d) ^ (d - 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hld_pos (d - 1))
    have h1 : h * (h - 2) * d * (l * d) ^ (d - 1) = h * ((h - 2) * d * (l * d) ^ (d - 1)) := by ring
    have h2 : (h - 2) * (l * d * (l * d) ^ (d - 1)) = l * ((h - 2) * d * (l * d) ^ (d - 1)) := by ring
    rw [h1, h2]
    exact Nat.mul_lt_mul_of_pos_right hhl hpos
  have hc1 : ∀ r : Fin K,
      (Finset.univ.filter fun row : Fin ((h - 2) * (l * d) ^ d) => entryFun row r = none).card =
        h * (h - 2) * d * (l * d) ^ (d - 1) := by
    intro r
    have hcard_eq : (Finset.univ.filter fun row : Fin ((h - 2) * (l * d) ^ d) => entryFun row r = none).card =
        (Finset.univ.filter fun xi : G × Fin (h - 2) => ¬ bin r xi.1 < l - h).card := by
      refine Finset.card_bij (fun row _ => eRow row)
        (fun row hrow => by
          have h := (Finset.mem_filter.mp hrow).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hlt => ?_⟩
          simp only [entryFun, dif_pos hlt] at h
          cases h)
        (fun r₁ _ r₂ _ h => eRow.injective h)
        (fun xi hxi => ⟨eRow.symm xi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hnot := (Finset.mem_filter.mp hxi).2
          simp [entryFun, hnot]⟩, eRow.apply_symm_apply xi⟩)
    rw [hcard_eq]
    -- Factor out Fin (h - 2)
    have hprod_card : (Finset.univ.filter fun xi : G × Fin (h - 2) => ¬ bin r xi.1 < l - h).card =
        (h - 2) * (Finset.univ.filter fun x : G => ¬ bin r x < l - h).card := by
      rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type_right]
      simp [Finset.sum_const, smul_eq_mul]
    rw [hprod_card]
    -- Factor out coordinate 0 of G = Fin d → ZMod (l * d)
    let t0 : Fin d := ⟨0, by omega⟩
    let eG : G ≃ ZMod (l * d) × ({t : Fin d // t ≠ t0} → ZMod (l * d)) :=
      { toFun := fun x => (x t0, fun t => x t.1)
        invFun := fun p t => if h : t = t0 then p.1 else p.2 ⟨t, h⟩
        left_inv := fun x => by ext t; by_cases h : t = t0 <;> simp [h]
        right_inv := fun p => by
          ext
          · simp
          · rename_i t; simp [t.2] }
    have hG_card : (Finset.univ.filter fun x : G => ¬ bin r x < l - h).card =
        (l * d) ^ (d - 1) * (h * d) := by
      have h1 : (Finset.univ.filter fun x : G => ¬ bin r x < l - h).card =
          ∑ x' : {t : Fin d // t ≠ t0} → ZMod (l * d),
            (Finset.univ.filter fun z : ZMod (l * d) => ¬ bin r (eG.symm (z, x')) < l - h).card := by
        have hb : (Finset.univ.filter fun x : G => ¬ bin r x < l - h).card =
            (Finset.univ.filter fun p : ZMod (l * d) × ({t : Fin d // t ≠ t0} → ZMod (l * d)) =>
              ¬ bin r (eG.symm p) < l - h).card := by
          refine Finset.card_bij (fun x _ => eG x)
            (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [eG.symm_apply_apply] using (Finset.mem_filter.mp hx).2⟩)
            (fun x₁ _ x₂ _ h => eG.injective h)
            (fun p hp => ⟨eG.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hp).2⟩, eG.apply_symm_apply p⟩)
        rw [hb]; simp_rw [Finset.card_filter]; rw [Fintype.sum_prod_type_right]
      rw [h1]
      -- For each fixed x', z ↦ vDot r (eG.symm (z, x')) is a bijection on ZMod (l * d)
      have hslice : ∀ x' : {t : Fin d // t ≠ t0} → ZMod (l * d),
          (Finset.univ.filter fun z : ZMod (l * d) => ¬ bin r (eG.symm (z, x')) < l - h).card =
            h * d := by
        intro x'
        let c0_val : ZMod (l * d) := ∑ t ∈ Finset.univ.erase t0, vVec r t * eG.symm (0, x') t
        let s0 : ZMod (l * d) := vVec r t0
        have hs0_sq : s0 * s0 = 1 := by
          dsimp [s0, vVec]; rw [← Int.cast_mul, boolSign_sq]; simp
        have hdot_eq : ∀ z : ZMod (l * d), vDot r (eG.symm (z, x')) = s0 * z + c0_val := fun z => by
          dsimp [vDot]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
          have h1 : vVec r t0 * eG.symm (z, x') t0 = s0 * z := by simp [eG, s0]
          have h2 : ∑ t ∈ Finset.univ.erase t0, vVec r t * eG.symm (z, x') t = c0_val := by
            dsimp [c0_val]
            refine Finset.sum_congr rfl fun t ht => ?_
            simp [eG, (Finset.mem_erase.mp ht).1]
          rw [h1, h2]
        have hbij : (Finset.univ.filter fun z : ZMod (l * d) => ¬ bin r (eG.symm (z, x')) < l - h).card =
            (Finset.univ.filter fun u : ZMod (l * d) => ¬ u.val / d < l - h).card := by
          refine Finset.card_bij (fun z _ => s0 * z + c0_val)
            (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h := (Finset.mem_filter.mp hz).2
              dsimp [bin] at h; rwa [hdot_eq] at h⟩)
            (fun z₁ _ z₂ _ heq => by
              have hsub : s0 * z₁ = s0 * z₂ := add_right_cancel heq
              have := congrArg (fun a => s0 * a) hsub
              simpa [← mul_assoc, hs0_sq] using this)
            (fun u hu => ⟨s0 * (u - c0_val), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h := (Finset.mem_filter.mp hu).2
              dsimp [bin]
              rw [hdot_eq, ← mul_assoc, hs0_sq, one_mul, sub_add_cancel]
              exact h⟩, by rw [← mul_assoc, hs0_sq, one_mul, sub_add_cancel]⟩)
        rw [hbij]
        -- Count u : ZMod (l * d) with u.val / d ≥ l - h, i.e., (l - h) * d ≤ u.val < l * d
        have hnat : (Finset.univ.filter fun u : ZMod (l * d) => ¬ u.val / d < l - h).card =
            (Finset.Ico ((l - h) * d) (l * d)).card := by
          refine Finset.card_bij (fun u _ => u.val)
            (fun u hu => by
              have hu' := (Finset.mem_filter.mp hu).2
              refine Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt u⟩
              have hge : l - h ≤ u.val / d := by omega
              calc (l - h) * d ≤ (u.val / d) * d := Nat.mul_le_mul_right d hge
                _ ≤ u.val := Nat.div_mul_le_self _ _)
            (fun u₁ _ u₂ _ h => ZMod.val_injective (l * d) h)
            (fun n hn => ⟨(n : ZMod (l * d)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h1 := (Finset.mem_Ico.mp hn).1
              have h2 := (Finset.mem_Ico.mp hn).2
              rw [ZMod.val_natCast_of_lt h2]
              have : l - h ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr h1
              omega⟩, ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hn).2⟩)
        rw [hnat, Nat.card_Ico]
        have : l * d - (l - h) * d = h * d := by
          rw [← Nat.sub_mul, Nat.sub_sub_self hhl.le]
        exact this
      simp_rw [hslice, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hcard_rest : Fintype.card ({t : Fin d // t ≠ t0} → ZMod (l * d)) = (l * d) ^ (d - 1) := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      rw [hcard_rest]
    rw [hG_card]; ring
  have hc2 : ∀ row₁ r₁ row₂ r₂ sym,
      (row₁, r₁) ≠ (row₂, r₂) →
      entryFun row₁ r₁ = some sym →
      entryFun row₂ r₂ = some sym →
      row₁ ≠ row₂ ∧ r₁ ≠ r₂ ∧ entryFun row₁ r₂ = none ∧ entryFun row₂ r₁ = none := by
    intro row₁ r₁ row₂ r₂ sym hne h1 h2
    simp only [entryFun] at h1 h2
    split_ifs at h1 with hj1
    split_ifs at h2 with hj2
    set x₁ := (eRow row₁).1
    set i₁ := (eRow row₁).2
    set x₂ := (eRow row₂).1
    set i₂ := (eRow row₂).2
    set j₁ := bin r₁ x₁
    set j₂ := bin r₂ x₂
    set y₁ : G := fun t => x₁ t + ((((iVal i₁ : ℤ) - (j₁ : ℤ)) : ℤ) : ZMod (l * d)) * vVec r₁ t
    set y₂ : G := fun t => x₂ t + ((((iVal i₂ : ℤ) - (j₂ : ℤ)) : ℤ) : ZMod (l * d)) * vVec r₂ t
    have hsym1 : (y₁, (⟨j₁, hj1⟩ : Fin (l - h))) = eSym sym := by
      have h1' : eSym.symm (y₁, ⟨j₁, hj1⟩) = sym := Option.some.inj h1
      exact eSym.symm.injective (h1'.trans (eSym.symm_apply_apply sym).symm)
    have hsym2 : (y₂, (⟨j₂, hj2⟩ : Fin (l - h))) = eSym sym := by
      have h2' : eSym.symm (y₂, ⟨j₂, hj2⟩) = sym := Option.some.inj h2
      exact eSym.symm.injective (h2'.trans (eSym.symm_apply_apply sym).symm)
    have hpair_eq : (y₁, (⟨j₁, hj1⟩ : Fin (l - h))) = (y₂, (⟨j₂, hj2⟩ : Fin (l - h))) :=
      hsym1.trans hsym2.symm
    have hy_eq : y₁ = y₂ := congrArg Prod.fst hpair_eq
    have hj_eq : j₁ = j₂ := congrArg Fin.val (congrArg Prod.snd hpair_eq)
    have hbin1 : bin r₁ y₁ = iVal i₁ := hbin_shift r₁ x₁ i₁ hj1
    have hbin2 : bin r₂ y₂ = iVal i₂ := hbin_shift r₂ x₂ i₂ hj2
    -- First show r₁ ≠ r₂
    have hr_ne : r₁ ≠ r₂ := by
      intro hreq; subst hreq
      have hiVal_eq : iVal i₁ = iVal i₂ := by rw [← hbin1, hy_eq, hbin2]
      have hi_eq : i₁ = i₂ := Fin.ext (by dsimp [iVal] at hiVal_eq; omega)
      have hx_eq : x₁ = x₂ := by
        ext t
        have ht := congrFun hy_eq t
        dsimp [y₁, y₂] at ht
        rw [hi_eq, hj_eq] at ht
        exact add_right_cancel ht
      have hrow_eq : row₁ = row₂ := eRow.injective (Prod.ext hx_eq hi_eq)
      exact hne (Prod.ext hrow_eq rfl)
    -- Helper: for any r_a ≠ r_b with y = x_a + (iVal i_a - j) * v_{r_a} and bin r_b y = iVal i_b,
    -- we must have ¬ (bin r_b x_a < l - h).
    have hcross_star : ∀ (r_a r_b : Fin K) (x_a : G) (i_a i_b : Fin (h - 2)) (j : ℕ),
        r_a ≠ r_b → j < l - h →
        bin r_b (fun t => x_a t + ((((iVal i_a : ℤ) - (j : ℤ)) : ℤ) : ZMod (l * d)) * vVec r_a t) = iVal i_b →
        ¬ bin r_b x_a < l - h := by
      intro r_a r_b x_a i_a i_b j hrab hj_lt hbin_y hba_lt
      set s : ℤ := ((iVal i_a : ℤ) - (j : ℤ)) * signDot (v r_b) (v r_a)
      have hs_abs : |s| < (d : ℤ) := by
        have hdot_ab := hdot r_b r_a (Ne.symm hrab)
        have hdiff_nn : 0 ≤ (iVal i_a : ℤ) - (j : ℤ) := by
          have := hiVal_ge i_a; omega
        have hdiff_le : (iVal i_a : ℤ) - (j : ℤ) ≤ (l : ℤ) := by
          have := hiVal_lt i_a; omega
        rw [abs_mul, abs_of_nonneg hdiff_nn]
        have : ((iVal i_a : ℤ) - (j : ℤ)) * |signDot (v r_b) (v r_a)| ≤
            (l : ℤ) * |signDot (v r_b) (v r_a)| :=
          mul_le_mul_of_nonneg_right hdiff_le (abs_nonneg _)
        omega
      have hvDot_y : vDot r_b (fun t => x_a t + ((((iVal i_a : ℤ) - (j : ℤ)) : ℤ) : ZMod (l * d)) * vVec r_a t) =
          vDot r_b x_a + (s : ZMod (l * d)) := by
        rw [hvDot_add_smul r_a r_b x_a, hvDot_pair]
        dsimp [s]; push_cast; ring
      dsimp [bin] at hbin_y hba_lt
      rw [hvDot_y] at hbin_y
      set b₁ := (vDot r_b x_a).val / d
      set rem₁ := (vDot r_b x_a).val % d
      have hrem1_lt : rem₁ < d := Nat.mod_lt _ (by omega)
      have hval_x : (vDot r_b x_a).val = b₁ * d + rem₁ := by
        have hdm := (Nat.div_add_mod (vDot r_b x_a).val d).symm
        rw [Nat.mul_comm d b₁] at hdm; exact hdm
      have hcast_x : vDot r_b x_a = (((b₁ * d + rem₁ : ℕ) : ℤ) : ZMod (l * d)) := by
        rw [Int.cast_natCast, ← hval_x, ZMod.natCast_zmod_val]
      set z : ℤ := (b₁ * d + rem₁ : ℕ) + s
      have hz_cast : vDot r_b x_a + (s : ZMod (l * d)) = (z : ZMod (l * d)) := by
        rw [hcast_x]; dsimp [z]; push_cast; ring
      rw [hz_cast] at hbin_y
      have hi_b_ge : l - h + 1 ≤ iVal i_b := hiVal_ge i_b
      have hi_b_lt : iVal i_b < l - 1 := hiVal_lt i_b
      have hs_lo : -(d : ℤ) < s := (abs_lt.mp hs_abs).1
      have hs_hi : s < (d : ℤ) := (abs_lt.mp hs_abs).2
      have hz_gt : -(d : ℤ) < z := by dsimp [z]; omega
      by_cases hz0 : 0 ≤ z
      · -- Since b₁ < l - h ≤ l - 3, b₁ + 2 ≤ l, so z < (b₁ + 2) * d ≤ l * d!
        have hz_lt_b2 : z < (((b₁ + 2) * d : ℕ) : ℤ) := by
          dsimp [z]; push_cast; nlinarith
        have hb2_le : (b₁ + 2) * d ≤ l * d := Nat.mul_le_mul_right d (by omega)
        have hz_toNat_lt_b2 : z.toNat < (b₁ + 2) * d := by omega
        have hz_toNat_lt_ld : z.toNat < l * d := lt_of_lt_of_le hz_toNat_lt_b2 hb2_le
        have hz_nat : (z : ZMod (l * d)) = ((z.toNat : ℕ) : ZMod (l * d)) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]
        rw [hz_nat, ZMod.val_natCast_of_lt hz_toNat_lt_ld] at hbin_y
        have hdiv_lt : z.toNat / d < b₁ + 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hz_toNat_lt_b2
        omega
      · -- z < 0: then z + l * d ∈ [(l - 1) * d, l * d), so bin = l - 1
        have hz_add_nn : 0 ≤ z + ((l * d : ℕ) : ℤ) := by
          have : (d : ℤ) ≤ ((l * d : ℕ) : ℤ) := by
            have : d ≤ l * d := Nat.le_mul_of_pos_left d (by omega)
            exact_mod_cast this
          omega
        have hz_add_toNat_lt : (z + ((l * d : ℕ) : ℤ)).toNat < l * d := by omega
        have hz_nat : (z : ZMod (l * d)) = (((z + ((l * d : ℕ) : ℤ)).toNat : ℕ) : ZMod (l * d)) := by
          symm
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hz_add_nn, Int.cast_add, Int.cast_natCast,
            ZMod.natCast_self, add_zero]
        rw [hz_nat, ZMod.val_natCast_of_lt hz_add_toNat_lt] at hbin_y
        have hz_ge : (l - 1) * d ≤ (z + ((l * d : ℕ) : ℤ)).toNat := by
          have hld_eq : (l - 1) * d + d = l * d := by
            have : (l - 1 + 1) * d = l * d := by congr 1; omega
            linarith
          have hld_eqZ : (((l - 1) * d : ℕ) : ℤ) + (d : ℤ) = ((l * d : ℕ) : ℤ) := by exact_mod_cast hld_eq
          omega
        have hdiv_ge : l - 1 ≤ (z + ((l * d : ℕ) : ℤ)).toNat / d :=
          (Nat.le_div_iff_mul_le (by omega)).mpr hz_ge
        omega
    have h12 : ¬ bin r₂ x₁ < l - h :=
      hcross_star r₁ r₂ x₁ i₁ i₂ j₁ hr_ne hj1 (by change bin r₂ y₁ = iVal i₂; rw [hy_eq]; exact hbin2)
    have h21 : ¬ bin r₁ x₂ < l - h :=
      hcross_star r₂ r₁ x₂ i₂ i₁ j₂ (Ne.symm hr_ne) hj2 (by change bin r₁ y₂ = iVal i₁; rw [← hy_eq]; exact hbin1)
    have hrow_ne : row₁ ≠ row₂ := by
      intro heq; subst heq; exact h12 hj2
    refine ⟨hrow_ne, hr_ne, ?_, ?_⟩
    · simp [entryFun, x₁, h12]
    · simp [entryFun, x₂, h21]
  obtain ⟨S, hS_le, hP⟩ := pda_of_entry_restrict hK hF_pos hZ_lt entryFun hc1 hc2
  exact ⟨S, by simpa using hS_le, hP⟩

/-- **Theorem 4** (`thm:modbin`): For every fixed `γ ∈ (0, 1)` and `c > c₀(γ)`, there exists
`C > 0` such that `F^*_{γ, c}(K) ≤ K^{C log log(K + 2)}` for all integers `K ≥ 2`. -/
theorem theorem_modbin {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : c0 γ < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 2 ≤ K →
      ∃ F : ℕ, HasPDA γ c K F ∧
        (F : ℝ) ≤ (K : ℝ) ^ (C * Real.log (Real.log ((K : ℝ) + 2))) := by
  obtain ⟨l, h, hh3, hlh, hhl, hl2, hγ_le, hc_lt⟩ := exists_modbin_params hγ0 hγ1 hc
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hh2_pos : (0 : ℝ) < ((h - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have hlt : Real.exp (1 / 2) < 2 := by
      have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2)]
    have := Real.log_lt_log (Real.exp_pos _) hlt
    rwa [Real.log_exp] at this
  have hlog4_gt1 : 1 < Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith
  have hll4_pos : 0 < Real.log (Real.log 4) := Real.log_pos hlog4_gt1
  -- Explicit constant C depending only on l, h
  set A : ℝ := 16 * (l : ℝ) ^ 2 + 2
  have hA_pos : 0 < A := by positivity
  set M1 : ℝ := max (Real.log ((l : ℝ) * A)) 0 / Real.log (Real.log 4) + 1
  set M2 : ℝ := max (Real.log ((h - 2 : ℕ) : ℝ)) 0 / (Real.log 2 * Real.log (Real.log 4))
  set C : ℝ := A * M1 + M2 + 1
  have hC_pos : 0 < C := by
    have hM1 : 0 < M1 := by positivity
    have hM2 : 0 ≤ M2 := by positivity
    positivity
  refine ⟨C, hC_pos, fun K hK => ?_⟩
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hlogK_ge : Real.log 2 ≤ Real.log (K : ℝ) := Real.log_le_log (by norm_num) hK_ge2
  have hlogK_pos : 0 < Real.log (K : ℝ) := lt_of_lt_of_le hlog2_pos hlogK_ge
  have hlogK2_ge : Real.log 4 ≤ Real.log ((K : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hllK2_ge : Real.log (Real.log 4) ≤ Real.log (Real.log ((K : ℝ) + 2)) :=
    Real.log_le_log (by linarith) hlogK2_ge
  have hllK2_pos : 0 < Real.log (Real.log ((K : ℝ) + 2)) := lt_of_lt_of_le hll4_pos hllK2_ge
  let d : ℕ := Nat.ceil (8 * (l : ℝ) ^ 2 * Real.log (2 * (K : ℝ)))
  have hd_ge : 8 * (l : ℝ) ^ 2 * Real.log (2 * (K : ℝ)) ≤ (d : ℝ) := Nat.le_ceil _
  have hd_pos : 1 ≤ d := by
    have h1 : (0 : ℝ) < 8 * (l : ℝ) ^ 2 * Real.log (2 * (K : ℝ)) := by
      have : (1 : ℝ) < 2 * (K : ℝ) := by linarith
      have := Real.log_pos this
      positivity
    have : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le h1 hd_ge
    have : 0 < d := by exact_mod_cast this
    omega
  obtain ⟨v, hdot⟩ := exists_near_orthogonal_signs hK hl2 hd_ge
  obtain ⟨S, hS_le, hP⟩ := modBinPDA_exists (by omega) hh3 hlh hhl hd_pos v hdot
  let F := (h - 2) * (l * d) ^ d
  have hF_pos : 0 < F := Nat.mul_pos (by omega) (pow_pos (Nat.mul_pos (by omega) (by omega)) d)
  have hHas : HasPDA γ c K F := by
    refine ⟨hF_pos, h * (h - 2) * d * (l * d) ^ (d - 1), S, hP, ?_, ?_⟩
    · -- Z / F = h / l ≤ γ
      have hld_pow : (l * d) ^ d = l * d * (l * d) ^ (d - 1) := by
        rw [← pow_succ', show d - 1 + 1 = d by omega]
      have hF_eq : (F : ℝ) = ((l : ℝ) * (((h - 2 : ℕ) : ℝ) * (d : ℝ) * ((l * d : ℕ) : ℝ) ^ (d - 1))) := by
        dsimp [F]; rw [hld_pow]; push_cast; ring
      have hZ_eq : ((h * (h - 2) * d * (l * d) ^ (d - 1) : ℕ) : ℝ) =
          (h : ℝ) * (((h - 2 : ℕ) : ℝ) * (d : ℝ) * ((l * d : ℕ) : ℝ) ^ (d - 1)) := by
        push_cast; ring
      have hfac_pos : 0 < ((h - 2 : ℕ) : ℝ) * (d : ℝ) * ((l * d : ℕ) : ℝ) ^ (d - 1) := by
        have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hldR : (0 : ℝ) < ((l * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
        positivity
      rw [hZ_eq, hF_eq, mul_div_mul_right _ _ hfac_pos.ne']
      exact hγ_le
    · -- S / F ≤ (l - h) / (h - 2) < c
      have hpow_pos : (0 : ℝ) < (((l * d) ^ d : ℕ) : ℝ) := by
        have : 0 < (l * d) ^ d := pow_pos (Nat.mul_pos (by omega) (by omega)) d
        exact_mod_cast this
      have hS_leR : (S : ℝ) ≤ (((l - h) * (l * d) ^ d : ℕ) : ℝ) := by exact_mod_cast hS_le
      have hF_posR : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF_pos
      calc (S : ℝ) / (F : ℝ)
          ≤ (((l - h) * (l * d) ^ d : ℕ) : ℝ) / (F : ℝ) := div_le_div_of_nonneg_right hS_leR hF_posR.le
        _ = ((l - h : ℕ) : ℝ) / ((h - 2 : ℕ) : ℝ) := by
            dsimp [F]; rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hpow_pos.ne']
        _ ≤ c := hc_lt.le
  refine ⟨F, hHas, ?_⟩
  -- Bound F ≤ K^(C * log(log(K + 2))) via logs
  have hlog2K : Real.log (2 * (K : ℝ)) ≤ 2 * Real.log (K : ℝ) := by
    rw [Real.log_mul (by norm_num) hK_pos.ne']; linarith
  have hd_ub : (d : ℝ) ≤ A * Real.log (K : ℝ) := by
    have hceil_lt : (d : ℝ) < 8 * (l : ℝ) ^ 2 * Real.log (2 * (K : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by
        have : (1 : ℝ) ≤ 2 * (K : ℝ) := by linarith
        have := Real.log_nonneg this
        positivity)
    have h1_le : (1 : ℝ) ≤ 2 * Real.log (K : ℝ) := by linarith
    have h8 : 8 * (l : ℝ) ^ 2 * Real.log (2 * (K : ℝ)) ≤ 16 * (l : ℝ) ^ 2 * Real.log (K : ℝ) := by
      have : 0 ≤ 8 * (l : ℝ) ^ 2 := by positivity
      nlinarith
    dsimp [A]; linarith
  have hld_ub : (l : ℝ) * (d : ℝ) ≤ (l : ℝ) * A * Real.log ((K : ℝ) + 2) := by
    have hlog_mono : Real.log (K : ℝ) ≤ Real.log ((K : ℝ) + 2) :=
      Real.log_le_log hK_pos (by linarith)
    calc (l : ℝ) * (d : ℝ)
        ≤ (l : ℝ) * (A * Real.log (K : ℝ)) := mul_le_mul_of_nonneg_left hd_ub hl_pos.le
      _ ≤ (l : ℝ) * (A * Real.log ((K : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_mono hA_pos.le) hl_pos.le
      _ = (l : ℝ) * A * Real.log ((K : ℝ) + 2) := by ring
  have hlog_ld : Real.log ((l : ℝ) * (d : ℝ)) ≤ M1 * Real.log (Real.log ((K : ℝ) + 2)) := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h1 : Real.log ((l : ℝ) * (d : ℝ)) ≤
        Real.log ((l : ℝ) * A) + Real.log (Real.log ((K : ℝ) + 2)) := by
      rw [← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity) hld_ub
    have h2 : Real.log ((l : ℝ) * A) ≤
        (max (Real.log ((l : ℝ) * A)) 0 / Real.log (Real.log 4)) * Real.log (Real.log ((K : ℝ) + 2)) := by
      calc Real.log ((l : ℝ) * A)
          ≤ max (Real.log ((l : ℝ) * A)) 0 := le_max_left _ _
        _ = (max (Real.log ((l : ℝ) * A)) 0 / Real.log (Real.log 4)) * Real.log (Real.log 4) := by
            field_simp [hll4_pos.ne']
        _ ≤ (max (Real.log ((l : ℝ) * A)) 0 / Real.log (Real.log 4)) * Real.log (Real.log ((K : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hllK2_ge (by positivity)
    dsimp [M1]; nlinarith
  have hlog_h2 : Real.log ((h - 2 : ℕ) : ℝ) ≤
      M2 * Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2)) := by
    have hprod_le : Real.log 2 * Real.log (Real.log 4) ≤
        Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2)) :=
      mul_le_mul hlogK_ge hllK2_ge hll4_pos.le hlogK_pos.le
    calc Real.log ((h - 2 : ℕ) : ℝ)
        ≤ max (Real.log ((h - 2 : ℕ) : ℝ)) 0 := le_max_left _ _
      _ = M2 * (Real.log 2 * Real.log (Real.log 4)) := by
          dsimp [M2]; field_simp [(mul_pos hlog2_pos hll4_pos).ne']
      _ ≤ M2 * (Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = M2 * Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2)) := by ring
  have hlogF : Real.log (F : ℝ) ≤ C * Real.log (Real.log ((K : ℝ) + 2)) * Real.log (K : ℝ) := by
    have hldR : (0 : ℝ) < (l : ℝ) * (d : ℝ) := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      positivity
    have hF_cast : (F : ℝ) = ((h - 2 : ℕ) : ℝ) * ((l : ℝ) * (d : ℝ)) ^ d := by
      dsimp [F]; push_cast; ring
    rw [hF_cast, Real.log_mul hh2_pos.ne' (pow_pos hldR d).ne', Real.log_pow]
    have hd_log : (d : ℝ) * Real.log ((l : ℝ) * (d : ℝ)) ≤
        A * M1 * Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2)) := by
      have hM1_nn : 0 ≤ M1 * Real.log (Real.log ((K : ℝ) + 2)) := by positivity
      calc (d : ℝ) * Real.log ((l : ℝ) * (d : ℝ))
          ≤ (d : ℝ) * (M1 * Real.log (Real.log ((K : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left hlog_ld (Nat.cast_nonneg d)
        _ ≤ (A * Real.log (K : ℝ)) * (M1 * Real.log (Real.log ((K : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_right hd_ub hM1_nn
        _ = A * M1 * Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2)) := by ring
    dsimp [C]
    have hrem : 0 ≤ Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2)) := by positivity
    nlinarith
  have hF_posR : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF_pos
  rw [← Real.exp_log hF_posR, Real.rpow_def_of_pos hK_pos]
  exact Real.exp_le_exp.mpr (by linarith)

/-! ## Section 5.3: Corollary 3 (`cor:phase`) — Universal Phase Transition -/

/-- Helper: `log K * log(log(K + 2)) = o(K^β)` for every `β > 0`. -/
lemma log_mul_log_log_isLittleO_rpow {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun K : ℕ => Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2)) / (K : ℝ) ^ β)
      atTop (𝓝 0) := by
  -- Use log(log(K + 2)) ≤ log(K + 2) ≤ 2 * log K for large K, and (log K)^2 / K^β → 0
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (β / 2)) atTop (𝓝 0) := by
    have := isLittleO_log_rpow_atTop (by positivity : 0 < β / 2)
    simpa [Asymptotics.isLittleO_iff_tendsto'] using this.tendsto_div_nhds_zero
  have hsq : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x ^ β) atTop (𝓝 0) := by
    have hmul := h1.mul h1
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_mul_div_comm, ← sq, ← Real.rpow_add hx]
    congr 2; ring
  have h2sq : Tendsto (fun K : ℕ => 2 * ((Real.log (K : ℝ)) ^ 2 / (K : ℝ) ^ β)) atTop (𝓝 0) := by
    simpa using (hsq.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  refine squeeze_zero' ?_ ?_ h2sq
  · filter_upwards [eventually_ge_atTop 2] with K hK
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
    have hlogK : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by linarith)
    have hlogK2 : 1 ≤ Real.log ((K : ℝ) + 2) := by
      have : Real.exp 1 ≤ (K : ℝ) + 2 := le_trans Real.exp_one_lt_d9.le (by linarith)
      have := Real.log_le_log (Real.exp_pos 1) this
      rwa [Real.log_exp] at this
    have hll : 0 ≤ Real.log (Real.log ((K : ℝ) + 2)) := Real.log_nonneg hlogK2
    exact div_nonneg (mul_nonneg hlogK hll) (Real.rpow_pos_of_pos hK_pos β).le
  · filter_upwards [eventually_ge_atTop 2] with K hK
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
    have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by linarith)
    have hll_le : Real.log (Real.log ((K : ℝ) + 2)) ≤ 2 * Real.log (K : ℝ) := by
      have hlog_le_id : Real.log (Real.log ((K : ℝ) + 2)) ≤ Real.log ((K : ℝ) + 2) := by
        have hpos : 0 < Real.log ((K : ℝ) + 2) := Real.log_pos (by linarith)
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hK2_le : Real.log ((K : ℝ) + 2) ≤ 2 * Real.log (K : ℝ) := by
        have hle : (K : ℝ) + 2 ≤ (K : ℝ) ^ 2 := by nlinarith
        have := Real.log_le_log (by linarith) hle
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      linarith
    have hnum : Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2)) ≤ 2 * (Real.log (K : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hll_le hlogK_nn
      linarith
    have hden : 0 < (K : ℝ) ^ β := Real.rpow_pos_of_pos hK_pos β
    calc Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2)) / (K : ℝ) ^ β
        ≤ 2 * (Real.log (K : ℝ)) ^ 2 / (K : ℝ) ^ β := div_le_div_of_nonneg_right hnum hden.le
      _ = 2 * ((Real.log (K : ℝ)) ^ 2 / (K : ℝ) ^ β) := by ring

/-- **Corollary 3** (`cor:phase`): Universal discontinuous phase transition across `c₀(γ)`:
- (a) For `c < c₀(γ)`, `F^*_{γ, c}(K) = ⊤` for all sufficiently large `K`.
- (b) At `c = c₀(γ)`, `F^*_{γ, c₀(γ)}(K) ≥ 2^{(h₂(γ)/2 - o(1)) K}`.
- (c) For `c > c₀(γ)`, `F^*_{γ, c}(K) ≤ K^{C log log(K + 2)}`, and in particular no
  stretched-exponential lower bound `exp(α K^β)` (`α, β > 0`) can hold for all large `K`. -/
theorem corollary_phase_transition {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ c : ℝ, c < c0 γ → ∀ᶠ K : ℕ in atTop, FStar γ c K = ⊤) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ K : ℕ in atTop, ∀ F : ℕ, HasPDA γ (c0 γ) K F →
      (2 : ℝ) ^ ((h2 γ / 2 - δ) * (K : ℝ)) ≤ (F : ℝ)) ∧
    (∀ c : ℝ, c0 γ < c →
      (∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 2 ≤ K →
        ∃ F : ℕ, HasPDA γ c K F ∧ (F : ℝ) ≤ (K : ℝ) ^ (C * Real.log (Real.log ((K : ℝ) + 2)))) ∧
      (∀ α β : ℝ, 0 < α → 0 < β →
        ¬ (∀ᶠ K : ℕ in atTop, ∀ F : ℕ, HasPDA γ c K F → Real.exp (α * (K : ℝ) ^ β) ≤ (F : ℝ)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    by_cases hc0 : 0 < c
    · filter_upwards [eventually_gt_atTop (Nat.ceil (c / (γ * (c0 γ - c))))] with K hK
      have hK_gt : c / (γ * (c0 γ - c)) < (K : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hK)
      exact theorem_asymp_converse_b_infeasible hγ0 hγ1 hc0 hc hK_gt
    · push Not at hc0
      filter_upwards with K
      apply FStar_eq_top_of_not_exists
      intro F ⟨hF, Z, S, ⟨P⟩, _, hSF⟩
      have hpos : (0 : ℝ) < (S : ℝ) / (F : ℝ) :=
        div_pos (Nat.cast_pos.mpr P.hS) (Nat.cast_pos.mpr P.hF)
      linarith
  · intro δ hδ
    exact theorem_asymp_converse_b_c0 hγ0 hγ1 δ hδ
  · intro c hc
    obtain ⟨C, hC_pos, hmod⟩ := theorem_modbin hγ0 hγ1 hc
    refine ⟨⟨C, hC_pos, hmod⟩, fun α β hα hβ hcontra => ?_⟩
    have htend := (log_mul_log_log_isLittleO_rpow hβ).const_mul C
    rw [mul_zero] at htend
    have hlt : ∀ᶠ K : ℕ in atTop,
        C * (Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2)) / (K : ℝ) ^ β) < α :=
      htend.eventually (Iio_mem_nhds hα)
    have hboth := (hcontra.and hlt).and (eventually_ge_atTop 2)
    obtain ⟨K, ⟨hK_lb, hK_lt⟩, hK2⟩ := hboth.exists
    obtain ⟨F, hHas, hF_ub⟩ := hmod K hK2
    have hF_lb := hK_lb F hHas
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hKβ_pos : 0 < (K : ℝ) ^ β := Real.rpow_pos_of_pos hK_pos β
    have hF_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hHas.1
    have hexp_lt : (K : ℝ) ^ (C * Real.log (Real.log ((K : ℝ) + 2))) < Real.exp (α * (K : ℝ) ^ β) := by
      rw [Real.rpow_def_of_pos hK_pos]
      apply Real.exp_lt_exp.mpr
      have h1 : C * Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2)) < α * (K : ℝ) ^ β := by
        have h2 : C * (Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2)) / (K : ℝ) ^ β) *
            (K : ℝ) ^ β < α * (K : ℝ) ^ β :=
          mul_lt_mul_of_pos_right hK_lt hKβ_pos
        have h3 : C * (Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2)) / (K : ℝ) ^ β) *
            (K : ℝ) ^ β = C * Real.log (K : ℝ) * Real.log (Real.log ((K : ℝ) + 2)) := by
          field_simp [hKβ_pos.ne']
        linarith
      linarith
    linarith

end InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds
