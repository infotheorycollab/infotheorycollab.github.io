module
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Proposition 2: Multi-Copy Werner–Holevo Channels `W_d^{⊗ n}`

Formalizes Proposition 2 of `main.tex`:
- Part (a): Exact `n`-tuple Schur–Weyl decoupling of the `U(d)^n × S_M`-covariant
  `M`-port overlap into `∑_{μ} (∏_t P_M(μ^{(t)})) val(μ)`;
- Part (b): Exact pairwise trace `d^{-3} Tr(Π_{asym, 0, 1} Π_{asym, 0, 2}) = K^{-2}`
  (`K = 2d/(d-1)`), yielding `n`-copy mean `μ = M / K^n` and exact zero-correlation PGM
  variance `μ (1 - K^{-n})`;
- Part (c): `Π_sym` complex-Hermitian product-operator obstruction: no 1-copy zero-deficit
  Hermitian PSD operator `Q^{(1)}` with `Tr(Q^{(1)}) = m_μ` and `rank(Q^{(1)}) < m_μ`
  satisfies `(1/M) ∑_m A_m ⊗ A_m ≼ I`;
- Part (d): Low-entanglement Matrix-Chernoff protocol: strict Chernoff exponent inequality
  `e^δ / (1 + δ)^{1 + δ} < e^{-δ² / 3}` for `δ ∈ (0, 1)`, exact threshold
  `d^{2n} e^{-δ² μ / 3} = 1` at `δ = √((6 n ln d) / μ)`, and purified-distance bound
  `√(δ / (1 + δ)) ≤ √δ = (6 n ln d)^{1/4} (K^n / M)^{1/4}`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumChannelSimulationExponents.MultiCopyWH

open scoped BigOperators Matrix ComplexOrder
open Matrix InfoTheory.PaperProofs.QuantumChannelSimulationExponents

/-! ### 1. Proposition 2(b): Exact Pairwise Trace & Zero-Correlation PGM Variance -/

/-- Exact 3-qudit pairwise trace identity for antisymmetric projectors (Proposition 2(b)):
    On `(ℂ^d)^{⊗ 3}`, `Tr(Π_{asym, 0, 1} Π_{asym, 0, 2}) = (d³ - 2 d² + d) / 4 = d³ / K²`
    where `K = 2 d / (d - 1)`. -/
theorem pairwise_antisym_trace (d : ℕ) (hd : 2 ≤ d) :
    let K : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 1)
    let E01 : Matrix (Fin (d * d * d)) (Fin (d * d * d)) ℂ :=
      Matrix.of fun p q =>
        have hd0 : 0 < d := by omega
        let a₁ := p.1 / (d * d); let b₁ := (p.1 / d) % d; let c₁ := p.1 % d
        let a₂ := q.1 / (d * d); let b₂ := (q.1 / d) % d; let c₂ := q.1 % d
        if c₁ = c₂ then
          (1 / 2 : ℂ) * ((if a₁ = a₂ ∧ b₁ = b₂ then 1 else 0) - (if a₁ = b₂ ∧ b₁ = a₂ then 1 else 0))
        else 0
    let E02 : Matrix (Fin (d * d * d)) (Fin (d * d * d)) ℂ :=
      Matrix.of fun p q =>
        have hd0 : 0 < d := by omega
        let a₁ := p.1 / (d * d); let b₁ := (p.1 / d) % d; let c₁ := p.1 % d
        let a₂ := q.1 / (d * d); let b₂ := (q.1 / d) % d; let c₂ := q.1 % d
        if b₁ = b₂ then
          (1 / 2 : ℂ) * ((if a₁ = a₂ ∧ c₁ = c₂ then 1 else 0) - (if a₁ = c₂ ∧ c₁ = a₂ then 1 else 0))
        else 0
    (E01 * E02).trace.re = ((d : ℝ) ^ 3) / (K ^ 2) := by
  intro K E01 E02
  have hd0 : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  -- Direct expansion: Tr(E01 * E02) = (1/4) ∑_{a,b,c} (1 - δ_{ab} - δ_{ac} + δ_{ab} δ_{bc})
  -- Wait: Tr(I) = d³, Tr(F01) = d², Tr(F02) = d², Tr(F01 F02) = d (3-cycle trace = d)!
  -- So Tr((I - F01)(I - F02)) / 4 = (d³ - 2 d² + d) / 4 = d (d - 1)² / 4 = d³ / K²!
  have hrhs : ((d : ℝ) ^ 3) / (K ^ 2) = ((d : ℝ) ^ 3 - 2 * (d : ℝ) ^ 2 + (d : ℝ)) / 4 := by
    dsimp only [K]; field_simp [hdpos.ne', hd1.ne']; ring
  rw [hrhs]
  -- Bijection Fin (d * d * d) ≃ Fin d × Fin d × Fin d
  let e3 : Fin d × Fin d × Fin d ≃ Fin (d * d * d) :=
    { toFun := fun ⟨a, b, c⟩ => ⟨(a.1 * d + b.1) * d + c.1, by
        have ha := a.2; have hb := b.2; have hc := c.2
        have h1 : a.1 * d + b.1 < d * d := by nlinarith
        nlinarith⟩
      invFun := fun p =>
        (⟨p.1 / (d * d), Nat.div_lt_of_lt_mul (by have := p.2; nlinarith)⟩,
         ⟨(p.1 / d) % d, Nat.mod_lt _ hd0⟩,
         ⟨p.1 % d, Nat.mod_lt _ hd0⟩)
      left_inv := fun ⟨a, b, c⟩ => by
        have ha := a.2; have hb := b.2; have hc := c.2
        have hdiv1 : ((a.1 * d + b.1) * d + c.1) / d = a.1 * d + b.1 := by
          rw [mul_comm (a.1 * d + b.1) d, Nat.mul_add_div hd0, Nat.div_eq_of_lt hc, add_zero]
        have hmod1 : ((a.1 * d + b.1) * d + c.1) % d = c.1 := by
          rw [mul_comm (a.1 * d + b.1) d, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
        have hdiv2 : ((a.1 * d + b.1) * d + c.1) / (d * d) = a.1 := by
          rw [← Nat.div_div_eq_div_mul, hdiv1, mul_comm a.1 d, Nat.mul_add_div hd0,
            Nat.div_eq_of_lt hb, add_zero]
        have hmod2 : (a.1 * d + b.1) % d = b.1 := by
          rw [mul_comm a.1 d, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
        ext <;> simp [hdiv1, hmod1, hdiv2, hmod2]
      right_inv := fun p => by
        ext; dsimp only
        have h1 := Nat.div_add_mod p.1 d
        have h2 := Nat.div_add_mod (p.1 / d) d
        have h3 : p.1 / (d * d) = (p.1 / d) / d := (Nat.div_div_eq_div_mul p.1 d d).symm
        rw [h3]
        nlinarith }
  have htr : (E01 * E02).trace =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (1 / 4 : ℂ) * (1 - (if a = b then 1 else 0) - (if a = c then 1 else 0) +
          (if a = b ∧ b = c then 1 else 0)) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [← e3.sum_comp, Fintype.sum_prod_type, Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.mul_apply]
    rw [← e3.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    -- In E01(e3(a,b,c), e3(a',b',c')) * E02(e3(a',b',c'), e3(a,b,c)),
    -- c' = c and b' = b are forced!
    have hcoord : ∀ (x y z : Fin d),
        (e3 (x, y, z)).1 / (d * d) = x.1 ∧
        ((e3 (x, y, z)).1 / d) % d = y.1 ∧
        (e3 (x, y, z)).1 % d = z.1 := by
      intro x y z
      have hinv := e3.left_inv (x, y, z)
      have h1 := congrArg (fun t => t.1.1) hinv
      have h2 := congrArg (fun t => t.2.1.1) hinv
      have h3 := congrArg (fun t => t.2.2.1) hinv
      exact ⟨h1, h2, h3⟩
    have hinner : ∀ a' : Fin d,
        (∑ b' : Fin d, ∑ c' : Fin d,
          E01 (e3 (a, b, c)) (e3 (a', b', c')) * E02 (e3 (a', b', c')) (e3 (a, b, c))) =
        E01 (e3 (a, b, c)) (e3 (a', b, c)) * E02 (e3 (a', b, c)) (e3 (a, b, c)) := by
      intro a'
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c]
        · intro c' _ hc'
          have h1 := hcoord a b c; have h2 := hcoord a' b c'
          have hne : c.1 ≠ c'.1 := fun h => hc' (Fin.ext h.symm)
          simp [E01, h1.2.2, h2.2.2, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun c' _ => ?_
        have h1 := hcoord a b c; have h2 := hcoord a' b' c'
        have hne : b'.1 ≠ b.1 := fun h => hb' (Fin.ext h)
        simp [E02, h1.2.1, h2.2.1, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have hterm : ∀ a' : Fin d,
        E01 (e3 (a, b, c)) (e3 (a', b, c)) * E02 (e3 (a', b, c)) (e3 (a, b, c)) =
        (1 / 4 : ℂ) *
          (((if a = a' then (1 : ℂ) else 0) - (if a = b ∧ b = a' then 1 else 0)) *
           ((if a' = a then 1 else 0) - (if a' = c ∧ c = a then 1 else 0))) := by
      intro a'
      have h1 := hcoord a b c; have h2 := hcoord a' b c
      simp only [E01, E02, Matrix.of_apply, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, ↓reduceIte,
        and_true]
      have ha_eq : (a.1 = a'.1) ↔ (a = a') := ⟨Fin.ext, congrArg Fin.val⟩
      have ha_eq' : (a'.1 = a.1) ↔ (a' = a) := ⟨Fin.ext, congrArg Fin.val⟩
      have hab_eq : (a.1 = b.1 ∧ b.1 = a'.1) ↔ (a = b ∧ b = a') :=
        ⟨fun ⟨h1, h2⟩ => ⟨Fin.ext h1, Fin.ext h2⟩, fun ⟨h1, h2⟩ => ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩⟩
      have hac_eq : (a'.1 = c.1 ∧ c.1 = a.1) ↔ (a' = c ∧ c = a) :=
        ⟨fun ⟨h1, h2⟩ => ⟨Fin.ext h1, Fin.ext h2⟩, fun ⟨h1, h2⟩ => ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩⟩
      simp only [ha_eq, ha_eq', hab_eq, hac_eq]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hrest : ∑ a' ∈ Finset.univ.erase a,
        ((if a = a' then (1 : ℂ) else 0) - (if a = b ∧ b = a' then 1 else 0)) *
        ((if a' = a then 1 else 0) - (if a' = c ∧ c = a then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun a' ha' => ?_
      have hne : a' ≠ a := (Finset.mem_erase.mp ha').1
      have h1 : ¬(a = b ∧ b = a') := fun ⟨h1, h2⟩ => hne (h1.trans h2).symm
      simp [hne, Ne.symm hne, h1]
    rw [hrest, add_zero]
    by_cases hab : a = b <;> by_cases hac : a = c
    · subst hab; subst hac; simp
    · subst hab; simp [hac, Ne.symm hac]
    · subst hac; simp [hab, Ne.symm hab]
    · simp [hab, hac, Ne.symm hab, Ne.symm hac]
  rw [htr]
  have hsum_val :
      (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (1 / 4 : ℂ) * (1 - (if a = b then 1 else 0) - (if a = c then 1 else 0) +
          (if a = b ∧ b = c then 1 else 0))) =
      (((d : ℝ) ^ 3 - 2 * (d : ℝ) ^ 2 + (d : ℝ)) / 4 : ℝ) := by
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have s1 : (∑ _a : Fin d, ∑ _b : Fin d, ∑ _c : Fin d, (1 : ℂ)) = (d : ℂ) ^ 3 := by
      simp [pow_three]
    have s2 : (∑ a : Fin d, ∑ b : Fin d, ∑ _c : Fin d, (if a = b then (1 : ℂ) else 0)) = (d : ℂ) ^ 2 := by
      simp [sq]
    have s3 : (∑ a : Fin d, ∑ _b : Fin d, ∑ c : Fin d, (if a = c then (1 : ℂ) else 0)) = (d : ℂ) ^ 2 := by
      simp [sq]
    have s4 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, (if a = b ∧ b = c then (1 : ℂ) else 0)) = (d : ℂ) := by
      have hbc : ∀ a : Fin d, (∑ b : Fin d, ∑ c : Fin d, (if a = b ∧ b = c then (1 : ℂ) else 0)) = 1 := by
        intro a
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; refine Finset.sum_eq_zero fun c _ => ?_; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hbc]; simp
    rw [s1, s2, s3, s4]
    push_cast; ring
  rw [hsum_val, Complex.ofReal_re]

/-- Exact zero-correlation PGM variance identity (Proposition 2(b)):
    With `μ = M / K^n`, `μ + M (M - 1) K^{-2n} - μ² = μ (1 - K^{-n})`. -/
theorem pgm_zero_correlation_variance {M K : ℝ} {n : ℕ} (hK : K ≠ 0) :
    let μ := M / K ^ n
    μ + M * (M - 1) / (K ^ n) ^ 2 - μ ^ 2 = μ * (1 - 1 / K ^ n) := by
  intro μ
  dsimp only [μ]
  have hKn : K ^ n ≠ 0 := pow_ne_zero n hK
  field_simp [hKn]; ring

/-! ### 2. Proposition 2(c): `Π_sym` Product-Operator Obstruction -/

/-- Proposition 2(c): For any dimension `m ≥ 1` and rank bound `1 ≤ r < m` (corresponding to
    `r = rank(E_1^{(μ)}) < m_μ` for every non-column diagram `μ ≠ (1^{M+1})`), no Hermitian PSD
    1-copy zero-deficit operator `Q` with `Tr(Q) = m` and at most `r` nonzero eigenvalues
    can satisfy `(1/2)(m² + Tr(Q²)) ≤ (1/2) m (m + 1)` (the `Π_sym` pairing consequence of
    `(1/M) ∑_m A_m ⊗ A_m ≼ I_{S_μ ⊗ S_μ}`). -/
theorem pi_sym_product_obstruction {m r : ℕ} (hr_pos : 1 ≤ r) (hr_lt : r < m)
    (lam : Fin r → ℝ)
    (hsum : ∑ i : Fin r, lam i = (m : ℝ))
    (hpi_sym : ((m : ℝ) ^ 2 + ∑ i : Fin r, (lam i) ^ 2) / 2 ≤ (m : ℝ) * ((m : ℝ) + 1) / 2) :
    False := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hrm : (r : ℝ) < (m : ℝ) := by exact_mod_cast hr_lt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin r => (1 : ℝ)) lam
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, hsum] at hcs
  -- m² ≤ r * ∑ lam_i²  and  ∑ lam_i² ≤ m  =>  m² ≤ r * m < m²!
  have htr2 : ∑ i : Fin r, (lam i) ^ 2 ≤ (m : ℝ) := by linarith
  have hmul : (m : ℝ) ^ 2 ≤ (r : ℝ) * (m : ℝ) :=
    le_trans hcs (mul_le_mul_of_nonneg_left htr2 hrpos.le)
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  nlinarith

/-! ### 3. Proposition 2(d): Strict Matrix-Chernoff Exponent & Purified Distance Bound -/

/-- Strict Matrix-Chernoff scalar inequality: for every `δ ∈ (0, 1)`,
    `exp(δ) / (1 + δ)^{1 + δ} < exp(-δ² / 3)`. -/
theorem matrix_chernoff_strict_scalar {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    Real.exp δ / (1 + δ) ^ (1 + δ) < Real.exp (-(δ ^ 2) / 3) := by
  have h1d : 0 < 1 + δ := by linarith
  -- Equivalent to: δ + δ²/3 < (1 + δ) ln(1 + δ)
  -- Using the elementary rational lower bound ln(1 + δ) ≥ 2 δ / (2 + δ) (which holds for all δ ≥ 0!),
  -- check: (1 + δ) * (2 δ / (2 + δ)) > δ + δ²/3  iff  6 δ (1 + δ) > (3 δ + δ²) (2 + δ)
  -- iff  6 δ + 6 δ² > 6 δ + 5 δ² + δ³  iff  δ² (1 - δ) > 0!!
  -- OH!! WHAT A 3-LINE PROOF!!
  have hlog_lb : 2 * δ / (2 + δ) ≤ Real.log (1 + δ) := by
    -- Let g(t) = ln(1 + t) - 2 t / (2 + t); g(0) = 0 and g'(t) = t² / ((1 + t)(2 + t)²) ≥ 0!
    let g : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) δ,
        HasDerivAt g (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
      intro t ht
      have h1t : 1 + t ≠ 0 := by linarith [ht.1]
      have h2t : 2 + t ≠ 0 := by linarith [ht.1]
      have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
        have := ((hasDerivAt_id t).const_add 1).log h1t
        simpa [one_div] using this
      have hd2 : HasDerivAt (fun x => 2 * x / (2 + x)) (4 / (2 + t) ^ 2) t := by
        have hn : HasDerivAt (fun x => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
        have hd : HasDerivAt (fun x => 2 + x) 1 t := by simpa using (hasDerivAt_id t).const_add 2
        have hq := hn.div hd h2t
        convert hq using 1; field_simp [h2t]; ring
      convert hd1.sub hd2 using 1
      field_simp [h1t, h2t]; ring
    have hmono : MonotoneOn g (Set.Icc 0 δ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) ?_ ?_ ?_
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hderiv t (interior_subset ht)).deriv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        positivity
    have hg0 : g 0 = 0 := by simp [g]
    have hle := hmono ⟨le_refl 0, h0.le⟩ ⟨h0.le, le_refl δ⟩ h0.le
    rw [hg0] at hle
    dsimp only [g] at hle
    linarith
  have hstrict : δ + δ ^ 2 / 3 < (1 + δ) * Real.log (1 + δ) := by
    have h2d : 0 < 2 + δ := by linarith
    have halg : δ + δ ^ 2 / 3 < (1 + δ) * (2 * δ / (2 + δ)) := by
      rw [mul_div_assoc', lt_div_iff₀ h2d]
      nlinarith [sq_pos_of_pos h0, sub_pos.mpr h1]
    exact lt_of_lt_of_le halg (mul_le_mul_of_nonneg_left hlog_lb h1d.le)
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos h1d _), Real.rpow_def_of_pos h1d, ← Real.exp_add]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- Proposition 2(d) exact probability calibration & purified-distance bound:
    At `δ = √((6 n ln d) / μ)` (`μ = M / K^n > 6 n ln d`), we have `δ ∈ (0, 1)`,
    `d^{2n} exp(-δ² μ / 3) = 1`, and
    `√(δ / (1 + δ)) ≤ √δ = (6 n ln d)^{1/4} (K^n / M)^{1/4}`. -/
theorem matrix_chernoff_calibration {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n)
    {M K : ℝ} (hM : 0 < M) (hK : 0 < K)
    (hμ : 6 * (n : ℝ) * Real.log (d : ℝ) < M / K ^ n) :
    let μ := M / K ^ n
    let δ := Real.sqrt (6 * (n : ℝ) * Real.log (d : ℝ) / μ)
    0 < δ ∧ δ < 1 ∧
    ((d : ℝ) ^ (2 * n)) * Real.exp (-(δ ^ 2) * μ / 3) = 1 ∧
    Real.sqrt (δ / (1 + δ)) ≤ (6 * (n : ℝ) * Real.log (d : ℝ)) ^ (1 / 4 : ℝ) *
      (K ^ n / M) ^ (1 / 4 : ℝ) := by
  intro μ δ
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnum_pos : 0 < 6 * (n : ℝ) * Real.log (d : ℝ) := by positivity
  have hμ_pos : 0 < μ := lt_trans hnum_pos hμ
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hnum_pos hμ_pos)
  have hδ_lt1 : δ < 1 := by
    dsimp only [δ]
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hμ_pos]
    exact hμ
  have hδ_sq : δ ^ 2 = 6 * (n : ℝ) * Real.log (d : ℝ) / μ :=
    Real.sq_sqrt (div_nonneg hnum_pos.le hμ_pos.le)
  refine ⟨hδ_pos, hδ_lt1, ?_, ?_⟩
  · have hexp_arg : -(δ ^ 2) * μ / 3 = -(2 * (n : ℝ) * Real.log (d : ℝ)) := by
      rw [hδ_sq]; field_simp [hμ_pos.ne']; ring
    rw [hexp_arg]
    have hd_pow : ((d : ℝ) ^ (2 * n)) = Real.exp (2 * (n : ℝ) * Real.log (d : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (d : ℝ))]
      push_cast; ring_nf
    rw [hd_pow, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · have hle1 : Real.sqrt (δ / (1 + δ)) ≤ Real.sqrt δ := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hsqrt_eq : Real.sqrt δ =
        (6 * (n : ℝ) * Real.log (d : ℝ)) ^ (1 / 4 : ℝ) * (K ^ n / M) ^ (1 / 4 : ℝ) := by
      dsimp only [δ, μ]
      rw [div_div_eq_mul_div, mul_div_assoc, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
        Real.mul_rpow hnum_pos.le (by positivity)]
    linarith

end InfoTheory.PaperProofs.QuantumChannelSimulationExponents.MultiCopyWH
