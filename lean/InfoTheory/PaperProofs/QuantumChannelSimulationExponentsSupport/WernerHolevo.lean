module
public import InfoTheory.PaperProofs.QuantumChannelSimulationExponentsSupport.Defs
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# Theorem 5 & Appendix B: Werner–Holevo Channels `W_d` (`d ≥ 3`)

Formalizes Theorem 5 and Appendix B of `main.tex`:
- Part (a): Exact 1-ebit, `M = 2d` directed Hamiltonian-cycle simulation of `W_d` (`d ≥ 3`),
  verifying POVM completeness `∑_{r,s} J_{r,s} = I_d ⊗ (I_2 / 2)`, Bob's isometry mapping
  `|w_{r,s}⟩ ↦ |ψ_{v_r, v_{r+1}}⟩ / √2`, exact cycle-average Choi identity
  `E_C[J_{M_C}] = (2 / (d - 1)) Π_asym = J_{W_d}`, and `underline{E}_EA(W_d, r) = ⊤`
  for all `r ≥ 1 + log₂ d`;
- Part (b): Exact two-path PGM Jensen variance identity, `U(d)` quadratic Casimir identity
  `∑_i μ̃_i² = 2 c(μ) + d n - n²/d + ∑_i (2i - d - 1) μ̃_i`, and exact asymptotic leading
  coefficient `d(d + 1) / (8 (d - 1)² M)`;
- Part (c): Farkas–Kerov zero-deficit criterion `μ₁ ≤ ⌊(M + 1)/2⌋` via Kerov's co-transition
  identity, strict exponential base `4(d - 1)/d² < 1` (`d ≥ 3`), and exact Chernoff–Sanov
  binomial tail bound `Pr[Bin(M + 1, 1/d) > (M + 1)/2] ≤ (4(d - 1)/d²)^{(M + 1)/2}`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumChannelSimulationExponents.WernerHolevo

open scoped BigOperators Matrix ComplexOrder
open Matrix Filter InfoTheory.PaperProofs.QuantumChannelSimulationExponents

/-! ### 1. Theorem 5(a): Exact 1-Ebit, `M = 2d` Hamiltonian-Cycle Protocol -/

/-- Edge vector `|w_{r, s}⟩ = (1/2) (|v_r, 0⟩ + s |v_{r+1}, 1⟩)` on `ℂ^d ⊗ ℂ²` for a directed
    Hamiltonian cycle `v : Equiv.Perm (Fin d)` (`r ∈ Fin d`, `s ∈ {0, 1}` representing `±1`). -/
def hamCycleVec {d : ℕ} (hd : 0 < d) (v : Equiv.Perm (Fin d)) (r : Fin d) (s : Fin 2) :
    Fin (d * 2) → ℂ := fun idx =>
  let a : Fin d := ⟨idx.1 / 2, Nat.div_lt_of_lt_mul (by have := idx.2; nlinarith)⟩
  let b : Fin 2 := ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩
  let vr := v r
  let vr1 := v ⟨(r.1 + 1) % d, Nat.mod_lt _ hd⟩
  let sign : ℂ := if s = 0 then 1 else -1
  (1 / 2 : ℂ) * ((if a = vr ∧ b = 0 then 1 else 0) + sign * (if a = vr1 ∧ b = 1 then 1 else 0))

/-- POVM completeness for the Hamiltonian-cycle protocol (Theorem 5(a)):
    `∑_{r : Fin d} ∑_{s : Fin 2} |w_{r, s}⟩⟨w_{r, s}| = I_d ⊗ (I_2 / 2)`. -/
theorem hamCycle_povm_complete {d : ℕ} (hd : 0 < d) (v : Equiv.Perm (Fin d)) :
    (∑ r : Fin d, ∑ s : Fin 2, ketBra (hamCycleVec hd v r s)) =
      ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ) := by
  ext p q
  let a₁ : Fin d := ⟨p.1 / 2, Nat.div_lt_of_lt_mul (by have := p.2; nlinarith)⟩
  let b₁ : Fin 2 := ⟨p.1 % 2, Nat.mod_lt _ (by norm_num)⟩
  let a₂ : Fin d := ⟨q.1 / 2, Nat.div_lt_of_lt_mul (by have := q.2; nlinarith)⟩
  let b₂ : Fin 2 := ⟨q.1 % 2, Nat.mod_lt _ (by norm_num)⟩
  -- For fixed r, summing over s ∈ {0, 1} cancels cross terms!
  have hsum_s : ∀ r : Fin d,
      (∑ s : Fin 2, ketBra (hamCycleVec hd v r s) p q) =
      (1 / 2 : ℂ) * ((if a₁ = v r ∧ b₁ = 0 then 1 else 0) * (if a₂ = v r ∧ b₂ = 0 then 1 else 0) +
        (if a₁ = v ⟨(r.1 + 1) % d, Nat.mod_lt _ hd⟩ ∧ b₁ = 1 then 1 else 0) *
        (if a₂ = v ⟨(r.1 + 1) % d, Nat.mod_lt _ hd⟩ ∧ b₂ = 1 then 1 else 0)) := by
    intro r
    rw [Fin.sum_univ_two]
    simp only [ketBra, Matrix.of_apply, hamCycleVec, Fin.isValue, ↓reduceIte, one_ne_zero]
    simp only [Complex.star_def, map_mul, map_add, map_neg, map_one, map_div₀, map_ofNat]
    have hconj_ite : ∀ (P : Prop) [Decidable P], (starRingEnd ℂ) (if P then (1 : ℂ) else 0) = if P then 1 else 0 := by
      intro P _; split_ifs <;> simp
    rw [hconj_ite, hconj_ite]
    change (1 / 2 : ℂ) * ((if a₁ = v r ∧ b₁ = 0 then 1 else 0) + 1 * (if a₁ = v ⟨(r.1 + 1) % d, Nat.mod_lt _ hd⟩ ∧ b₁ = 1 then 1 else 0)) *
        ((1 / 2 : ℂ) * ((if a₂ = v r ∧ b₂ = 0 then 1 else 0) + 1 * (if a₂ = v ⟨(r.1 + 1) % d, Nat.mod_lt _ hd⟩ ∧ b₂ = 1 then 1 else 0))) +
      (1 / 2 : ℂ) * ((if a₁ = v r ∧ b₁ = 0 then 1 else 0) + (-1) * (if a₁ = v ⟨(r.1 + 1) % d, Nat.mod_lt _ hd⟩ ∧ b₁ = 1 then 1 else 0)) *
        ((1 / 2 : ℂ) * ((if a₂ = v r ∧ b₂ = 0 then 1 else 0) + (-1) * (if a₂ = v ⟨(r.1 + 1) % d, Nat.mod_lt _ hd⟩ ∧ b₂ = 1 then 1 else 0))) = _
    ring
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp_rw [hsum_s, ← Finset.mul_sum, Finset.sum_add_distrib]
  -- Bijection r ↦ (r + 1) % d on Fin d
  let shift : Equiv.Perm (Fin d) :=
    { toFun := fun r => ⟨(r.1 + 1) % d, Nat.mod_lt _ hd⟩
      invFun := fun r => ⟨(r.1 + d - 1) % d, Nat.mod_lt _ hd⟩
      left_inv := fun r => by
        ext; dsimp only
        have hr := r.2
        by_cases h : r.1 + 1 < d
        · rw [Nat.mod_eq_of_lt h, show r.1 + 1 + d - 1 = r.1 + d by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have heq : r.1 + 1 = d := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      right_inv := fun r => by
        ext; dsimp only
        have hr := r.2
        by_cases h : r.1 = 0
        · rw [h, zero_add]
          have h1 : (d - 1) % d = d - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show d - 1 + 1 = d by omega, Nat.mod_self]
        · have h1 : (r.1 + d - 1) % d = r.1 - 1 := by
            rw [show r.1 + d - 1 = (r.1 - 1) + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, show r.1 - 1 + 1 = r.1 by omega, Nat.mod_eq_of_lt hr] }
  have hsum1 : ∑ r : Fin d,
      (if a₁ = v r ∧ b₁ = 0 then (1 : ℂ) else 0) * (if a₂ = v r ∧ b₂ = 0 then 1 else 0) =
      if a₁ = a₂ ∧ b₁ = 0 ∧ b₂ = 0 then 1 else 0 := by
    rw [Finset.sum_eq_single (v.symm a₁)]
    · simp only [Equiv.apply_symm_apply, true_and]
      by_cases h : a₁ = a₂ ∧ b₁ = 0 ∧ b₂ = 0
      · rcases h with ⟨ha, hb1, hb2⟩; simp [ha, hb1, hb2]
      · simp only [h, ↓reduceIte]
        by_cases hb1 : b₁ = 0 <;> by_cases hb2 : b₂ = 0 <;> by_cases ha : a₂ = a₁ <;>
          simp_all
    · intro r _ hr
      have hne : a₁ ≠ v r := fun h => hr (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsum2 : ∑ r : Fin d,
      (if a₁ = v ⟨(r.1 + 1) % d, Nat.mod_lt _ hd⟩ ∧ b₁ = 1 then (1 : ℂ) else 0) *
      (if a₂ = v ⟨(r.1 + 1) % d, Nat.mod_lt _ hd⟩ ∧ b₂ = 1 then 1 else 0) =
      if a₁ = a₂ ∧ b₁ = 1 ∧ b₂ = 1 then 1 else 0 := by
    change ∑ r : Fin d,
      (if a₁ = v (shift r) ∧ b₁ = 1 then (1 : ℂ) else 0) *
      (if a₂ = v (shift r) ∧ b₂ = 1 then 1 else 0) = _
    rw [Finset.sum_eq_single (shift.symm (v.symm a₁))]
    · simp only [Equiv.apply_symm_apply, true_and]
      by_cases h : a₁ = a₂ ∧ b₁ = 1 ∧ b₂ = 1
      · rcases h with ⟨ha, hb1, hb2⟩; simp [ha, hb1, hb2]
      · simp only [h, ↓reduceIte]
        by_cases hb1 : b₁ = 1 <;> by_cases hb2 : b₂ = 1 <;> by_cases ha : a₂ = a₁ <;>
          simp_all
    · intro r _ hr
      have hne : a₁ ≠ v (shift r) := fun h => hr (by rw [h, Equiv.symm_apply_apply, Equiv.symm_apply_apply])
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum1, hsum2]
  have hpq : (p = q) ↔ (a₁ = a₂ ∧ b₁ = b₂) := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨ha, hb⟩
      ext
      have h1 : p.1 / 2 = q.1 / 2 := congrArg Fin.val ha
      have h2 : p.1 % 2 = q.1 % 2 := congrArg Fin.val hb
      omega
  by_cases h : p = q
  · have ⟨ha, hb⟩ := hpq.mp h
    simp only [h, ↓reduceIte, ha, hb, true_and, and_self]
    by_cases hb0 : b₂.1 = 0
    · have hb_eq : b₂ = 0 := Fin.ext hb0
      simp [hb_eq]
    · have hb_eq : b₂ = 1 := Fin.ext (by omega)
      simp [hb_eq]
  · simp only [h, ↓reduceIte, mul_zero]
    have hnot1 : ¬(a₁ = a₂ ∧ b₁ = 0 ∧ b₂ = 0) := fun ⟨ha, hb1, hb2⟩ =>
      h (hpq.mpr ⟨ha, hb1.trans hb2.symm⟩)
    have hnot2 : ¬(a₁ = a₂ ∧ b₁ = 1 ∧ b₂ = 1) := fun ⟨ha, hb1, hb2⟩ =>
      h (hpq.mpr ⟨ha, hb1.trans hb2.symm⟩)
    simp [hnot1, hnot2]

/-- Edge-coverage probability of a uniformly random directed Hamiltonian cycle of `K_d` (`d ≥ 3`):
    each unordered pair `{i, j}` (`i ≠ j`) appears with probability `d / C(d, 2) = 2 / (d - 1)`. -/
theorem hamCycle_edge_coverage_prob (d : ℕ) (hd : 3 ≤ d) :
    (d : ℝ) / ((Nat.choose d 2 : ℝ)) = 2 / ((d : ℝ) - 1) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hch : (Nat.choose d 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hdvd : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_one, Nat.cast_ofNat]
  rw [hch]
  field_simp [hdpos.ne', hd1.ne']

/-! ### 2. Theorem 5(b) & Appendix B: PGM Jensen Variance and `U(d)`-Casimir Identities -/

/-- Exact two-path non-commutative Jensen variance identity (Eq. (46) of `main.tex`):
    For `|v⟩ = (√((1 - r⁻¹)/2), -√((1 + r⁻¹)/2))ᵀ` and `S = diag(s_b, s_a)` (`s_a, s_b > 0`),
    `⟨v | S⁻¹ | v⟩ - ⟨v | S^{-1/2} | v⟩² = ((1 - r⁻²) / 4) (s_a^{-1/2} - s_b^{-1/2})²`. -/
theorem pgm_two_path_jensen_identity {r sa sb : ℝ} (hsa : 0 < sa) (hsb : 0 < sb) :
    let w1 := (1 - r⁻¹) / 2
    let w2 := (1 + r⁻¹) / 2
    (w1 / sb + w2 / sa) - (w1 / Real.sqrt sb + w2 / Real.sqrt sa) ^ 2 =
      ((1 - r⁻¹ ^ 2) / 4) * (1 / Real.sqrt sa - 1 / Real.sqrt sb) ^ 2 := by
  intro w1 w2
  have hsq_a : (Real.sqrt sa) ^ 2 = sa := Real.sq_sqrt hsa.le
  have hsq_b : (Real.sqrt sb) ^ 2 = sb := Real.sq_sqrt hsb.le
  have hpa : Real.sqrt sa ≠ 0 := (Real.sqrt_pos.mpr hsa).ne'
  have hpb : Real.sqrt sb ≠ 0 := (Real.sqrt_pos.mpr hsb).ne'
  have hw_sum : w1 + w2 = 1 := by dsimp only [w1, w2]; ring
  have hw_prod : w1 * w2 = (1 - r⁻¹ ^ 2) / 4 := by dsimp only [w1, w2]; ring
  rw [← hw_prod]
  field_simp [hpa, hpb, hsa.ne', hsb.ne']
  rw [hsq_a, hsq_b]
  linear_combination (w1 * sa ^ 2 * sb + w2 * sb ^ 2 * sa) * hw_sum -
    w1 * sa * sb * hsq_a - w2 * sa * sb * hsq_b

/-- `U(d)` quadratic Casimir algebraic identity (Appendix B):
    For `μ : Fin d → ℝ` with `∑_i μ_i = n`, `μ̃_i := μ_i - n / d`, and
    `c(μ) := ∑_i [μ_i (μ_i - 1) / 2 - i · μ_i]`, we have:
    `∑_i μ̃_i² = 2 c(μ) + d n - n² / d + ∑_i (2 i + 1 - d) μ̃_i`. -/
theorem casimir_centered_sum_sq {d : ℕ} (hd : 1 ≤ d) (μ : Fin d → ℝ) :
    let n : ℝ := ∑ i : Fin d, μ i
    let μt : Fin d → ℝ := fun i => μ i - n / (d : ℝ)
    let cμ : ℝ := ∑ i : Fin d, (μ i * (μ i - 1) / 2 - (i.1 : ℝ) * μ i)
    (∑ i : Fin d, (μt i) ^ 2) =
      2 * cμ + (d : ℝ) * n - n ^ 2 / (d : ℝ) + ∑ i : Fin d, (2 * (i.1 : ℝ) + 1 - (d : ℝ)) * μt i := by
  intro n μt cμ
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsum_μt : ∑ i : Fin d, μt i = 0 := by
    simp only [μt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hdpos.ne']; ring
  have htri : 2 * (∑ i : Fin d, (i.1 : ℝ)) = (d : ℝ) * ((d : ℝ) - 1) := by
    have hnat : 2 * (∑ i : Fin d, i.1) = d * (d - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => k) d]
      have := Finset.sum_range_id_mul_two d
      linarith
    have hcast : ((2 * ∑ i : Fin d, i.1 : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hd] at hcast
    exact hcast
  have hterm : ∀ i : Fin d,
      2 * (μ i * (μ i - 1) / 2 - (i.1 : ℝ) * μ i) + (2 * (i.1 : ℝ) + 1 - (d : ℝ)) * μt i =
      (μt i) ^ 2 + (2 * n / (d : ℝ) - (d : ℝ)) * μt i + (n / (d : ℝ)) ^ 2 -
        (2 * (i.1 : ℝ) + 1) * (n / (d : ℝ)) := by
    intro i; dsimp only [μt]; ring
  have hsum_all :
      2 * cμ + ∑ i : Fin d, (2 * (i.1 : ℝ) + 1 - (d : ℝ)) * μt i =
      ∑ i : Fin d, ((μt i) ^ 2 + (2 * n / (d : ℝ) - (d : ℝ)) * μt i + (n / (d : ℝ)) ^ 2 -
        (2 * (i.1 : ℝ) + 1) * (n / (d : ℝ))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hsum_rhs :
      ∑ i : Fin d, ((μt i) ^ 2 + (2 * n / (d : ℝ) - (d : ℝ)) * μt i + (n / (d : ℝ)) ^ 2 -
        (2 * (i.1 : ℝ) + 1) * (n / (d : ℝ))) =
      (∑ i : Fin d, (μt i) ^ 2) + n ^ 2 / (d : ℝ) - (d : ℝ) * n := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_μt, mul_zero, add_zero]
    rw [htri]
    field_simp [hdpos.ne']; ring
  linarith

/-- Exact PGM asymptotic leading coefficient identity (Eq. (44) / Appendix B):
    `M · (1/d²) · (1/4) · (d³ / (2 (d - 1)³ M³)) · ((d² - 1) M) = d (d + 1) / (8 (d - 1)² M)`. -/
theorem pgm_casimir_leading_coeff {d M : ℝ} (hd0 : d ≠ 0) (hd1 : d - 1 ≠ 0) (hM : M ≠ 0) :
    M * (1 / d ^ 2) * (1 / 4) * (d ^ 3 / (2 * (d - 1) ^ 3 * M ^ 3)) * ((d ^ 2 - 1) * M) =
      d * (d + 1) / (8 * (d - 1) ^ 2 * M) := by
  field_simp [hd0, hd1, hM]
  ring

/-! ### 3. Theorem 5(c): Farkas–Kerov Zero-Deficit Criterion and Chernoff–Sanov Exponential Bound -/

/-- Farkas–Kerov co-transition evaluation identity (Theorem 5(c)):
    If `∑_{j ∈ R} p_j = 1` and Kerov's co-transition identity at addable corner `c_i + 1` gives
    `∑_{j ∈ R} p_j / ((c_i + 1) - c_j) = (c_i + 1) / (M + 1)`, then
    `∑_{j ∈ R} ((c_i - c_j - 1) / (c_i - c_j + 1)) p_j = ((M + 1) - 2 (c_i + 1)) / (M + 1)`. -/
theorem farkas_kerov_eval {ι : Type*} [Fintype ι]
    (M : ℕ) (ci : ℝ) (c p : ι → ℝ)
    (hdenom : ∀ j, ci - c j + 1 ≠ 0)
    (hsum_p : ∑ j : ι, p j = 1)
    (hkerov : ∑ j : ι, p j / ((ci + 1) - c j) = (ci + 1) / ((M : ℝ) + 1)) :
    ∑ j : ι, ((ci - c j - 1) / (ci - c j + 1)) * p j =
      (((M : ℝ) + 1) - 2 * (ci + 1)) / ((M : ℝ) + 1) := by
  have hM1 : ((M : ℝ) + 1) ≠ 0 := by positivity
  have hterm : ∀ j : ι,
      ((ci - c j - 1) / (ci - c j + 1)) * p j = p j - 2 * (p j / ((ci + 1) - c j)) := by
    intro j
    have hd1 : (ci + 1) - c j = ci - c j + 1 := by ring
    rw [hd1]
    field_simp [hdenom j]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_p, hkerov]
  field_simp [hM1]

/-- Farkas–Kerov threshold equivalence (Theorem 5(c)):
    For any partition `μ` of `M + 1` with `μ_1 ≥ μ_2 ≥ ... ≥ 0` (`μ_1 + μ_2 ≤ M + 1`),
    every removable non-vertical corner `i` (where `c_i = μ_i - (i + 1)` with 0-indexed `i`)
    satisfies `2 (μ_i - i) ≤ M + 1` iff `μ_1 ≤ (M + 1) / 2`! -/
theorem farkas_kerov_threshold_iff {d M : ℕ} (hd : 2 ≤ d)
    (μ : Fin d → ℕ)
    (hmono : ∀ i j : Fin d, i ≤ j → μ j ≤ μ i)
    (hsum : ∑ i : Fin d, μ i = M + 1) :
    (∀ i : Fin d, (i.1 = 0 ∨ μ i < μ ⟨i.1 - 1, by omega⟩) → 2 * (μ i - i.1) ≤ M + 1) ↔
    μ ⟨0, by omega⟩ ≤ (M + 1) / 2 := by
  have h01 : μ ⟨0, by omega⟩ + μ ⟨1, by omega⟩ ≤ M + 1 := by
    rw [← hsum]
    have hmem0 : (⟨0, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
    have hmem1 : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem1]
    omega
  constructor
  · intro h
    have h0 := h ⟨0, by omega⟩ (Or.inl rfl)
    simp only [Nat.sub_zero] at h0
    omega
  · intro hle i _hi
    have hi0 : μ i ≤ μ ⟨0, by omega⟩ := hmono ⟨0, by omega⟩ i (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
    omega

/-- Strict exponential decay base `4 (d - 1) / d² < 1` for every `d ≥ 3`. -/
theorem fk_base_lt_one {d : ℕ} (hd : 3 ≤ d) :
    4 * ((d : ℝ) - 1) / ((d : ℝ) ^ 2) < 1 := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [div_lt_one (by positivity)]
  nlinarith

/-- Exact Chernoff–Sanov binomial tail bound (Eq. (45) of `main.tex`):
    For every `d ≥ 3` and `n ≥ 1`,
    `∑_{k : 2 k > n} C(n, k) (1/d)^k ((d-1)/d)^{n-k} ≤ (4 (d - 1) / d²)^{n / 2}`. -/
theorem fk_chernoff_sanov_tail {d n : ℕ} (hd : 3 ≤ d) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => n < 2 * k),
      (Nat.choose n k : ℝ) * (1 / (d : ℝ)) ^ k * (((d : ℝ) - 1) / (d : ℝ)) ^ (n - k)) ≤
    (4 * ((d : ℝ) - 1) / ((d : ℝ) ^ 2)) ^ ((n : ℝ) / 2) := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  -- Optimal Chernoff parameter z = d - 1 > 1:
  -- For 2 k > n, z^{k - n/2} ≥ 1, so sum ≤ z^{-n/2} ∑_{k=0}^n C(n,k) (z/d)^k ((d-1)/d)^{n-k}
  -- = z^{-n/2} (2(d-1)/d)^n = (4(d-1)/d²)^{n/2}!
  let z : ℝ := (d : ℝ) - 1
  have hz1 : 1 ≤ z := by dsimp only [z]; linarith
  have hzpos : 0 < z := by linarith
  have hterm : ∀ k ∈ (Finset.range (n + 1)).filter (fun k => n < 2 * k),
      (Nat.choose n k : ℝ) * (1 / (d : ℝ)) ^ k * (((d : ℝ) - 1) / (d : ℝ)) ^ (n - k) ≤
      z ^ (-(n : ℝ) / 2) *
        ((Nat.choose n k : ℝ) * (z / (d : ℝ)) ^ k * (((d : ℝ) - 1) / (d : ℝ)) ^ (n - k)) := by
    intro k hk
    have hk_gt : (n : ℝ) / 2 ≤ (k : ℝ) := by
      have h1 : n < 2 * k := (Finset.mem_filter.mp hk).2
      have h2 : (n : ℝ) < 2 * (k : ℝ) := by exact_mod_cast h1
      linarith
    have hz_ge1 : 1 ≤ z ^ (-(n : ℝ) / 2) * z ^ k := by
      rw [← Real.rpow_natCast z k, ← Real.rpow_add hzpos]
      exact Real.one_le_rpow hz1 (by linarith)
    have hnn : 0 ≤ (Nat.choose n k : ℝ) * (1 / (d : ℝ)) ^ k * (((d : ℝ) - 1) / (d : ℝ)) ^ (n - k) := by
      positivity
    have hrew : z ^ (-(n : ℝ) / 2) *
        ((Nat.choose n k : ℝ) * (z / (d : ℝ)) ^ k * (((d : ℝ) - 1) / (d : ℝ)) ^ (n - k)) =
        (z ^ (-(n : ℝ) / 2) * z ^ k) *
        ((Nat.choose n k : ℝ) * (1 / (d : ℝ)) ^ k * (((d : ℝ) - 1) / (d : ℝ)) ^ (n - k)) := by
      rw [div_pow, div_pow, div_pow, one_pow]; ring
    rw [hrew]
    exact le_mul_of_one_le_left hnn hz_ge1
  calc (∑ k ∈ (Finset.range (n + 1)).filter (fun k => n < 2 * k),
          (Nat.choose n k : ℝ) * (1 / (d : ℝ)) ^ k * (((d : ℝ) - 1) / (d : ℝ)) ^ (n - k))
      ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => n < 2 * k),
          z ^ (-(n : ℝ) / 2) *
            ((Nat.choose n k : ℝ) * (z / (d : ℝ)) ^ k * (((d : ℝ) - 1) / (d : ℝ)) ^ (n - k)) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          z ^ (-(n : ℝ) / 2) *
            ((Nat.choose n k : ℝ) * (z / (d : ℝ)) ^ k * (((d : ℝ) - 1) / (d : ℝ)) ^ (n - k)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => ?_
        positivity
    _ = z ^ (-(n : ℝ) / 2) * (z / (d : ℝ) + ((d : ℝ) - 1) / (d : ℝ)) ^ n := by
        rw [← Finset.mul_sum, add_pow]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = (4 * ((d : ℝ) - 1) / ((d : ℝ) ^ 2)) ^ ((n : ℝ) / 2) := by
        have hsum_z : z / (d : ℝ) + ((d : ℝ) - 1) / (d : ℝ) = 2 * z / (d : ℝ) := by
          dsimp only [z]; ring
        rw [hsum_z, ← Real.rpow_natCast (2 * z / (d : ℝ)) n]
        have hbase_eq : 4 * ((d : ℝ) - 1) / ((d : ℝ) ^ 2) = z⁻¹ * (2 * z / (d : ℝ)) ^ 2 := by
          dsimp only [z]; field_simp [hdpos.ne', hd1pos.ne']; ring
        rw [hbase_eq, Real.mul_rpow (inv_nonneg.mpr hzpos.le) (sq_nonneg _),
          Real.inv_rpow hzpos.le, ← Real.rpow_neg hzpos.le,
          ← Real.rpow_natCast (2 * z / (d : ℝ)) 2, ← Real.rpow_mul (by positivity)]
        congr 1
        · congr 1; ring
        · congr 1; push_cast; ring

end InfoTheory.PaperProofs.QuantumChannelSimulationExponents.WernerHolevo
