import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.IndefiniteRemainder
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.OddCycleSlack

/-!
# Lemma 2(b) and Theorem 1(a) Asymmetric: Asymmetric Odd-Cycle Products `C_{m_1} ⊠ C_{n_1}`

Formalizes:
- `lemma_slack_asym` (Lemma 2(b)): Hamming-distance Lovász slack and halved clique defect
  for asymmetric odd-cycle products `C_{m_1} ⊠ C_{n_1}` (`5 ≤ m_1 < n_1` odd).
- `theorem_odd_cycles_a_asym` (Theorem 1(a), asymmetric case):
  Alternation criterion along the shorter odd cycle `C_{m_1}`.
-/

open scoped BigOperators Matrix ComplexOrder Classical

namespace InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles

open InfoTheory

/-- 2D DFT Gram bound for `C_{m_1} ⊠ C_{n_1}` (`m_1, n_1 ≥ 5` odd). -/
lemma oddCycleAsym_gram_bound {m₁ n₁ d : ℕ} [NeZero m₁] [NeZero n₁]
    (hm₁_odd : Odd m₁) (hm₁5 : 5 ≤ m₁) (hn₁_odd : Odd n₁) (hn₁5 : 5 ≤ n₁)
    (W : ZMod m₁ × ZMod n₁ → Matrix (Fin d) (Fin d) ℂ)
    (H : Matrix (Fin d) (Fin d) ℂ) (M : ℝ)
    (hW_herm : ∀ x, (W x).IsHermitian)
    (hH_herm : H.IsHermitian)
    (hH2 : (H * H).trace.re = 1)
    (hsum_W : ∑ x : ZMod m₁ × ZMod n₁, W x = (M : ℂ) • H) :
    let h₁ := oddCycleH m₁
    let h₂ := oddCycleH n₁
    let t₁ := oddCycleTheta m₁
    let t₂ := oddCycleTheta n₁
    let F1 : ZMod m₁ → ZMod m₁ → ℝ := fun a b =>
      if a = b then 1 else if (cycleGraph m₁).Adj a b then h₁ else 0
    let F2 : ZMod n₁ → ZMod n₁ → ℝ := fun a b =>
      if a = b then 1 else if (cycleGraph n₁).Adj a b then h₂ else 0
    M ^ 2 / (t₁ * t₂) ≤
      ∑ x : ZMod m₁ × ZMod n₁, ∑ y : ZMod m₁ × ZMod n₁,
        (F1 x.1 y.1 * F2 x.2 y.2) * (W x * W y).trace.re := by
  haveI : NeZero m₁ := ⟨by omega⟩
  haveI : NeZero n₁ := ⟨by omega⟩
  have hm₁3 : 3 ≤ m₁ := by omega
  have hn₁3 : 3 ≤ n₁ := by omega
  have hm₁_pos : (0 : ℝ) < m₁ := Nat.cast_pos.mpr (by omega)
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (by omega)
  have ht₁_pos : 0 < oddCycleTheta m₁ := oddCycleTheta_pos hm₁3
  have ht₂_pos : 0 < oddCycleTheta n₁ := oddCycleTheta_pos hn₁3
  intro h₁ h₂ t₁ t₂ F1 F2
  -- Reusable 1D weighted character sum
  have h1d : ∀ (N : ℕ) [NeZero N] (_hN3 : 3 ≤ N) (a b : ZMod N),
      ∑ j : Fin N, ((1 + 2 * oddCycleH N * Real.cos (2 * Real.pi * (j.1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (a.val : ℂ) / (N : ℂ)) *
         star (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (b.val : ℂ) / (N : ℂ)))) =
      (N : ℂ) * ((if a = b then (1 : ℝ) else if (cycleGraph N).Adj a b then oddCycleH N else 0 : ℝ) : ℂ) := by
    intro N _ hN3 a b
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hexp_sum : ∀ d : ℤ,
        ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (d : ℂ) / (N : ℂ)) =
          if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
      intro d
      let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ))
      have hterm : ∀ j : Fin N,
          Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (d : ℂ) / (N : ℂ)) = ω ^ j.1 := by
        intro j; simp only [ω, ← Complex.exp_nat_mul]; congr 1; ring
      simp_rw [hterm]
      by_cases hdvd : (N : ℤ) ∣ d
      · simp only [hdvd, ↓reduceIte]; obtain ⟨q, rfl⟩ := hdvd
        have hω1 : ω = 1 := by
          simp only [ω]; rw [Complex.exp_eq_one_iff]; refine ⟨q, ?_⟩
          have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hN_c]
        simp [hω1]
      · simp only [hdvd, ↓reduceIte]
        have hω_ne : ω ≠ 1 := by
          intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨q, hq⟩ := h1
          have hc_eq : (((2 * Real.pi * (d : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I =
              (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            have hlhs : 2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ) =
                (((2 * Real.pi * (d : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
            have hrhs : (q : ℂ) * (2 * Real.pi * Complex.I) =
                (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [← hlhs, ← hrhs]; exact hq
          have h2' : 2 * Real.pi * (d : ℝ) / (N : ℝ) = (q : ℝ) * (2 * Real.pi) :=
            Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hc_eq)
          have h2 : (d : ℝ) / (N : ℝ) = (q : ℝ) := by
            have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
            apply mul_left_cancel₀ hpi
            rw [← mul_div_assoc]; linarith
          have h3 : d = (N : ℤ) * q := by
            exact_mod_cast (by linarith [(div_eq_iff (ne_of_gt hN_pos)).mp h2] : (d : ℝ) = (N : ℝ) * (q : ℝ))
          exact hdvd ⟨q, h3⟩
        have hω_pow : ω ^ N = 1 := by
          simp only [ω, ← Complex.exp_nat_mul]; rw [Complex.exp_eq_one_iff]; refine ⟨d, ?_⟩
          have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hN_c]
        rw [Fin.sum_univ_eq_sum_range (fun j => ω ^ j), geom_sum_eq hω_ne N, hω_pow, sub_self, zero_div]
    have hterm : ∀ j : Fin N,
        ((1 + 2 * oddCycleH N * Real.cos (2 * Real.pi * (j.1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (a.val : ℂ) / (N : ℂ)) *
           star (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (b.val : ℂ) / (N : ℂ)))) =
        Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) / (N : ℂ)) +
        (oddCycleH N : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) + 1 : ℤ) : ℂ) / (N : ℂ)) +
        (oddCycleH N : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) - 1 : ℤ) : ℂ) / (N : ℂ)) := by
      intro j
      have hconj : star (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (b.val : ℂ) / (N : ℂ))) =
          Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) * (b.val : ℂ) / (N : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1; simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
          map_ofNat]; ring
      rw [hconj, ← Complex.exp_add]
      have hcos_exp : ((2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ)) +
          Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ))) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
        have h1 : ((2 * Real.pi * (j.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I =
            2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ) := by push_cast; ring
        have h2 : -((2 * Real.pi * (j.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I =
            -(2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ)) := by push_cast; ring
        rw [h1, h2]; ring
      have hsplit : ((1 + 2 * oddCycleH N * Real.cos (2 * Real.pi * (j.1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) =
          1 + (oddCycleH N : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ)) +
            Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ)))) := by
        rw [← hcos_exp]; push_cast; ring
      rw [hsplit, add_mul, one_mul, mul_add, add_mul, mul_assoc (oddCycleH N : ℂ), mul_assoc (oddCycleH N : ℂ)]
      rw [← Complex.exp_add, ← Complex.exp_add, ← add_assoc]
      have ha1 : 2 * Real.pi * Complex.I * (j.1 : ℂ) * (a.val : ℂ) / (N : ℂ) +
          -(2 * Real.pi * Complex.I * (j.1 : ℂ) * (b.val : ℂ) / (N : ℂ)) =
          2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) / (N : ℂ) := by
        push_cast; ring
      have ha2 : 2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ) +
          2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) / (N : ℂ) =
          2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) + 1 : ℤ) : ℂ) / (N : ℂ) := by
        push_cast; ring
      have ha3 : -(2 * Real.pi * Complex.I * (j.1 : ℂ) / (N : ℂ)) +
          2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) / (N : ℂ) =
          2 * Real.pi * Complex.I * (j.1 : ℂ) * (((a.val : ℤ) - (b.val : ℤ) - 1 : ℤ) : ℂ) / (N : ℂ) := by
        push_cast; ring
      rw [ha1, ha2, ha3]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hexp_sum]
    have hdvd0 : (N : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ)) ↔ a = b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [sub_eq_zero]
    have hdvd1 : (N : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ) + 1) ↔ b - a = 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]
      constructor <;> intro h0 <;> linear_combination -h0
    have hdvd2 : (N : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ) - 1) ↔ a - b = 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]
      constructor <;> intro h0 <;> linear_combination h0
    by_cases hab : a = b
    · subst hab
      have h1 : ¬ (a - a = 1) := by
        simp only [sub_self]; intro h0
        have hval := congrArg ZMod.val h0
        rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at hval; omega
      simp only [hdvd0, hdvd1, hdvd2, h1, ↓reduceIte, mul_zero, add_zero, Complex.ofReal_one, mul_one]
    · have hnot0 : ¬ ((N : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ))) := mt hdvd0.mp hab
      by_cases hadj : (cycleGraph N).Adj a b
      · rcases hadj.2 with ham | hbm
        · have hnot_bm : ¬ (b - a = 1) := by
            intro hbm
            have h2 : ((2 : ℕ) : ZMod N) = 0 := by push_cast; linear_combination -(ham + hbm)
            have h3 := congrArg ZMod.val h2
            rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h3; omega
          simp only [hnot0, hdvd1, hdvd2, ham, hnot_bm, hab, hadj, ↓reduceIte, zero_add,
            mul_comm]; ring
        · have hnot_am : ¬ (a - b = 1) := by
            intro ham
            have h2 : ((2 : ℕ) : ZMod N) = 0 := by push_cast; linear_combination -(ham + hbm)
            have h3 := congrArg ZMod.val h2
            rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h3; omega
          simp only [hnot0, hdvd1, hdvd2, hbm, hnot_am, hab, hadj, ↓reduceIte, zero_add,
            mul_comm]; ring
      · have hnot_am : ¬ (a - b = 1) := fun h0 => hadj ⟨hab, Or.inl h0⟩
        have hnot_bm : ¬ (b - a = 1) := fun h0 => hadj ⟨hab, Or.inr h0⟩
        simp only [hnot0, hdvd1, hdvd2, hnot_am, hnot_bm, hab, hadj, ↓reduceIte, mul_zero, add_zero,
          Complex.ofReal_zero]
  -- 2D DFT on `Fin m₁ × Fin n₁`
  let ζ : Fin m₁ × Fin n₁ → ZMod m₁ × ZMod n₁ → ℂ := fun ξ x =>
    Complex.exp (2 * Real.pi * Complex.I * (ξ.1.1 : ℂ) * (x.1.val : ℂ) / (m₁ : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * (ξ.2.1 : ℂ) * (x.2.val : ℂ) / (n₁ : ℂ))
  let lam : Fin m₁ × Fin n₁ → ℝ := fun ξ =>
    (1 + 2 * h₁ * Real.cos (2 * Real.pi * (ξ.1.1 : ℝ) / (m₁ : ℝ))) *
    (1 + 2 * h₂ * Real.cos (2 * Real.pi * (ξ.2.1 : ℝ) / (n₁ : ℝ)))
  have hlam_nn : ∀ ξ, 0 ≤ lam ξ := fun ξ =>
    mul_nonneg (oddCycle_fourier_mode_nonneg hm₁_odd hm₁3 ξ.1)
               (oddCycle_fourier_mode_nonneg hn₁_odd hn₁3 ξ.2)
  have h2d : ∀ x y : ZMod m₁ × ZMod n₁,
      ∑ ξ : Fin m₁ × Fin n₁, (lam ξ : ℂ) * (ζ ξ x * star (ζ ξ y)) =
        (((m₁ : ℝ) * (n₁ : ℝ)) * (F1 x.1 y.1 * F2 x.2 y.2) : ℂ) := by
    intro x y
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (j₁ : Fin m₁) (j₂ : Fin n₁),
        (lam (j₁, j₂) : ℂ) * (ζ (j₁, j₂) x * star (ζ (j₁, j₂) y)) =
        (((1 + 2 * h₁ * Real.cos (2 * Real.pi * (j₁.1 : ℝ) / (m₁ : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (j₁.1 : ℂ) * (x.1.val : ℂ) / (m₁ : ℂ)) *
           star (Complex.exp (2 * Real.pi * Complex.I * (j₁.1 : ℂ) * (y.1.val : ℂ) / (m₁ : ℂ))))) *
        (((1 + 2 * h₂ * Real.cos (2 * Real.pi * (j₂.1 : ℝ) / (n₁ : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (j₂.1 : ℂ) * (x.2.val : ℂ) / (n₁ : ℂ)) *
           star (Complex.exp (2 * Real.pi * Complex.I * (j₂.1 : ℂ) * (y.2.val : ℂ) / (n₁ : ℂ))))) := by
      intro j₁ j₂; simp only [lam, ζ, Complex.ofReal_mul, star_mul']; ring
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1d m₁ hm₁3 x.1 y.1, h1d n₁ hn₁3 x.2 y.2]
    simp only [F1, F2, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  let What : Fin m₁ × Fin n₁ → Matrix (Fin d) (Fin d) ℂ :=
    fun ξ => ∑ x : ZMod m₁ × ZMod n₁, ζ ξ x • W x
  have hparseval : ∑ ξ : Fin m₁ × Fin n₁, lam ξ * ((What ξ)ᴴ * What ξ).trace.re =
      ((m₁ : ℝ) * (n₁ : ℝ)) *
        ∑ x : ZMod m₁ × ZMod n₁, ∑ y : ZMod m₁ × ZMod n₁,
          (F1 x.1 y.1 * F2 x.2 y.2) * (W x * W y).trace.re := by
    have hterm : ∀ ξ, ((What ξ)ᴴ * What ξ).trace =
        ∑ x : ZMod m₁ × ZMod n₁, ∑ y : ZMod m₁ × ZMod n₁,
          (ζ ξ y * star (ζ ξ x)) * (W x * W y).trace := by
      intro ξ
      simp only [What, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.trace_sum]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [(hW_herm x).eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul]; ring
    have hsum_c : ∑ ξ : Fin m₁ × Fin n₁, (lam ξ : ℂ) * ((What ξ)ᴴ * What ξ).trace =
        (((m₁ : ℝ) * (n₁ : ℝ) : ℝ) : ℂ) *
          ∑ x : ZMod m₁ × ZMod n₁, ∑ y : ZMod m₁ × ZMod n₁,
            ((F1 x.1 y.1 * F2 x.2 y.2 : ℝ) : ℂ) * (W x * W y).trace := by
      simp_rw [hterm, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      have hfactor : ∑ ξ : Fin m₁ × Fin n₁, (lam ξ : ℂ) * (ζ ξ y * star (ζ ξ x) * (W x * W y).trace) =
          (∑ ξ : Fin m₁ × Fin n₁, (lam ξ : ℂ) * (ζ ξ y * star (ζ ξ x))) * (W x * W y).trace := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ξ _; ring
      rw [hfactor, h2d y x]
      have hF1_symm : F1 y.1 x.1 = F1 x.1 y.1 := by
        simp only [F1]; by_cases h : y.1 = x.1; · simp [h]
        · have h' : x.1 ≠ y.1 := Ne.symm h
          by_cases ha : (cycleGraph m₁).Adj y.1 x.1; · simp [h, h', ha, ha.symm]
          · have ha' : ¬ (cycleGraph m₁).Adj x.1 y.1 := fun h0 => ha h0.symm
            simp [h, h', ha, ha']
      have hF2_symm : F2 y.2 x.2 = F2 x.2 y.2 := by
        simp only [F2]; by_cases h : y.2 = x.2; · simp [h]
        · have h' : x.2 ≠ y.2 := Ne.symm h
          by_cases ha : (cycleGraph n₁).Adj y.2 x.2; · simp [h, h', ha, ha.symm]
          · have ha' : ¬ (cycleGraph n₁).Adj x.2 y.2 := fun h0 => ha h0.symm
            simp [h, h', ha, ha']
      rw [hF1_symm, hF2_symm]; push_cast; ring
    have hre := congrArg Complex.re hsum_c
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    exact hre
  let ξ0 : Fin m₁ × Fin n₁ := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hdrop : lam ξ0 * ((What ξ0)ᴴ * What ξ0).trace.re ≤
      ∑ ξ : Fin m₁ × Fin n₁, lam ξ * ((What ξ)ᴴ * What ξ).trace.re :=
    Finset.single_le_sum (fun ξ _ => mul_nonneg (hlam_nn ξ) (trace_conjTranspose_mul_self_nonneg (What ξ)))
      (Finset.mem_univ ξ0)
  have hlam0 : lam ξ0 = ((m₁ : ℝ) * (n₁ : ℝ)) / (t₁ * t₂) := by
    simp only [lam, ξ0, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
    have h1 := oddCycleTheta_eq_div_h hm₁3
    have h2 := oddCycleTheta_eq_div_h hn₁3
    have h1p : 0 < 1 + 2 * h₁ := by have := oddCycleH_gt_half hm₁3; linarith
    have h2p : 0 < 1 + 2 * h₂ := by have := oddCycleH_gt_half hn₁3; linarith
    change (1 + 2 * oddCycleH m₁) * (1 + 2 * oddCycleH n₁) =
      ((m₁ : ℝ) * (n₁ : ℝ)) / (oddCycleTheta m₁ * oddCycleTheta n₁)
    rw [h1, h2]
    field_simp [ne_of_gt hm₁_pos, ne_of_gt hn₁_pos, ne_of_gt h1p, ne_of_gt h2p]
  have hWhat0 : What ξ0 = (M : ℂ) • H := by
    have hζ0 : ∀ x, ζ ξ0 x = 1 := fun x => by simp [ζ, ξ0]
    simp only [What, hζ0, one_smul]; exact hsum_W
  have htr0 : ((What ξ0)ᴴ * What ξ0).trace.re = M ^ 2 := by
    rw [hWhat0, Matrix.conjTranspose_smul, hH_herm.eq, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hH2, mul_one, sq]
  rw [hparseval, hlam0, htr0] at hdrop
  have hmn_pos : (0 : ℝ) < (m₁ : ℝ) * (n₁ : ℝ) := mul_pos hm₁_pos hn₁_pos
  have hcancel : (m₁ : ℝ) * (n₁ : ℝ) * (M ^ 2 / (t₁ * t₂)) =
      (m₁ : ℝ) * (n₁ : ℝ) / (t₁ * t₂) * M ^ 2 := by ring
  nlinarith [hdrop, hcancel, hmn_pos]

/-- Translation-symmetrized and `Tr(H^2) = 1`-normalized EA code on `C_{m_1} ⊠ C_{n_1}`. -/
structure SymNormalizedAsymCode (m₁ n₁ M d : ℕ) [NeZero m₁] [NeZero n₁] where
  hM : 0 < M
  hd : 0 < d
  S : Fin M → ZMod m₁ × ZMod n₁ → Matrix (Fin d) (Fin d) ℂ
  H : Matrix (Fin d) (Fin d) ℂ
  pos : ∀ i x, (S i x).PosSemidef
  sum_eq : ∀ i, ∑ x : ZMod m₁ × ZMod n₁, S i x = H
  trace_H2 : (H * H).trace.re = 1
  ortho : ∀ i j x y, i ≠ j → adjOrEq (strongProd (cycleGraph m₁) (cycleGraph n₁)) x y → S i x * S j y = 0
  trans_H_W : ∀ x τ : ZMod m₁ × ZMod n₁,
    (H * ∑ i : Fin M, S i (x + τ)).trace.re = (H * ∑ i : Fin M, S i x).trace.re
  trans_W_W : ∀ x y τ : ZMod m₁ × ZMod n₁,
    ((∑ i : Fin M, S i (x + τ)) * (∑ i : Fin M, S i (y + τ))).trace.re =
    ((∑ i : Fin M, S i x) * (∑ i : Fin M, S i y)).trace.re

/-- Direct-sum translation symmetrization and `Tr(H^2) = 1` normalization for `C_{m_1} ⊠ C_{n_1}`. -/
lemma exists_symNormalizedAsymCode {m₁ n₁ M d : ℕ} [NeZero m₁] [NeZero n₁]
    (code : EAZeroErrorCode (strongProd (cycleGraph m₁) (cycleGraph n₁)) M d) :
    ∃ D : ℕ, Nonempty (SymNormalizedAsymCode m₁ n₁ M D) := by
  let e : (ZMod m₁ × ZMod n₁) × Fin d ≃ Fin ((m₁ * n₁) * d) :=
    (Equiv.prodCongr (Fintype.equivFinOfCardEq (by simp [ZMod.card])) (Equiv.refl (Fin d))).trans
      finProdFinEquiv
  let blk : ((ZMod m₁ × ZMod n₁) → Matrix (Fin d) (Fin d) ℂ) →
      Matrix (Fin ((m₁ * n₁) * d)) (Fin ((m₁ * n₁) * d)) ℂ := fun A =>
    Matrix.of fun a b =>
      let p := e.symm a
      let q := e.symm b
      if p.1 = q.1 then A p.1 p.2 q.2 else 0
  have hblk_mul : ∀ A B, blk A * blk B = blk (fun τ => A τ * B τ) := by
    intro A B; ext a b
    simp only [blk, Matrix.mul_apply, Matrix.of_apply]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    by_cases hpq : (e.symm a).1 = (e.symm b).1
    · simp only [hpq, ↓reduceIte]
      rw [Finset.sum_eq_single (e.symm b).1]
      · simp
      · intro τ _ hτ; apply Finset.sum_eq_zero; intro r _; simp [Ne.symm hτ]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · simp only [hpq, ↓reduceIte]
      apply Finset.sum_eq_zero; intro τ _
      apply Finset.sum_eq_zero; intro r _
      by_cases h1 : (e.symm a).1 = τ
      · subst h1; simp [hpq]
      · simp [h1]
  have hblk_add : ∀ A B, blk A + blk B = blk (fun τ => A τ + B τ) := by
    intro A B; ext a b; simp only [blk, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  have hblk_sum : ∀ {ι : Type} (s : Finset ι) (A : ι → (ZMod m₁ × ZMod n₁) → Matrix (Fin d) (Fin d) ℂ),
      ∑ i ∈ s, blk (A i) = blk (fun τ => ∑ i ∈ s, A i τ) := by
    intro ι s A
    ext a b
    simp only [blk, Matrix.sum_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hblk_trace : ∀ A, (blk A).trace = ∑ τ : ZMod m₁ × ZMod n₁, (A τ).trace := by
    intro A
    simp only [Matrix.trace, Matrix.diag_apply, blk, Matrix.of_apply]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, ↓reduceIte]
  have hblk_pos : ∀ A, (∀ τ, (A τ).PosSemidef) → (blk A).PosSemidef := by
    intro A hA
    have hherm : (blk A).IsHermitian := by
      ext a b; simp only [blk, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h : (e.symm b).1 = (e.symm a).1
      · rw [if_pos h, if_pos h.symm, h]
        have := congrFun (congrFun (hA (e.symm a).1).isHermitian.eq (e.symm a).2) (e.symm b).2
        simpa [Matrix.conjTranspose_apply] using this
      · have h' : (e.symm a).1 ≠ (e.symm b).1 := Ne.symm h
        simp [h, h']
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun v => ?_⟩
    have hquad : star v ⬝ᵥ (blk A).mulVec v =
        ∑ τ : ZMod m₁ × ZMod n₁, star (fun r => v (e (τ, r))) ⬝ᵥ
          (A τ).mulVec (fun r => v (e (τ, r))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, blk, Matrix.of_apply]
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      apply Finset.sum_congr rfl; intro τ _
      apply Finset.sum_congr rfl; intro r _
      congr 1
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ hτ'; apply Finset.sum_eq_zero; intro r' _; simp [Ne.symm hτ']
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hquad]; exact Finset.sum_nonneg fun τ _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hA τ)).2 _
  have hH_pos : code.H.PosSemidef := by
    have i0 : Fin M := ⟨0, code.hm⟩
    rw [← code.sum_eq i0]
    exact posSemidef_sum Finset.univ _ (fun x _ => code.pos i0 x)
  have hH2_pos : 0 < (code.H * code.H).trace.re := by
    have hEqH : code.H * code.H = code.Hᴴ * code.H := by rw [hH_pos.isHermitian.eq]
    have hnn : 0 ≤ (code.H * code.H).trace.re := by
      rw [hEqH]; exact trace_conjTranspose_mul_self_nonneg code.H
    by_contra h0
    have heq0 : (code.H * code.H).trace.re = 0 := le_antisymm (le_of_not_gt h0) hnn
    have hH0 : code.H = 0 := by
      have h1 : code.Hᴴ * code.H = 0 := by
        rw [← hEqH]
        exact posSemidef_eq_zero_of_trace_re_eq_zero
          (by rw [hEqH]; exact Matrix.posSemidef_conjTranspose_mul_self code.H) heq0
      ext a b
      have hsq : ∑ r : Fin d, ∑ s : Fin d, ‖code.H r s‖ ^ 2 = 0 := by
        rw [← trace_conjTranspose_mul_self_re, h1]; simp
      have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Finset.sum_nonneg fun s _ => sq_nonneg _)).mp
        hsq a (Finset.mem_univ a)
      have hab := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg _)).mp ha b (Finset.mem_univ b)
      simpa using hab
    have htr := code.trace_H; rw [hH0, Matrix.trace_zero] at htr; exact zero_ne_one htr
  let Hblk := blk (fun _ => code.H)
  have hHblk2_pos : 0 < (Hblk * Hblk).trace.re := by
    simp only [Hblk, hblk_mul, hblk_trace, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      ZMod.card, nsmul_eq_mul]
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    have hmn_pos : (0 : ℝ) < (m₁ * n₁ : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos m₁) (NeZero.pos n₁))
    exact mul_pos hmn_pos hH2_pos
  let α : ℝ := (Real.sqrt (Hblk * Hblk).trace.re)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (Real.sqrt_pos.mpr hHblk2_pos)
  refine ⟨(m₁ * n₁) * d, ⟨{
    hM := code.hm
    hd := Nat.mul_pos (Nat.mul_pos (NeZero.pos m₁) (NeZero.pos n₁)) code.hd
    S := fun i x => (α : ℂ) • blk (fun τ => code.S i (x + τ))
    H := (α : ℂ) • Hblk
    pos := fun i x => posSemidef_smul_real (hblk_pos _ (fun τ => code.pos i (x + τ))) (le_of_lt hα_pos)
    sum_eq := fun i => by
      simp only [Hblk]
      rw [← Finset.smul_sum, hblk_sum Finset.univ (fun x τ => code.S i (x + τ))]
      have hfun : (fun τ => ∑ x : ZMod m₁ × ZMod n₁, code.S i (x + τ)) = fun _ => code.H := by
        funext τ
        exact (Equiv.sum_comp (Equiv.addRight τ) (fun x => code.S i x)).trans (code.sum_eq i)
      rw [hfun]
    trace_H2 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      simp only [α]
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hHblk2_pos), inv_mul_cancel₀ (ne_of_gt hHblk2_pos)]
    ortho := fun i j x y hij hxy => by
      simp only [Matrix.smul_mul, Matrix.mul_smul, hblk_mul]
      have h0 : (fun τ => code.S i (x + τ) * code.S j (y + τ)) = 0 := by
        funext τ
        apply code.ortho i j (x + τ) (y + τ) hij
        rcases hxy with rfl | ⟨hne, h1, h2⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨fun h => hne (add_right_cancel h), ?_, ?_⟩
          · rcases h1 with heq | ha
            · exact Or.inl (by simp [heq])
            · refine Or.inr ⟨fun h => ha.1 (add_right_cancel h), ?_⟩
              rcases ha.2 with h1' | h2'
              · exact Or.inl (by simp; linear_combination h1')
              · exact Or.inr (by simp; linear_combination h2')
          · rcases h2 with heq | ha
            · exact Or.inl (by simp [heq])
            · refine Or.inr ⟨fun h => ha.1 (add_right_cancel h), ?_⟩
              rcases ha.2 with h1' | h2'
              · exact Or.inl (by simp; linear_combination h1')
              · exact Or.inr (by simp; linear_combination h2')
      rw [h0]
      have hblk0 : blk (0 : (ZMod m₁ × ZMod n₁) → Matrix (Fin d) (Fin d) ℂ) = 0 := by
        ext a b; simp [blk]
      rw [hblk0, smul_zero, smul_zero]
    trans_H_W := fun x τ0 => by
      simp only [← Finset.smul_sum, hblk_sum, Hblk, Matrix.smul_mul, Matrix.mul_smul, hblk_mul,
        Matrix.trace_smul, smul_eq_mul, hblk_trace]
      have h1 : ∑ τ : ZMod m₁ × ZMod n₁, (code.H * ∑ i : Fin M, code.S i (x + τ0 + τ)).trace =
          ∑ τ : ZMod m₁ × ZMod n₁, (code.H * ∑ i : Fin M, code.S i (x + τ)).trace := by
        have hcomp := Equiv.sum_comp (Equiv.addLeft τ0)
          (fun τ => (code.H * ∑ i : Fin M, code.S i (x + τ)).trace)
        convert hcomp using 2 with τ
        simp [add_assoc]
      rw [h1]
    trans_W_W := fun x y τ0 => by
      simp only [← Finset.smul_sum, hblk_sum, Matrix.smul_mul, Matrix.mul_smul, hblk_mul,
        Matrix.trace_smul, smul_eq_mul, hblk_trace]
      have h1 : ∑ τ : ZMod m₁ × ZMod n₁,
            ((∑ i : Fin M, code.S i (x + τ0 + τ)) * (∑ i : Fin M, code.S i (y + τ0 + τ))).trace =
          ∑ τ : ZMod m₁ × ZMod n₁,
            ((∑ i : Fin M, code.S i (x + τ)) * (∑ i : Fin M, code.S i (y + τ))).trace := by
        have hcomp := Equiv.sum_comp (Equiv.addLeft τ0)
          (fun τ => ((∑ i : Fin M, code.S i (x + τ)) * (∑ i : Fin M, code.S i (y + τ))).trace)
        convert hcomp using 2 with τ
        simp [add_assoc]
      rw [h1]
  }⟩⟩

set_option maxHeartbeats 800000 in
/-- Lemma 2(b): Asymmetric halved clique defect bound for `C_{m_1} ⊠ C_{n_1}` (`5 ≤ m_1 < n_1` odd). -/
theorem lemma_slack_asym {m₁ n₁ M d : ℕ} [NeZero m₁] [NeZero n₁]
    (hm₁_odd : Odd m₁) (hn₁_odd : Odd n₁) (hm₁5 : 5 ≤ m₁) (hlt : m₁ < n₁)
    (code : SymNormalizedAsymCode m₁ n₁ M d)
    (hM_le : (M : ℝ) ≤ oddCycleTheta m₁ * oddCycleTheta n₁) :
    let W : ZMod m₁ × ZMod n₁ → Matrix (Fin d) (Fin d) ℂ := fun x => ∑ i : Fin M, code.S i x
    let K : Finset (ZMod m₁ × ZMod n₁) :=
      Finset.univ.filter (fun x => (x.1 = 0 ∨ x.1 = 1) ∧ (x.2 = 0 ∨ x.2 = 1))
    let K0 : Finset (ZMod m₁ × ZMod n₁) :=
      Finset.univ.filter (fun x => x.1 = 0 ∧ (x.2 = 0 ∨ x.2 = 1))
    let BK := ∑ x ∈ K, W x
    let BK0 := ∑ x ∈ K0, W x
    let dK := ((code.H - BK) * BK).trace.re
    let dK0 := ((code.H - BK0) * BK0).trace.re
    let Sslack := (M : ℝ) * (1 - (M : ℝ) / (oddCycleTheta m₁ * oddCycleTheta n₁))
    (code.H * BK).trace.re = 4 * (M : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) ∧
    (code.H * BK0).trace.re = 2 * (M : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) ∧
    max dK dK0 ≤ (2 : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) * (Sslack / (1 - oddCycleH m₁)) := by
  haveI : NeZero m₁ := ⟨by omega⟩
  haveI : NeZero n₁ := ⟨by omega⟩
  have hn₁5 : 5 ≤ n₁ := by omega
  have hm₁3 : 3 ≤ m₁ := by omega
  have hn₁3 : 3 ≤ n₁ := by omega
  have hm₁_pos : (0 : ℝ) < m₁ := Nat.cast_pos.mpr (by omega)
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (by omega)
  have hmn_pos : (0 : ℝ) < (m₁ : ℝ) * (n₁ : ℝ) := mul_pos hm₁_pos hn₁_pos
  have hh₁_gt : (1 / 2 : ℝ) < oddCycleH m₁ := oddCycleH_gt_half hm₁3
  have hh₁_lt : oddCycleH m₁ < 1 := oddCycleH_lt_one hm₁5
  have hh₂_gt : (1 / 2 : ℝ) < oddCycleH n₁ := oddCycleH_gt_half hn₁3
  have hh₂_lt_h₁ : oddCycleH n₁ < oddCycleH m₁ := by
    unfold oddCycleH
    have hc_lt : Real.cos (Real.pi / (m₁ : ℝ)) < Real.cos (Real.pi / (n₁ : ℝ)) := by
      apply Real.strictAntiOn_cos
      · exact ⟨by positivity, by linarith [div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n₁) : (1 : ℝ) < n₁)]⟩
      · exact ⟨by positivity, by linarith [div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m₁) : (1 : ℝ) < m₁)]⟩
      · exact (div_lt_div_iff_of_pos_left Real.pi_pos hn₁_pos hm₁_pos).mpr (by exact_mod_cast hlt)
    exact div_lt_div_of_pos_left one_pos (by have := cos_pi_div_odd_pos hm₁3; positivity) (by linarith)
  have h1mh₁_pos : 0 < 1 - oddCycleH m₁ := by linarith
  intro W K K0 BK BK0 dK dK0 Sslack
  have hW_pos : ∀ x, (W x).PosSemidef := fun x => posSemidef_sum Finset.univ _ (fun i _ => code.pos i x)
  have hH_pos : code.H.PosSemidef := by
    have i0 : Fin M := ⟨0, code.hM⟩
    rw [← code.sum_eq i0]; exact posSemidef_sum Finset.univ _ (fun x _ => code.pos i0 x)
  have hsum_W : ∑ x : ZMod m₁ × ZMod n₁, W x = (M : ℂ) • code.H := by
    simp only [W]; rw [Finset.sum_comm]
    simp only [code.sum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
  have hHW_const : ∀ x : ZMod m₁ × ZMod n₁, (code.H * W x).trace.re = (M : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) := by
    intro x
    have hall : ∀ y, (code.H * W y).trace.re = (code.H * W x).trace.re := fun y => by
      have h := code.trans_H_W x (y - x); simpa [W] using h
    have hsum : ∑ y : ZMod m₁ × ZMod n₁, (code.H * W y).trace.re = (M : ℝ) := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hsum_W, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero, code.trace_H2, mul_one]
    have hcard : ∑ y : ZMod m₁ × ZMod n₁, (code.H * W y).trace.re =
        ((m₁ : ℝ) * (n₁ : ℝ)) * (code.H * W x).trace.re := by
      simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
      push_cast; rfl
    rw [eq_div_iff (ne_of_gt hmn_pos)]; linarith
  have h01_m : (0 : ZMod m₁) ≠ 1 := by
    intro h; have := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at this; omega
  have h01_n : (0 : ZMod n₁) ≠ 1 := by
    intro h; have := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at this; omega
  have hK_card : K.card = 4 := by
    have heq : K = ({0, 1} : Finset (ZMod m₁)) ×ˢ ({0, 1} : Finset (ZMod n₁)) := by
      ext ⟨a, b⟩; simp [K]
    rw [heq, Finset.card_product, Finset.card_pair h01_m, Finset.card_pair h01_n]
  have hK0_card : K0.card = 2 := by
    have heq : K0 = ({0} : Finset (ZMod m₁)) ×ˢ ({0, 1} : Finset (ZMod n₁)) := by
      ext ⟨a, b⟩; simp [K0]; tauto
    rw [heq, Finset.card_product, Finset.card_singleton, Finset.card_pair h01_n]
  have hHBK : (code.H * BK).trace.re = 4 * (M : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) := by
    simp only [BK, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, hHW_const, Finset.sum_const,
      hK_card, nsmul_eq_mul]; push_cast; ring
  have hHBK0 : (code.H * BK0).trace.re = 2 * (M : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) := by
    simp only [BK0, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, hHW_const, Finset.sum_const,
      hK0_card, nsmul_eq_mul]; push_cast; ring
  refine ⟨hHBK, hHBK0, ?_⟩
  have hgram := oddCycleAsym_gram_bound hm₁_odd hm₁5 hn₁_odd hn₁5 W code.H (M : ℝ)
    (fun x => (hW_pos x).isHermitian) hH_pos.isHermitian code.trace_H2 hsum_W
  have hWW_adj : ∀ x y : ZMod m₁ × ZMod n₁,
      adjOrEq (strongProd (cycleGraph m₁) (cycleGraph n₁)) x y →
      (W x * W y).trace.re = ∑ i : Fin M, (code.S i x * code.S i y).trace.re := by
    intro x y hxy
    simp only [W]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_eq_single i]
    · intro j _ hji; rw [code.ortho i j x y hji.symm hxy]; simp
    · intro h0; exact absurd (Finset.mem_univ _) h0
  let pairTr : ZMod m₁ × ZMod n₁ → ZMod m₁ × ZMod n₁ → ℝ :=
    fun x y => ∑ i : Fin M, (code.S i x * code.S i y).trace.re
  have hpairTr_nn : ∀ x y, 0 ≤ pairTr x y := fun x y =>
    Finset.sum_nonneg fun i _ => trace_mul_re_nonneg_of_posSemidef (code.pos i x) (code.pos i y)
  let D : ℝ := (M : ℝ) - ∑ x : ZMod m₁ × ZMod n₁, pairTr x x
  let D1m : ℝ := ∑ x : ZMod m₁ × ZMod n₁, ∑ y ∈ Finset.univ.filter (fun y : ZMod m₁ × ZMod n₁ =>
    (cycleGraph m₁).Adj x.1 y.1 ∧ x.2 = y.2), pairTr x y
  let D1n : ℝ := ∑ x : ZMod m₁ × ZMod n₁, ∑ y ∈ Finset.univ.filter (fun y : ZMod m₁ × ZMod n₁ =>
    x.1 = y.1 ∧ (cycleGraph n₁).Adj x.2 y.2), pairTr x y
  let D2 : ℝ := ∑ x : ZMod m₁ × ZMod n₁, ∑ y ∈ Finset.univ.filter (fun y : ZMod m₁ × ZMod n₁ =>
    (cycleGraph m₁).Adj x.1 y.1 ∧ (cycleGraph n₁).Adj x.2 y.2), pairTr x y
  let Dnon : ℝ := ∑ x : ZMod m₁ × ZMod n₁, ∑ y ∈ Finset.univ.filter (fun y : ZMod m₁ × ZMod n₁ =>
    ¬ adjOrEq (strongProd (cycleGraph m₁) (cycleGraph n₁)) x y), pairTr x y
  have hDnon_nn : 0 ≤ Dnon := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpairTr_nn _ _
  have hD1m_nn : 0 ≤ D1m := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpairTr_nn _ _
  have hD1n_nn : 0 ≤ D1n := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpairTr_nn _ _
  have hD2_nn : 0 ≤ D2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpairTr_nn _ _
  -- Partition `D = Dnon + D1m + D1n + D2`
  have hD_decomp : D = Dnon + D1m + D1n + D2 := by
    have htotal : ∑ x : ZMod m₁ × ZMod n₁, ∑ y : ZMod m₁ × ZMod n₁, pairTr x y = (M : ℝ) := by
      simp only [pairTr]
      have hswap : ∑ x : ZMod m₁ × ZMod n₁, ∑ y : ZMod m₁ × ZMod n₁, ∑ i : Fin M,
          (code.S i x * code.S i y).trace.re =
          ∑ i : Fin M, ((∑ x : ZMod m₁ × ZMod n₁, code.S i x) *
            (∑ y : ZMod m₁ × ZMod n₁, code.S i y)).trace.re := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
        rw [Finset.sum_comm]
      rw [hswap]; simp [code.sum_eq, code.trace_H2]
    have hsplit : ∑ x : ZMod m₁ × ZMod n₁, ∑ y : ZMod m₁ × ZMod n₁, pairTr x y =
        (∑ x, pairTr x x) + Dnon + D1m + D1n + D2 := by
      simp only [Dnon, D1m, D1n, D2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      simp_rw [Finset.sum_filter]
      rw [show pairTr x x = ∑ y : ZMod m₁ × ZMod n₁, if y = x then pairTr x y else 0 by
        rw [Finset.sum_eq_single x]; simp; intro y _ hy; simp [hy]; intro h0; exact absurd (Finset.mem_univ _) h0]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _
      by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2
      · have hyx : y = x := Prod.ext h1.symm h2.symm
        subst hyx
        simp [adjOrEq, (cycleGraph m₁).irrefl, (cycleGraph n₁).irrefl]
      · have hyx : y ≠ x := fun h => h2 (congrArg Prod.snd h).symm
        by_cases ha2 : (cycleGraph n₁).Adj x.2 y.2
        · have hadj : adjOrEq (strongProd (cycleGraph m₁) (cycleGraph n₁)) x y :=
            Or.inr ⟨hyx.symm, Or.inl h1, Or.inr ha2⟩
          simp [hyx, h1, h2, ha2, hadj, (cycleGraph m₁).irrefl]
        · have hnadj : ¬ adjOrEq (strongProd (cycleGraph m₁) (cycleGraph n₁)) x y := by
            rintro (rfl | ⟨_, _, h2'⟩); exact h2 rfl; exact h2 (h2'.resolve_right ha2)
          simp [hyx, h1, h2, ha2, hnadj, (cycleGraph m₁).irrefl]
      · have hyx : y ≠ x := fun h => h1 (congrArg Prod.fst h).symm
        by_cases ha1 : (cycleGraph m₁).Adj x.1 y.1
        · have hadj : adjOrEq (strongProd (cycleGraph m₁) (cycleGraph n₁)) x y :=
            Or.inr ⟨hyx.symm, Or.inr ha1, Or.inl h2⟩
          simp [hyx, h1, h2, ha1, hadj, (cycleGraph n₁).irrefl]
        · have hnadj : ¬ adjOrEq (strongProd (cycleGraph m₁) (cycleGraph n₁)) x y := by
            rintro (rfl | ⟨_, h1', _⟩); exact h1 rfl; exact h1 (h1'.resolve_right ha1)
          simp [hyx, h1, h2, ha1, hnadj, (cycleGraph n₁).irrefl]
      · have hyx : y ≠ x := fun h => h1 (congrArg Prod.fst h).symm
        by_cases ha1 : (cycleGraph m₁).Adj x.1 y.1 <;> by_cases ha2 : (cycleGraph n₁).Adj x.2 y.2
        · have hadj : adjOrEq (strongProd (cycleGraph m₁) (cycleGraph n₁)) x y :=
            Or.inr ⟨hyx.symm, Or.inr ha1, Or.inr ha2⟩
          simp [hyx, h1, h2, ha1, ha2, hadj]
        · have hnadj : ¬ adjOrEq (strongProd (cycleGraph m₁) (cycleGraph n₁)) x y := by
            rintro (rfl | ⟨_, _, h2'⟩); exact h2 rfl; exact h2 (h2'.resolve_right ha2)
          simp [hyx, h1, h2, ha1, ha2, hnadj]
        · have hnadj : ¬ adjOrEq (strongProd (cycleGraph m₁) (cycleGraph n₁)) x y := by
            rintro (rfl | ⟨_, h1', _⟩); exact h1 rfl; exact h1 (h1'.resolve_right ha1)
          simp [hyx, h1, h2, ha1, ha2, hnadj]
        · have hnadj : ¬ adjOrEq (strongProd (cycleGraph m₁) (cycleGraph n₁)) x y := by
            rintro (rfl | ⟨_, h1', _⟩); exact h1 rfl; exact h1 (h1'.resolve_right ha1)
          simp [hyx, h1, h2, ha1, ha2, hnadj]
    linarith
  -- From `hgram`: `Dnon + (1 - h₁) D1m + (1 - h₂) D1n + (1 - h₁ h₂) D2 ≤ Sslack`
  have hslack_ineq : Dnon + (1 - oddCycleH m₁) * D1m + (1 - oddCycleH n₁) * D1n +
      (1 - oddCycleH m₁ * oddCycleH n₁) * D2 ≤ Sslack := by
    have hF_eval : ∀ x y : ZMod m₁ × ZMod n₁,
        ((if x.1 = y.1 then (1 : ℝ) else if (cycleGraph m₁).Adj x.1 y.1 then oddCycleH m₁ else 0) *
         (if x.2 = y.2 then (1 : ℝ) else if (cycleGraph n₁).Adj x.2 y.2 then oddCycleH n₁ else 0)) *
          (W x * W y).trace.re =
        (if y = x then pairTr x x else 0) +
        (if (cycleGraph m₁).Adj x.1 y.1 ∧ x.2 = y.2 then oddCycleH m₁ * pairTr x y else 0) +
        (if x.1 = y.1 ∧ (cycleGraph n₁).Adj x.2 y.2 then oddCycleH n₁ * pairTr x y else 0) +
        (if (cycleGraph m₁).Adj x.1 y.1 ∧ (cycleGraph n₁).Adj x.2 y.2 then oddCycleH m₁ * oddCycleH n₁ * pairTr x y else 0) := by
      intro x y
      by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2
      · have hyx : y = x := Prod.ext h1.symm h2.symm
        subst hyx
        rw [hWW_adj y y (Or.inl rfl)]
        simp [pairTr, (cycleGraph m₁).irrefl, (cycleGraph n₁).irrefl]
      · have hyx : y ≠ x := fun h => h2 (congrArg Prod.snd h).symm
        by_cases ha2 : (cycleGraph n₁).Adj x.2 y.2
        · rw [hWW_adj x y (Or.inr ⟨hyx.symm, Or.inl h1, Or.inr ha2⟩)]
          simp [pairTr, hyx, h1, h2, ha2, (cycleGraph m₁).irrefl]
        · simp [hyx, h1, h2, ha2, (cycleGraph m₁).irrefl]
      · have hyx : y ≠ x := fun h => h1 (congrArg Prod.fst h).symm
        by_cases ha1 : (cycleGraph m₁).Adj x.1 y.1
        · rw [hWW_adj x y (Or.inr ⟨hyx.symm, Or.inr ha1, Or.inl h2⟩)]
          simp [pairTr, hyx, h1, h2, ha1, (cycleGraph n₁).irrefl]
        · simp [hyx, h1, h2, ha1, (cycleGraph n₁).irrefl]
      · have hyx : y ≠ x := fun h => h1 (congrArg Prod.fst h).symm
        by_cases ha1 : (cycleGraph m₁).Adj x.1 y.1 <;> by_cases ha2 : (cycleGraph n₁).Adj x.2 y.2
        · rw [hWW_adj x y (Or.inr ⟨hyx.symm, Or.inr ha1, Or.inr ha2⟩)]
          simp [pairTr, hyx, h1, h2, ha1, ha2]
        · simp [hyx, h1, h2, ha1, ha2]
        · simp [hyx, h1, h2, ha1, ha2]
        · simp [hyx, h1, h2, ha1, ha2]
    simp_rw [hF_eval, Finset.sum_add_distrib] at hgram
    have hdiag_s : ∑ x : ZMod m₁ × ZMod n₁, ∑ y : ZMod m₁ × ZMod n₁, (if y = x then pairTr x x else 0) =
        (M : ℝ) - D := by simp [D]
    have hs1m : ∑ x : ZMod m₁ × ZMod n₁, ∑ y : ZMod m₁ × ZMod n₁,
        (if (cycleGraph m₁).Adj x.1 y.1 ∧ x.2 = y.2 then oddCycleH m₁ * pairTr x y else 0) =
        oddCycleH m₁ * D1m := by
      simp only [D1m, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_filter]
    have hs1n : ∑ x : ZMod m₁ × ZMod n₁, ∑ y : ZMod m₁ × ZMod n₁,
        (if x.1 = y.1 ∧ (cycleGraph n₁).Adj x.2 y.2 then oddCycleH n₁ * pairTr x y else 0) =
        oddCycleH n₁ * D1n := by
      simp only [D1n, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_filter]
    have hs2 : ∑ x : ZMod m₁ × ZMod n₁, ∑ y : ZMod m₁ × ZMod n₁,
        (if (cycleGraph m₁).Adj x.1 y.1 ∧ (cycleGraph n₁).Adj x.2 y.2 then
          oddCycleH m₁ * oddCycleH n₁ * pairTr x y else 0) =
        oddCycleH m₁ * oddCycleH n₁ * D2 := by
      simp only [D2, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_filter]
    rw [hdiag_s, hs1m, hs1n, hs2] at hgram
    have hSslack_eq : (M : ℝ) - (M : ℝ) ^ 2 / (oddCycleTheta m₁ * oddCycleTheta n₁) = Sslack := by
      simp only [Sslack]; ring
    linarith [hgram, hD_decomp, hSslack_eq]
  -- 1. Bound `dK0` by dropping cross terms
  have hdK0_le : dK0 ≤ (2 : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) * (Sslack / (1 - oddCycleH m₁)) := by
    have hBK0_sq : (BK0 * BK0).trace.re =
        ∑ x ∈ K0, (W x * W x).trace.re + ∑ x ∈ K0, ∑ y ∈ K0.erase x, (W x * W y).trace.re := by
      simp only [BK0]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x hx
      exact (Finset.add_sum_erase K0 (fun y => (W x * W y).trace.re) hx).symm
    have hcross_nn : 0 ≤ ∑ x ∈ K0, ∑ y ∈ K0.erase x, (W x * W y).trace.re :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        trace_mul_re_nonneg_of_posSemidef (hW_pos x) (hW_pos y)
    have hdiag_const : ∀ x : ZMod m₁ × ZMod n₁,
        (code.H * W x - W x * W x).trace.re = D / ((m₁ : ℝ) * (n₁ : ℝ)) := by
      intro x
      have hall : ∀ y, (code.H * W y - W y * W y).trace.re = (code.H * W x - W x * W x).trace.re := by
        intro y
        simp only [Matrix.trace_sub, Complex.sub_re]
        have h1 := code.trans_H_W x (y - x)
        have h2 := code.trans_W_W x x (y - x)
        simp only [add_sub_cancel] at h1 h2; linarith
      have hsum : ∑ y : ZMod m₁ × ZMod n₁, (code.H * W y - W y * W y).trace.re = D := by
        simp only [Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib]
        have hs1 : ∑ y : ZMod m₁ × ZMod n₁, (code.H * W y).trace.re = (M : ℝ) := by
          simp [hHW_const, Fintype.card_prod, ZMod.card]; field_simp [ne_of_gt hmn_pos]
        have hs2 : ∑ y : ZMod m₁ × ZMod n₁, (W y * W y).trace.re = ∑ y, pairTr y y :=
          Finset.sum_congr rfl (fun y _ => hWW_adj y y (Or.inl rfl))
        rw [hs1, hs2]
      have hcard : ∑ y : ZMod m₁ × ZMod n₁, (code.H * W y - W y * W y).trace.re =
          ((m₁ : ℝ) * (n₁ : ℝ)) * (code.H * W x - W x * W x).trace.re := by
        simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast; rfl
      rw [eq_div_iff (ne_of_gt hmn_pos)]; linarith
    have hdK0_step : dK0 ≤ (2 : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) * D := by
      have h1 : dK0 = ∑ x ∈ K0, (code.H * W x - W x * W x).trace.re -
          ∑ x ∈ K0, ∑ y ∈ K0.erase x, (W x * W y).trace.re := by
        simp only [dK0, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, hBK0_sq]
        have h2 : (code.H * BK0).trace.re = ∑ x ∈ K0, (code.H * W x).trace.re := by
          simp [BK0, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
        rw [h2]; simp only [Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib]; ring
      have h2 : ∑ x ∈ K0, (code.H * W x - W x * W x).trace.re = (2 : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) * D := by
        simp_rw [hdiag_const, Finset.sum_const, hK0_card, nsmul_eq_mul]; push_cast; ring
      linarith
    have hD_le : D ≤ Sslack / (1 - oddCycleH m₁) := by
      rw [le_div_iff₀ h1mh₁_pos, hD_decomp]
      have h12 : 1 - oddCycleH m₁ ≤ 1 - oddCycleH n₁ := by linarith
      have hprod : 1 - oddCycleH m₁ ≤ 1 - oddCycleH m₁ * oddCycleH n₁ := by nlinarith
      nlinarith [hslack_ineq, hDnon_nn, hD1m_nn, hD1n_nn, hD2_nn, hh₁_gt]
    calc dK0 ≤ (2 : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) * D := hdK0_step
      _ ≤ (2 : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) * (Sslack / (1 - oddCycleH m₁)) :=
          mul_le_mul_of_nonneg_left hD_le (by positivity)
  -- 2. Bound `dK` via translation averaging on `K = {0,1} × {0,1}`
  have hdK_le : dK ≤ (2 : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) * (Sslack / (1 - oddCycleH m₁)) := by
    have hcount1d : ∀ (N : ℕ) [NeZero N] (_hN5 : 5 ≤ N) (a b : ZMod N),
        (Finset.univ.filter (fun τ : ZMod N =>
          (a - τ = 0 ∨ a - τ = 1) ∧ (b - τ = 0 ∨ b - τ = 1))).card =
        if a = b then 2 else if (cycleGraph N).Adj a b then 1 else 0 := by
      intro N _ hN5 a b
      have h01 : (0 : ZMod N) ≠ 1 := by
        intro h; have := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at this; omega
      by_cases hab : a = b
      · subst hab
        have heq : Finset.univ.filter (fun τ : ZMod N =>
            (a - τ = 0 ∨ a - τ = 1) ∧ (a - τ = 0 ∨ a - τ = 1)) = {a, a - 1} := by
          ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (h1 | h2)
            · exact Or.inl (by linear_combination -h1)
            · exact Or.inr (by linear_combination -h2)
          · rintro (rfl | rfl)
            · exact Or.inl (by ring)
            · exact Or.inr (by ring)
        rw [heq, Finset.card_pair (by intro h; exact h01 (by linear_combination -h))]; simp
      · by_cases hadj : (cycleGraph N).Adj a b
        · simp only [hab, hadj, ↓reduceIte]
          rcases hadj.2 with h1 | h2
          · have heq : Finset.univ.filter (fun τ : ZMod N =>
                (a - τ = 0 ∨ a - τ = 1) ∧ (b - τ = 0 ∨ b - τ = 1)) = {b} := by
              ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨(ha0 | ha1), (hb0 | hb1)⟩
                · exact absurd (by linear_combination ha0 - hb0) hab
                · exfalso
                  have h2' : ((2 : ℕ) : ZMod N) = 0 := by push_cast; linear_combination -(h1 - ha0 + hb1)
                  have h3 := congrArg ZMod.val h2'
                  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h3; omega
                · linear_combination -hb0
                · exact absurd (by linear_combination ha1 - hb1) hab
              · rintro rfl; exact ⟨Or.inr h1, Or.inl (by ring)⟩
            rw [heq, Finset.card_singleton]
          · have heq : Finset.univ.filter (fun τ : ZMod N =>
                (a - τ = 0 ∨ a - τ = 1) ∧ (b - τ = 0 ∨ b - τ = 1)) = {a} := by
              ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨(ha0 | ha1), (hb0 | hb1)⟩
                · exact absurd (by linear_combination ha0 - hb0) hab
                · linear_combination -ha0
                · exfalso
                  have h2' : ((2 : ℕ) : ZMod N) = 0 := by push_cast; linear_combination -(h2 + ha1 - hb0)
                  have h3 := congrArg ZMod.val h2'
                  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h3; omega
                · exact absurd (by linear_combination ha1 - hb1) hab
              · rintro rfl; exact ⟨Or.inl (by ring), Or.inr h2⟩
            rw [heq, Finset.card_singleton]
        · simp only [hab, hadj, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro τ _ ⟨ha, hb⟩
          rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
          · exact hab (by linear_combination ha0 - hb0)
          · exact hadj ⟨hab, Or.inr (by linear_combination hb1 - ha0)⟩
          · exact hadj ⟨hab, Or.inl (by linear_combination ha1 - hb0)⟩
          · exact hab (by linear_combination ha1 - hb1)
    have hcount2d : ∀ x y : ZMod m₁ × ZMod n₁,
        (Finset.univ.filter (fun τ : ZMod m₁ × ZMod n₁ => x - τ ∈ K ∧ y - τ ∈ K)).card =
        (if x.1 = y.1 then 2 else if (cycleGraph m₁).Adj x.1 y.1 then 1 else 0) *
        (if x.2 = y.2 then 2 else if (cycleGraph n₁).Adj x.2 y.2 then 1 else 0) := by
      intro x y
      have heq : Finset.univ.filter (fun τ : ZMod m₁ × ZMod n₁ => x - τ ∈ K ∧ y - τ ∈ K) =
          (Finset.univ.filter (fun τ₁ : ZMod m₁ => (x.1 - τ₁ = 0 ∨ x.1 - τ₁ = 1) ∧ (y.1 - τ₁ = 0 ∨ y.1 - τ₁ = 1))) ×ˢ
          (Finset.univ.filter (fun τ₂ : ZMod n₁ => (x.2 - τ₂ = 0 ∨ x.2 - τ₂ = 1) ∧ (y.2 - τ₂ = 0 ∨ y.2 - τ₂ = 1))) := by
        ext ⟨τ₁, τ₂⟩
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Prod.fst_sub, Prod.snd_sub]
        exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩,
          fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
      rw [heq, Finset.card_product, hcount1d m₁ hm₁5 x.1 y.1, hcount1d n₁ hn₁5 x.2 y.2]
    have htrans_dK : ∀ τ : ZMod m₁ × ZMod n₁,
        (∑ x ∈ K, (code.H * W (x + τ)).trace.re) -
        (∑ x ∈ K, ∑ y ∈ K, (W (x + τ) * W (y + τ)).trace.re) = dK := by
      intro τ
      have h1 : ∑ x ∈ K, (code.H * W (x + τ)).trace.re = (code.H * BK).trace.re := by
        simp only [BK, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
        apply Finset.sum_congr rfl; intro x _; exact code.trans_H_W x τ
      have h2 : ∑ x ∈ K, ∑ y ∈ K, (W (x + τ) * W (y + τ)).trace.re = (BK * BK).trace.re := by
        simp only [BK]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
        apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
        exact code.trans_W_W x y τ
      simp only [dK, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, h1, h2]
    have havg : ((m₁ : ℝ) * (n₁ : ℝ)) * dK = 4 * Dnon + 2 * D1m + 2 * D1n + 3 * D2 := by
      have h1 : ((m₁ : ℝ) * (n₁ : ℝ)) * dK =
          ∑ τ : ZMod m₁ × ZMod n₁,
            ((∑ x ∈ K, (code.H * W (x + τ)).trace.re) -
             (∑ x ∈ K, ∑ y ∈ K, (W (x + τ) * W (y + τ)).trace.re)) := by
        simp_rw [htrans_dK, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast; rfl
      rw [h1, Finset.sum_sub_distrib]
      have hs1 : ∑ τ : ZMod m₁ × ZMod n₁, ∑ x ∈ K, (code.H * W (x + τ)).trace.re = 4 * (M : ℝ) := by
        simp_rw [hHW_const, Finset.sum_const, hK_card, Finset.card_univ, Fintype.card_prod,
          ZMod.card, nsmul_eq_mul]
        push_cast; field_simp [ne_of_gt hmn_pos]
      have hs2 : ∑ τ : ZMod m₁ × ZMod n₁, ∑ x ∈ K, ∑ y ∈ K, (W (x + τ) * W (y + τ)).trace.re =
          4 * (∑ x, pairTr x x) + 2 * D1m + 2 * D1n + D2 := by
        have hreidx : ∑ τ : ZMod m₁ × ZMod n₁, ∑ x ∈ K, ∑ y ∈ K, (W (x + τ) * W (y + τ)).trace.re =
            ∑ x' : ZMod m₁ × ZMod n₁, ∑ y' : ZMod m₁ × ZMod n₁,
              ((Finset.univ.filter (fun τ : ZMod m₁ × ZMod n₁ => x' - τ ∈ K ∧ y' - τ ∈ K)).card : ℝ) *
              (W x' * W y').trace.re := by
          have hstep : ∀ τ : ZMod m₁ × ZMod n₁,
              ∑ x ∈ K, ∑ y ∈ K, (W (x + τ) * W (y + τ)).trace.re =
              ∑ x' : ZMod m₁ × ZMod n₁, ∑ y' : ZMod m₁ × ZMod n₁,
                if x' - τ ∈ K ∧ y' - τ ∈ K then (W x' * W y').trace.re else 0 := by
            intro τ
            rw [← Equiv.sum_comp (Equiv.addRight τ) (fun x' => ∑ y' : ZMod m₁ × ZMod n₁,
              if x' - τ ∈ K ∧ y' - τ ∈ K then (W x' * W y').trace.re else 0)]
            simp only [Equiv.coe_addRight, add_sub_cancel_right]
            have hinner : ∀ x : ZMod m₁ × ZMod n₁,
                (∑ y' : ZMod m₁ × ZMod n₁, if x ∈ K ∧ y' - τ ∈ K then (W (x + τ) * W y').trace.re else 0) =
                if x ∈ K then ∑ y ∈ K, (W (x + τ) * W (y + τ)).trace.re else 0 := by
              intro x; by_cases hx : x ∈ K
              · simp only [hx, true_and, ↓reduceIte]
                rw [← Equiv.sum_comp (Equiv.addRight τ) (fun y' =>
                  if y' - τ ∈ K then (W (x + τ) * W y').trace.re else 0)]
                simp [Finset.sum_filter]
              · simp [hx]
            simp_rw [hinner]
            simp only [Finset.sum_ite_mem, Finset.univ_inter]
          simp_rw [hstep]
          rw [Finset.sum_comm]; conv_lhs => arg 2; ext x'; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x' _
          apply Finset.sum_congr rfl; intro y' _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hreidx]
        simp_rw [hcount2d]
        have hterm_split : ∀ x' y' : ZMod m₁ × ZMod n₁,
            (((if x'.1 = y'.1 then 2 else if (cycleGraph m₁).Adj x'.1 y'.1 then 1 else 0) *
              (if x'.2 = y'.2 then 2 else if (cycleGraph n₁).Adj x'.2 y'.2 then 1 else 0) : ℕ) : ℝ) *
              (W x' * W y').trace.re =
            (if y' = x' then 4 * pairTr x' x' else 0) +
            (if (cycleGraph m₁).Adj x'.1 y'.1 ∧ x'.2 = y'.2 then 2 * pairTr x' y' else 0) +
            (if x'.1 = y'.1 ∧ (cycleGraph n₁).Adj x'.2 y'.2 then 2 * pairTr x' y' else 0) +
            (if (cycleGraph m₁).Adj x'.1 y'.1 ∧ (cycleGraph n₁).Adj x'.2 y'.2 then pairTr x' y' else 0) := by
          intro x' y'
          by_cases h1 : x'.1 = y'.1 <;> by_cases h2 : x'.2 = y'.2
          · have hyx : y' = x' := Prod.ext h1.symm h2.symm
            subst hyx; rw [hWW_adj y' y' (Or.inl rfl)]
            simp [pairTr]
          · have hyx : y' ≠ x' := fun h => h2 (congrArg Prod.snd h).symm
            by_cases ha2 : (cycleGraph n₁).Adj x'.2 y'.2
            · rw [hWW_adj x' y' (Or.inr ⟨hyx.symm, Or.inl h1, Or.inr ha2⟩)]
              simp [pairTr, hyx, h1, h2, ha2]
            · simp [hyx, h1, h2, ha2]
          · have hyx : y' ≠ x' := fun h => h1 (congrArg Prod.fst h).symm
            by_cases ha1 : (cycleGraph m₁).Adj x'.1 y'.1
            · rw [hWW_adj x' y' (Or.inr ⟨hyx.symm, Or.inr ha1, Or.inl h2⟩)]
              simp [pairTr, hyx, h1, h2, ha1]
            · simp [hyx, h1, h2, ha1]
          · have hyx : y' ≠ x' := fun h => h1 (congrArg Prod.fst h).symm
            by_cases ha1 : (cycleGraph m₁).Adj x'.1 y'.1 <;> by_cases ha2 : (cycleGraph n₁).Adj x'.2 y'.2
            · rw [hWW_adj x' y' (Or.inr ⟨hyx.symm, Or.inr ha1, Or.inr ha2⟩)]
              simp [pairTr, hyx, h1, h2, ha1, ha2]
            · simp [hyx, h1, h2, ha1, ha2]
            · simp [hyx, h1, h2, ha1, ha2]
            · simp [hyx, h1, h2, ha1, ha2]
        simp_rw [hterm_split, Finset.sum_add_distrib]
        have hs_d : ∑ x' : ZMod m₁ × ZMod n₁, ∑ y' : ZMod m₁ × ZMod n₁,
            (if y' = x' then 4 * pairTr x' x' else 0) = 4 * ∑ x', pairTr x' x' := by
          simp [Finset.mul_sum]
        have hs_1m : ∑ x' : ZMod m₁ × ZMod n₁, ∑ y' : ZMod m₁ × ZMod n₁,
            (if (cycleGraph m₁).Adj x'.1 y'.1 ∧ x'.2 = y'.2 then 2 * pairTr x' y' else 0) = 2 * D1m := by
          simp only [D1m, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x' _
          rw [Finset.sum_filter]
        have hs_1n : ∑ x' : ZMod m₁ × ZMod n₁, ∑ y' : ZMod m₁ × ZMod n₁,
            (if x'.1 = y'.1 ∧ (cycleGraph n₁).Adj x'.2 y'.2 then 2 * pairTr x' y' else 0) = 2 * D1n := by
          simp only [D1n, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x' _
          rw [Finset.sum_filter]
        have hs_2 : ∑ x' : ZMod m₁ × ZMod n₁, ∑ y' : ZMod m₁ × ZMod n₁,
            (if (cycleGraph m₁).Adj x'.1 y'.1 ∧ (cycleGraph n₁).Adj x'.2 y'.2 then pairTr x' y' else 0) = D2 := by
          simp only [D2]; apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_filter]
        rw [hs_d, hs_1m, hs_1n, hs_2]
      rw [hs1, hs2]
      have hMD : (M : ℝ) - ∑ x, pairTr x x = D := rfl
      linarith [hD_decomp, hMD]
    -- Compare term-by-term: `4 Dnon + 2 D1m + 2 D1n + 3 D2 ≤ (2 / (1 - h₁)) * Sslack`
    have hterm_le : 4 * Dnon + 2 * D1m + 2 * D1n + 3 * D2 ≤ 2 / (1 - oddCycleH m₁) * Sslack := by
      have h1 : 4 * (1 - oddCycleH m₁) ≤ 2 := by linarith
      have h2 : 2 * (1 - oddCycleH m₁) ≤ 2 * (1 - oddCycleH n₁) := by linarith
      have h3 : 3 * (1 - oddCycleH m₁) ≤ 2 * (1 - oddCycleH m₁ * oddCycleH n₁) := by
        have hsq : 1 - oddCycleH m₁ ^ 2 ≤ 1 - oddCycleH m₁ * oddCycleH n₁ := by nlinarith
        have hfac : 2 * (1 - oddCycleH m₁ ^ 2) - 3 * (1 - oddCycleH m₁) =
            (1 - oddCycleH m₁) * (2 * oddCycleH m₁ - 1) := by ring
        nlinarith [hsq, hfac, hh₁_gt, h1mh₁_pos]
      rw [show 2 / (1 - oddCycleH m₁) * Sslack = (2 * Sslack) / (1 - oddCycleH m₁) by ring,
        le_div_iff₀' h1mh₁_pos]
      nlinarith [hslack_ineq, hDnon_nn, hD1m_nn, hD1n_nn, hD2_nn, h1, h2, h3]
    calc dK = (((m₁ : ℝ) * (n₁ : ℝ)) * dK) / ((m₁ : ℝ) * (n₁ : ℝ)) := by field_simp [ne_of_gt hmn_pos]
      _ ≤ (2 / (1 - oddCycleH m₁) * Sslack) / ((m₁ : ℝ) * (n₁ : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith [havg, hterm_le]) (le_of_lt hmn_pos)
      _ = (2 : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) * (Sslack / (1 - oddCycleH m₁)) := by ring
  exact max_le hdK_le hdK0_le

/-- Theorem 1(a), asymmetric case: Alternation criterion for `C_{m_1} ⊠ C_{n_1}` (`5 ≤ m_1 < n_1` odd). -/
theorem theorem_odd_cycles_a_asym {m₁ n₁ M d : ℕ} [NeZero m₁] [NeZero n₁]
    (hm₁_odd : Odd m₁) (hn₁_odd : Odd n₁) (hm₁5 : 5 ≤ m₁) (hlt : m₁ < n₁)
    (code : EAZeroErrorCode (strongProd (cycleGraph m₁) (cycleGraph n₁)) M d)
    (hM_le : (M : ℝ) ≤ oddCycleTheta m₁ * oddCycleTheta n₁) :
    let h₁ := oddCycleH m₁
    let t₁ := oddCycleTheta m₁
    let t₂ := oddCycleTheta n₁
    let a := 2 * (M : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ))
    let u_max := 2 * (M : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ) * (1 - h₁)) * (1 - (M : ℝ) / (t₁ * t₂))
    a < 1 / 2 ∧
    ∃ u ∈ Set.Icc (0 : ℝ) u_max,
      1 - 2 * u_max - 2 * Real.sqrt (u_max * Real.sqrt a) ≤
        (m₁ : ℝ) * (1 - 2 * a) + (m₁ : ℝ) * (Real.sqrt (u * Real.sqrt (2 * a)) - u) := by
  haveI : NeZero m₁ := ⟨by omega⟩
  haveI : NeZero n₁ := ⟨by omega⟩
  have hm₁3 : 3 ≤ m₁ := by omega
  have hn₁3 : 3 ≤ n₁ := by omega
  have hm₁_pos : (0 : ℝ) < m₁ := Nat.cast_pos.mpr (by omega)
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (by omega)
  have hmn_pos : (0 : ℝ) < (m₁ : ℝ) * (n₁ : ℝ) := mul_pos hm₁_pos hn₁_pos
  intro h₁ t₁ t₂ a u_max
  have h2a_lt_one : 2 * a < 1 := by
    have h1 : 2 * a ≤ (2 * t₁ / (m₁ : ℝ)) * (2 * t₂ / (n₁ : ℝ)) := by
      simp only [a]
      have : (2 * t₁ / (m₁ : ℝ)) * (2 * t₂ / (n₁ : ℝ)) = 4 * (t₁ * t₂) / ((m₁ : ℝ) * (n₁ : ℝ)) := by ring
      rw [this]
      have h4 : 2 * (2 * (M : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ))) = 4 * (M : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) := by ring
      rw [h4]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hmn_pos)
    have hlt1 := two_mul_oddCycleTheta_div_n_lt_one hm₁3
    have hlt2 := two_mul_oddCycleTheta_div_n_lt_one hn₁3
    have hpos1 : 0 < 2 * t₁ / (m₁ : ℝ) := by have := oddCycleTheta_pos hm₁3; positivity
    have hpos2 : 0 < 2 * t₂ / (n₁ : ℝ) := by have := oddCycleTheta_pos hn₁3; positivity
    nlinarith
  refine ⟨by linarith, ?_⟩
  obtain ⟨D, ⟨scode⟩⟩ := exists_symNormalizedAsymCode code
  have hH_pos : scode.H.PosSemidef := by
    have i0 : Fin M := ⟨0, scode.hM⟩
    rw [← scode.sum_eq i0]; exact posSemidef_sum Finset.univ _ (fun x _ => scode.pos i0 x)
  let W : ZMod m₁ × ZMod n₁ → Matrix (Fin D) (Fin D) ℂ := fun x => ∑ i : Fin M, scode.S i x
  let slice : ZMod m₁ → Finset (ZMod m₁ × ZMod n₁) := fun j =>
    Finset.univ.filter (fun x => x.1 = j ∧ (x.2 = 0 ∨ x.2 = 1))
  let pairClique : ZMod m₁ → Finset (ZMod m₁ × ZMod n₁) := fun j =>
    Finset.univ.filter (fun x => (x.1 = j ∨ x.1 = j + 1) ∧ (x.2 = 0 ∨ x.2 = 1))
  let B : ZMod m₁ → Matrix (Fin D) (Fin D) ℂ := fun j => ∑ x ∈ slice j, W x
  let BK : ZMod m₁ → Matrix (Fin D) (Fin D) ℂ := fun j => ∑ x ∈ pairClique j, W x
  have h01_m : (0 : ZMod m₁) ≠ 1 := by
    intro h; have := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at this; omega
  have h01_n : (0 : ZMod n₁) ≠ 1 := by
    intro h; have := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at this; omega
  have hBK_eq : ∀ j : ZMod m₁, BK j = B j + B (j + 1) := by
    intro j
    have hdisj : Disjoint (slice j) (slice (j + 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact h01_m (by linear_combination hx2.1 - hx1.1)
    have hunion : pairClique j = slice j ∪ slice (j + 1) := by
      ext x; simp only [pairClique, slice, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; tauto
    simp only [BK, B, hunion, Finset.sum_union hdisj]
  have hslack := lemma_slack_asym hm₁_odd hn₁_odd hm₁5 hlt scode hM_le
  have hK_eq : pairClique 0 = Finset.univ.filter (fun x : ZMod m₁ × ZMod n₁ =>
      (x.1 = 0 ∨ x.1 = 1) ∧ (x.2 = 0 ∨ x.2 = 1)) := by ext x; simp [pairClique]
  have hK0_eq : slice 0 = Finset.univ.filter (fun x : ZMod m₁ × ZMod n₁ =>
      x.1 = 0 ∧ (x.2 = 0 ∨ x.2 = 1)) := rfl
  rw [← hK_eq, ← hK0_eq] at hslack
  have hclique_A : ∀ (C : Finset (ZMod m₁ × ZMod n₁)),
      (∀ x ∈ C, ∀ y ∈ C, adjOrEq (strongProd (cycleGraph m₁) (cycleGraph n₁)) x y) →
      let A : Fin M → Matrix (Fin D) (Fin D) ℂ := fun i => ∑ x ∈ C, scode.S i x
      (∀ i, (A i).PosSemidef) ∧ (∀ i, (scode.H - A i).PosSemidef) ∧
      (∀ i j, i ≠ j → A i * A j = 0) ∧ (∑ i : Fin M, A i = ∑ x ∈ C, W x) := by
    intro C hC A
    refine ⟨fun i => posSemidef_sum C _ (fun x _ => scode.pos i x), fun i => ?_, fun i j hij => ?_, ?_⟩
    · have hdiff : scode.H - A i = ∑ x ∈ Finset.univ.filter (fun x => x ∉ C), scode.S i x := by
        rw [← scode.sum_eq i]
        have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod m₁ × ZMod n₁))
          (fun x => x ∈ C) (fun x => scode.S i x)).symm
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at hsp; rw [hsp]; simp only [A]; abel
      rw [hdiff]; exact posSemidef_sum _ _ (fun x _ => scode.pos i x)
    · simp only [A]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_eq_zero; intro x hx; apply Finset.sum_eq_zero; intro y hy
      exact scode.ortho i j x y hij (hC x hx y hy)
    · simp only [A, W]; exact Finset.sum_comm
  have hpair_clique : ∀ j : ZMod m₁, ∀ x ∈ pairClique j, ∀ y ∈ pairClique j,
      adjOrEq (strongProd (cycleGraph m₁) (cycleGraph n₁)) x y := by
    intro j x hx y hy
    simp only [pairClique, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · refine Or.inr ⟨hxy, ?_, ?_⟩
      · rcases hx.1 with hx0 | hx1 <;> rcases hy.1 with hy0 | hy1
        · exact Or.inl (hx0.trans hy0.symm)
        · exact Or.inr ⟨by rw [hx0, hy1]; intro h0; exact h01_m (by linear_combination h0),
                        Or.inr (by rw [hx0, hy1]; ring)⟩
        · exact Or.inr ⟨by rw [hx1, hy0]; intro h0; exact h01_m (by linear_combination -h0),
                        Or.inl (by rw [hx1, hy0]; ring)⟩
        · exact Or.inl (hx1.trans hy1.symm)
      · rcases hx.2 with hx0 | hx1 <;> rcases hy.2 with hy0 | hy1
        · exact Or.inl (hx0.trans hy0.symm)
        · exact Or.inr ⟨by rw [hx0, hy1]; exact h01_n, Or.inr (by rw [hx0, hy1]; ring)⟩
        · exact Or.inr ⟨by rw [hx1, hy0]; exact h01_n.symm, Or.inl (by rw [hx1, hy0]; ring)⟩
        · exact Or.inl (hx1.trans hy1.symm)
  have hslice_clique : ∀ j : ZMod m₁, ∀ x ∈ slice j, ∀ y ∈ slice j,
      adjOrEq (strongProd (cycleGraph m₁) (cycleGraph n₁)) x y := by
    intro j x hx y hy
    apply hpair_clique j
    · simp only [pairClique, slice, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨Or.inl hx.1, hx.2⟩
    · simp only [pairClique, slice, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨Or.inl hy.1, hy.2⟩
  have hpair_shift : ∀ j : ZMod m₁, pairClique j = (pairClique 0).image (fun x => x + (j, 0)) := by
    intro j; ext ⟨y1, y2⟩
    simp only [pairClique, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      zero_add, Prod.mk_add_mk, add_zero]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨(y1 - j, y2), ⟨?_, h2⟩, Prod.ext (sub_add_cancel y1 j) (add_zero y2)⟩
      rcases h1 with h1 | h1
      · exact Or.inl (by rw [h1]; ring)
      · exact Or.inr (by rw [h1]; ring)
    · rintro ⟨⟨x1, x2⟩, ⟨h1, h2⟩, heq⟩
      have heq1 := congrArg Prod.fst heq; have heq2 := congrArg Prod.snd heq
      dsimp at heq1 heq2; subst heq1; subst heq2
      refine ⟨?_, by simpa using h2⟩
      rcases h1 with rfl | rfl
      · exact Or.inl (by ring)
      · exact Or.inr (by ring)
  have hHBK_j : ∀ j : ZMod m₁, (scode.H * BK j).trace.re = 2 * a := by
    intro j
    have h1 : (scode.H * BK j).trace.re = (scode.H * BK 0).trace.re := by
      simp only [BK, hpair_shift j, Finset.sum_image (fun x _ y _ h => add_right_cancel h),
        Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl; intro x _; exact scode.trans_H_W x (j, 0)
    rw [h1, hslack.1]; simp only [a]; ring
  have hdBK_j : ∀ j : ZMod m₁, ((scode.H - BK j) * BK j).trace.re = ((scode.H - BK 0) * BK 0).trace.re := by
    intro j
    simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    have h1 : (scode.H * BK j).trace.re = (scode.H * BK 0).trace.re := by rw [hHBK_j j, hHBK_j 0]
    have h2 : (BK j * BK j).trace.re = (BK 0 * BK 0).trace.re := by
      simp only [BK, hpair_shift j, Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
      exact scode.trans_W_W x y (j, 0)
    linarith
  let u : ℝ := ((scode.H - BK 0) * BK 0).trace.re
  let b0 : ℝ := ((scode.H - B 0) * B 0).trace.re
  have hu_nn : 0 ≤ u := by
    obtain ⟨hAp, hAle, hAo, hAsum⟩ := hclique_A (pairClique 0) (hpair_clique 0)
    have h := dB_nonneg hAp hAle hAo; rwa [hAsum] at h
  have hb0_nn : 0 ≤ b0 := by
    obtain ⟨hAp, hAle, hAo, hAsum⟩ := hclique_A (slice 0) (hslice_clique 0)
    have h := dB_nonneg hAp hAle hAo; rwa [hAsum] at h
  have hu_max_eq : (2 : ℝ) / ((m₁ : ℝ) * (n₁ : ℝ)) *
      ((M : ℝ) * (1 - (M : ℝ) / (t₁ * t₂)) / (1 - h₁)) = u_max := by
    have h1mh : 1 - h₁ ≠ 0 := ne_of_gt (by have := oddCycleH_lt_one hm₁5; linarith)
    simp only [u_max]; field_simp [ne_of_gt hm₁_pos, ne_of_gt hn₁_pos, h1mh]
  have hu_le : u ≤ u_max := by rw [← hu_max_eq]; exact (le_max_left u b0).trans hslack.2.2
  have hb0_le : b0 ≤ u_max := by rw [← hu_max_eq]; exact (le_max_right u b0).trans hslack.2.2
  refine ⟨u, ⟨hu_nn, hu_le⟩, ?_⟩
  let Y : ZMod m₁ → Matrix (Fin D) (Fin D) ℂ := fun j =>
    scode.H * scode.H - scode.H * B j - B j * scode.H
  have htelescope : Y 0 = ∑ r : Fin m₁,
      ((((-1 : ℝ) ^ r.1 : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) • (Y (r.1 : ZMod m₁) + Y ((r.1 + 1 : ℕ) : ZMod m₁)))) := by
    have hsum2 : ∑ r : Fin m₁, ((((-1 : ℝ) ^ r.1 : ℝ) : ℂ) • (Y (r.1 : ZMod m₁) + Y ((r.1 + 1 : ℕ) : ZMod m₁))) =
        ((2 : ℝ) : ℂ) • Y 0 := by
      have hsplit : ∀ r : Fin m₁,
          ((((-1 : ℝ) ^ r.1 : ℝ) : ℂ) • (Y (r.1 : ZMod m₁) + Y ((r.1 + 1 : ℕ) : ZMod m₁))) =
          ((((-1 : ℝ) ^ r.1 : ℝ) : ℂ) • Y (r.1 : ZMod m₁)) -
          ((((-1 : ℝ) ^ (r.1 + 1) : ℝ) : ℂ) • Y ((r.1 + 1 : ℕ) : ZMod m₁)) := by
        intro r; rw [smul_add, pow_succ, mul_neg_one, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
      simp_rw [hsplit]
      rw [Fin.sum_univ_eq_sum_range (fun r => ((((-1 : ℝ) ^ r : ℝ) : ℂ) • Y (r : ZMod m₁)) -
          ((((-1 : ℝ) ^ (r + 1) : ℝ) : ℂ) • Y ((r + 1 : ℕ) : ZMod m₁)))]
      rw [Finset.sum_range_sub' (fun r => ((((-1 : ℝ) ^ r : ℝ) : ℂ) • Y (r : ZMod m₁))) m₁]
      have hneg1 : (-1 : ℝ) ^ m₁ = -1 := Odd.neg_one_pow hm₁_odd
      simp only [pow_zero, Nat.cast_zero, Complex.ofReal_one, one_smul, hneg1,
        Complex.ofReal_neg, neg_smul, ZMod.natCast_self, sub_neg_eq_add]
      rw [← two_smul ℂ (Y 0)]; simp
    simp_rw [smul_smul, mul_comm _ ((1 / 2 : ℝ) : ℂ), ← smul_smul, ← Finset.smul_sum, hsum2, smul_smul]
    norm_num
  have htri : traceNorm (Y 0) ≤
      ∑ r : Fin m₁, traceNorm (scode.H * scode.H - ((1 / 2 : ℝ) : ℂ) •
        (scode.H * BK (r.1 : ZMod m₁) + BK (r.1 : ZMod m₁) * scode.H)) := by
    rw [htelescope]
    refine (traceNorm_sum_le Finset.univ _).trans ?_
    apply Finset.sum_le_sum; intro r _
    rw [traceNorm_smul_real, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have havg_eq : ((1 / 2 : ℝ) : ℂ) • (Y (r.1 : ZMod m₁) + Y ((r.1 + 1 : ℕ) : ZMod m₁)) =
        scode.H * scode.H - ((1 / 2 : ℝ) : ℂ) •
          (scode.H * BK (r.1 : ZMod m₁) + BK (r.1 : ZMod m₁) * scode.H) := by
      have hbk : BK (r.1 : ZMod m₁) = B (r.1 : ZMod m₁) + B ((r.1 + 1 : ℕ) : ZMod m₁) := by
        simpa [Nat.cast_add] using hBK_eq (r.1 : ZMod m₁)
      simp only [Y, hbk, Matrix.mul_add, Matrix.add_mul]
      ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      push_cast; ring
    rw [havg_eq]
  have hY0_lower : 1 - 2 * u_max - 2 * Real.sqrt (u_max * Real.sqrt a) ≤ traceNorm (Y 0) := by
    obtain ⟨hAp, hAle, hAo, hAsum⟩ := hclique_A (slice 0) (hslice_clique 0)
    have hrb := lemma_indef_rb_norm hH_pos scode.trace_H2 hAp hAle hAo
    have hyl := lemma_indef_y_lower hH_pos scode.trace_H2 hAp
    dsimp only at hrb hyl
    rw [hAsum] at hrb hyl
    have hB0_hs : hsNorm (B 0) ≤ Real.sqrt a := by
      have hB0_pos : (B 0).PosSemidef := posSemidef_sum (slice 0) W (fun x _ =>
        posSemidef_sum Finset.univ _ (fun i _ => scode.pos i x))
      have hB0_sq : hsNorm (B 0) ^ 2 = a - b0 := by
        rw [hsNorm_sq_of_isHermitian hB0_pos.isHermitian]
        have h1 : b0 = (scode.H * B 0).trace.re - (B 0 * B 0).trace.re := by
          simp only [b0, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
        linarith [hslack.2.1, h1]
      exact Real.le_sqrt_of_sq_le (by linarith [hB0_sq, hb0_nn])
    have hrb_le : traceNorm ((scode.H - B 0) * B 0) ≤ Real.sqrt (u_max * Real.sqrt a) := by
      calc traceNorm ((scode.H - B 0) * B 0) ≤ Real.sqrt (b0 * hsNorm (B 0)) := hrb
        _ ≤ Real.sqrt (u_max * Real.sqrt a) :=
            Real.sqrt_le_sqrt (mul_le_mul hb0_le hB0_hs (hsNorm_nonneg _) (hb0_nn.trans hb0_le))
    linarith [hyl, hrb_le, hb0_le]
  have hterm_upper : ∀ j : ZMod m₁,
      traceNorm (scode.H * scode.H - ((1 / 2 : ℝ) : ℂ) • (scode.H * BK j + BK j * scode.H)) ≤
      (1 - 2 * a) + (Real.sqrt (u * Real.sqrt (2 * a)) - u) := by
    intro j
    obtain ⟨hAp, hAle, hAo, hAsum⟩ := hclique_A (pairClique j) (hpair_clique j)
    have hrb := lemma_indef_rb_norm hH_pos scode.trace_H2 hAp hAle hAo
    have havg := lemma_indef_avg_upper hH_pos scode.trace_H2 hAp
    dsimp only at hrb havg
    rw [hAsum] at hrb havg
    have hBK_hs : hsNorm (BK j) ≤ Real.sqrt (2 * a) := by
      have hBK_pos : (BK j).PosSemidef := posSemidef_sum (pairClique j) W (fun x _ =>
        posSemidef_sum Finset.univ _ (fun i _ => scode.pos i x))
      have hBK_sq : hsNorm (BK j) ^ 2 = 2 * a - u := by
        rw [hsNorm_sq_of_isHermitian hBK_pos.isHermitian]
        have h1 : ((scode.H - BK j) * BK j).trace.re = (scode.H * BK j).trace.re - (BK j * BK j).trace.re := by
          simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
        linarith [hHBK_j j, hdBK_j j, h1]
      exact Real.le_sqrt_of_sq_le (by linarith [hBK_sq, hu_nn])
    have hrb_le : traceNorm ((scode.H - BK j) * BK j) ≤ Real.sqrt (u * Real.sqrt (2 * a)) := by
      rw [hdBK_j j] at hrb
      exact hrb.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hBK_hs hu_nn))
    rw [hHBK_j j, hdBK_j j] at havg; linarith
  have hsum_upper : ∑ r : Fin m₁,
      traceNorm (scode.H * scode.H - ((1 / 2 : ℝ) : ℂ) •
        (scode.H * BK (r.1 : ZMod m₁) + BK (r.1 : ZMod m₁) * scode.H)) ≤
      (m₁ : ℝ) * (1 - 2 * a) + (m₁ : ℝ) * (Real.sqrt (u * Real.sqrt (2 * a)) - u) := by
    calc ∑ r : Fin m₁, traceNorm (scode.H * scode.H - ((1 / 2 : ℝ) : ℂ) •
            (scode.H * BK (r.1 : ZMod m₁) + BK (r.1 : ZMod m₁) * scode.H))
        ≤ ∑ _r : Fin m₁, ((1 - 2 * a) + (Real.sqrt (u * Real.sqrt (2 * a)) - u)) :=
          Finset.sum_le_sum (fun r _ => hterm_upper (r.1 : ZMod m₁))
      _ = (m₁ : ℝ) * (1 - 2 * a) + (m₁ : ℝ) * (Real.sqrt (u * Real.sqrt (2 * a)) - u) := by
          simp [mul_add]
  linarith

end InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles
