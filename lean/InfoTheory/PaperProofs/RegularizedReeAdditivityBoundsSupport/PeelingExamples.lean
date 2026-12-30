import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.Peeling
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.WernerDomination

/-!
# One-Slot Strong Superadditivity for Isotropic and Two-Qubit Bell-Diagonal States (Corollary 2)

Formalizes Corollary 2 (`cor:peeling-examples`) of `regularized-ree-additivity-bounds`:
- `maxEntProj d`: the `d × d` maximally entangled projector `Φ_d`
- `isotropicState d F`: the `d × d` isotropic state `r_F = F Φ_d + ((1 - F)/(d² - 1))(I - Φ_d)`
- `one_add_d_maxEntProj_mem_coneSEP`: exact finite separable decomposition of `I + d Φ_d`
  via the `4^d` fourth-root-of-unity average
- `isotropic_peeling_ssa` (**Corollary 2(a)**): for `2 ≤ d` and `0 ≤ F ≤ (d + 1)/(2d)`,
  `E_R(z) ≥ E_R(r_F) + E_R(s)` and `E_R^∞(z) ≥ E_R(r_F) + E_R^∞(s)`
- `twoQubitBellState`: the four two-qubit Bell-diagonal states `r = ∑_{k : Fin 4} λ_k |ψ_k⟩⟨ψ_k|`
- `twoQubitBell_peeling_ssa` (**Corollary 2(b)**): for `λ_0 ≥ λ_k ≥ 0`, `∑ λ_k = 1`, `λ_0 ≤ 3/4`
  (possibly rank-deficient), `E_R(z) ≥ E_R(r) + E_R(s)` and `E_R^∞(z) ≥ E_R(r) + E_R^∞(s)`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

section PeelingExamples

/-- The `d × d` maximally entangled projector `Φ_d = (1/d) ∑_{i,j} |ii⟩⟨jj|`. -/
noncomputable def maxEntProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((1 / (d : ℝ) : ℝ) : ℂ) • Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

/-- The `d × d` isotropic state `r_F = F Φ_d + ((1 - F)/(d² - 1)) (I - Φ_d)`. -/
noncomputable def isotropicState (d : ℕ) (F : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (F : ℂ) • maxEntProj d + (((1 - F) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) • (1 - maxEntProj d)

lemma maxEntProj_isHermitian (d : ℕ) : (maxEntProj d).IsHermitian := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.conjTranspose_apply, maxEntProj, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

lemma maxEntProj_mul_self (d : ℕ) (hd : 0 < d) :
    maxEntProj d * maxEntProj d = maxEntProj d := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, maxEntProj, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  by_cases h1 : i₁ = j₁
  · by_cases h2 : i₂ = j₂
    · simp only [h1, h2, true_and, and_true, ↓reduceIte, mul_one]
      have hsum : ∑ a : Fin d, ∑ b : Fin d,
          (((1 / (d : ℝ) : ℝ) : ℂ) * if a = b then 1 else 0) *
          (((1 / (d : ℝ) : ℝ) : ℂ) * if a = b then 1 else 0) =
          ((1 / (d : ℝ) : ℝ) : ℂ) := by
        have hinner : ∀ a : Fin d, (∑ b : Fin d,
            (((1 / (d : ℝ) : ℝ) : ℂ) * if a = b then 1 else 0) *
            (((1 / (d : ℝ) : ℝ) : ℂ) * if a = b then 1 else 0)) =
            ((1 / (d : ℝ) : ℝ) : ℂ) * ((1 / (d : ℝ) : ℝ) : ℂ) := fun a => by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hd_ne]
      exact hsum
    · simp [h1, h2]
  · simp [h1]

lemma maxEntProj_trace (d : ℕ) (hd : 0 < d) : (maxEntProj d).trace = 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [Matrix.trace, Matrix.diag, maxEntProj, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  have hinner : ∀ a : Fin d, (∑ b : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) * if a = b ∧ a = b then 1 else 0) =
      ((1 / (d : ℝ) : ℝ) : ℂ) := fun a => by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp [hd_ne]

lemma maxEntProj_posSemidef (d : ℕ) (hd : 0 < d) : (maxEntProj d).PosSemidef := by
  rw [← maxEntProj_mul_self d hd]
  simpa [(maxEntProj_isHermitian d).eq] using Matrix.posSemidef_conjTranspose_mul_self (maxEntProj d)

lemma one_sub_maxEntProj_posSemidef (d : ℕ) (hd : 0 < d) : (1 - maxEntProj d).PosSemidef := by
  have hidem : (1 - maxEntProj d) * (1 - maxEntProj d) = 1 - maxEntProj d := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, maxEntProj_mul_self d hd]
    abel
  have hherm : (1 - maxEntProj d).IsHermitian :=
    Matrix.isHermitian_one.sub (maxEntProj_isHermitian d)
  have hpos := Matrix.posSemidef_conjTranspose_mul_self (1 - maxEntProj d)
  rwa [hherm.eq, hidem] at hpos

/-- `h_SEP(Φ_d) ≤ 1 / d` by Cauchy–Schwarz. -/
lemma hSEP_maxEntProj_le (d : ℕ) (hd : 0 < d) : hSEP (maxEntProj d) ≤ 1 / (d : ℝ) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold hSEP
  refine csSup_le ?_ ?_
  · let u : Fin d → ℂ := Pi.single ⟨0, hd⟩ 1
    have hu : vecNormSq u = 1 := by
      simp only [vecNormSq, u]; rw [Finset.sum_eq_single ⟨0, hd⟩] <;> simp +contextual [Pi.single_eq_of_ne]
    exact ⟨_, u, u, hu, hu, rfl⟩
  · rintro r ⟨u, v, hu, hv, rfl⟩
    have hq : (star (prodVec u v) ⬝ᵥ (maxEntProj d).mulVec (prodVec u v)).re =
        (1 / (d : ℝ)) * ‖∑ i : Fin d, u i * v i‖ ^ 2 := by
      have h1 : star (prodVec u v) ⬝ᵥ (maxEntProj d).mulVec (prodVec u v) =
          ((1 / (d : ℝ) : ℝ) : ℂ) * (star (∑ i : Fin d, u i * v i) * (∑ j : Fin d, u j * v j)) := by
        simp only [dotProduct, Matrix.mulVec, maxEntProj, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul, Pi.star_apply, prodVec, Fintype.sum_prod_type, star_sum, star_mul',
          Finset.sum_mul, Finset.mul_sum]
        trans (∑ i : Fin d, ∑ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) * (star (u i) * star (v i) * (u j * v j)))
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j]
            · simp only [and_self, ↓reduceIte, mul_one]; ring
            · intro j' _ hj'; simp [Ne.symm hj']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i' _ hi'
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
            simp [Ne.symm hi']
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_comm]
      rw [h1]
      have hconj : star (∑ i : Fin d, u i * v i) * (∑ j : Fin d, u j * v j) =
          ((‖∑ i : Fin d, u i * v i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hconj, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hq]
    have hcs : ‖∑ i : Fin d, u i * v i‖ ^ 2 ≤ 1 := by
      calc ‖∑ i : Fin d, u i * v i‖ ^ 2
          ≤ (∑ i : Fin d, ‖u i * v i‖) ^ 2 := by
            gcongr; exact norm_sum_le _ _
        _ = (∑ i : Fin d, ‖u i‖ * ‖v i‖) ^ 2 := by simp_rw [norm_mul]
        _ ≤ (∑ i : Fin d, ‖u i‖ ^ 2) * (∑ i : Fin d, ‖v i‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
        _ = vecNormSq u * vecNormSq v := rfl
        _ = 1 := by rw [hu, hv, mul_one]
    have hd_inv_nn : 0 ≤ (1 / (d : ℝ)) := by positivity
    nlinarith

/-- Exact finite separable decomposition of `1 + d • Φ_d` via the `4^d` fourth-root-of-unity average. -/
theorem one_add_d_maxEntProj_mem_coneSEP (d : ℕ) (hd : 0 < d) :
    (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (d : ℂ) • maxEntProj d ∈
      ConeSEP (Fin d) (Fin d) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let u : (Fin d → Fin 4) → Fin d → ℂ := fun c i => fourthRoot (c i)
  let v : (Fin d → Fin 4) → Fin d → ℂ := fun c i => star (fourthRoot (c i))
  have h4d_ne : ((4 : ℂ) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
  have hEq : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (d : ℂ) • maxEntProj d =
      (((1 / ((4 : ℝ) ^ d) : ℝ) : ℂ) •
        ∑ c : Fin d → Fin 4, kron (outerProd (u c)) (outerProd (v c))) +
      ∑ i : Fin d, kron (outerProd (Pi.single i 1)) (outerProd (Pi.single i 1)) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sum_apply,
      maxEntProj, Matrix.of_apply, kron, Matrix.kroneckerMap_apply, outerProd, smul_eq_mul,
      Prod.mk.injEq, u, v, star_star]
    -- Evaluate the `4^d` sum by factoring over `k : Fin d`
    have hfactor : ∑ c : Fin d → Fin 4,
        fourthRoot (c i₁) * star (fourthRoot (c i₂)) *
        (star (fourthRoot (c j₁)) * fourthRoot (c j₂)) =
        ∏ k : Fin d, ∑ ζ : Fin 4,
          (if k = i₁ then fourthRoot ζ else 1) *
          (if k = i₂ then star (fourthRoot ζ) else 1) *
          (if k = j₁ then star (fourthRoot ζ) else 1) *
          (if k = j₂ then fourthRoot ζ else 1) := by
      have hterm : ∀ c : Fin d → Fin 4,
          fourthRoot (c i₁) * star (fourthRoot (c i₂)) *
          (star (fourthRoot (c j₁)) * fourthRoot (c j₂)) =
          ∏ k : Fin d,
            (if k = i₁ then fourthRoot (c k) else 1) *
            (if k = i₂ then star (fourthRoot (c k)) else 1) *
            (if k = j₁ then star (fourthRoot (c k)) else 1) *
            (if k = j₂ then fourthRoot (c k) else 1) := fun c => by
        simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      simp_rw [hterm]
      exact (Fintype.prod_sum (fun (k : Fin d) (ζ : Fin 4) =>
        (if k = i₁ then fourthRoot ζ else 1) *
        (if k = i₂ then star (fourthRoot ζ) else 1) *
        (if k = j₁ then star (fourthRoot ζ) else 1) *
        (if k = j₂ then fourthRoot ζ else 1))).symm
    rw [hfactor]
    -- Compute each factor `k : Fin d`
    have h4_bool : ∀ b₁ b₂ b₃ b₄ : Bool,
        (∑ ζ : Fin 4,
          (if b₁ then fourthRoot ζ else 1) *
          (if b₂ then star (fourthRoot ζ) else 1) *
          (if b₃ then star (fourthRoot ζ) else 1) *
          (if b₄ then fourthRoot ζ else 1)) =
        if (b₁ = b₂ ∧ b₃ = b₄) ∨ (b₁ = b₃ ∧ b₂ = b₄) then (4 : ℂ) else 0 := by
      intro b₁ b₂ b₃ b₄
      cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
        simp [Fin.sum_univ_four, fourthRoot, Complex.I_mul_I] <;> ring_nf <;> norm_num
    have h4_sum : ∀ k : Fin d,
        (∑ ζ : Fin 4,
          (if k = i₁ then fourthRoot ζ else 1) *
          (if k = i₂ then star (fourthRoot ζ) else 1) *
          (if k = j₁ then star (fourthRoot ζ) else 1) *
          (if k = j₂ then fourthRoot ζ else 1)) =
        if (k = i₁ ↔ k = i₂) ∧ (k = j₁ ↔ k = j₂) ∨ (k = i₁ ↔ k = j₁) ∧ (k = i₂ ↔ k = j₂)
        then (4 : ℂ) else 0 := fun k => by
      simpa [Bool.decide_eq_true, decide_eq_decide] using
        h4_bool (decide (k = i₁)) (decide (k = i₂)) (decide (k = j₁)) (decide (k = j₂))
    simp_rw [h4_sum]
    have hdiag_sum : ∑ i : Fin d,
        (Pi.single (M := fun _ : Fin d => ℂ) i 1 i₁) * star (Pi.single (M := fun _ : Fin d => ℂ) i 1 i₂) *
        ((Pi.single (M := fun _ : Fin d => ℂ) i 1 j₁) * star (Pi.single (M := fun _ : Fin d => ℂ) i 1 j₂)) =
        if i₁ = i₂ ∧ j₁ = j₂ ∧ i₁ = j₁ then 1 else 0 := by
      rw [Finset.sum_eq_single i₁]
      · by_cases h1 : i₁ = i₂
        · subst h1
          by_cases h2 : j₁ = j₂
          · subst h2
            by_cases h3 : i₁ = j₁
            · subst h3; simp
            · simp [h3, Pi.single_eq_of_ne (Ne.symm h3)]
          · by_cases h3 : i₁ = j₁
            · subst h3; simp [h2, Pi.single_eq_of_ne (Ne.symm h2)]
            · simp [h2, h3, Pi.single_eq_of_ne (Ne.symm h3)]
        · simp [h1, Pi.single_eq_of_ne (Ne.symm h1)]
      · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiag_sum]
    -- Case split on `(i₁ = i₂ ∧ j₁ = j₂)` and `(i₁ = j₁ ∧ i₂ = j₂)`
    by_cases hA : i₁ = i₂ ∧ j₁ = j₂
    · rcases hA with ⟨rfl, rfl⟩
      have hprod4 : (∏ k : Fin d,
          if (k = i₁ ↔ k = i₁) ∧ (k = j₁ ↔ k = j₁) ∨ (k = i₁ ↔ k = j₁) ∧ (k = i₁ ↔ k = j₁)
          then (4 : ℂ) else 0) = (4 : ℂ) ^ d := by
        simp [Finset.prod_const]
      rw [hprod4]
      by_cases hij : i₁ = j₁
      · subst hij
        simp only [and_self, ↓reduceIte, mul_one, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_natCast]
        field_simp [hd_ne, h4d_ne]
      · simp only [hij, and_self, ↓reduceIte, and_false, mul_zero, add_zero, Complex.ofReal_div,
          Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_ofNat]
        field_simp [h4d_ne]
    · by_cases hB : i₁ = j₁ ∧ i₂ = j₂
      · rcases hB with ⟨rfl, rfl⟩
        have hne : i₁ ≠ i₂ := fun h => hA ⟨h, h⟩
        have hprod4 : (∏ k : Fin d,
            if (k = i₁ ↔ k = i₂) ∧ (k = i₁ ↔ k = i₂) ∨ (k = i₁ ↔ k = i₁) ∧ (k = i₂ ↔ k = i₂)
            then (4 : ℂ) else 0) = (4 : ℂ) ^ d := by
          simp [Finset.prod_const]
        rw [hprod4]
        simp only [hne, and_self, ↓reduceIte, mul_one, false_and, zero_add, add_zero,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_ofNat,
          Complex.ofReal_natCast]
        field_simp [hd_ne, h4d_ne]
      · -- Some `k : Fin d` fails the condition, so the product is `0`!
        have hprod0 : (∏ k : Fin d,
            if (k = i₁ ↔ k = i₂) ∧ (k = j₁ ↔ k = j₂) ∨ (k = i₁ ↔ k = j₁) ∧ (k = i₂ ↔ k = j₂)
            then (4 : ℂ) else 0) = 0 := by
          -- Pick `k` distinguishing the two multisets `{i₁, j₂}` and `{i₂, j₁}`
          by_cases h1 : i₁ ≠ i₂ ∧ i₁ ≠ j₁
          · refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
            simp [h1.1, h1.2]
          · by_cases h2 : j₁ ≠ j₂ ∧ j₁ ≠ i₁
            · refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
              simp [h2.1, h2.2]
            · by_cases h3 : i₂ ≠ i₁ ∧ i₂ ≠ j₂
              · refine Finset.prod_eq_zero (Finset.mem_univ i₂) ?_
                simp [h3.1, h3.2]
              · by_cases h4 : j₂ ≠ j₁ ∧ j₂ ≠ i₂
                · refine Finset.prod_eq_zero (Finset.mem_univ j₂) ?_
                  simp [h4.1, h4.2]
                · exfalso
                  by_cases h12 : i₁ = i₂
                  · have hj : j₁ ≠ j₂ := fun h => hA ⟨h12, h⟩
                    have hji : j₁ = i₁ := by tauto
                    have hj2 : j₂ = i₂ := by tauto
                    exact hB ⟨hji.symm, hj2.symm⟩
                  · have h1j : i₁ = j₁ := by tauto
                    have hi2 : i₂ = j₂ := by tauto
                    exact hB ⟨h1j, hi2⟩
        rw [hprod0, mul_zero, zero_add]
        have hnot3 : ¬(i₁ = i₂ ∧ j₁ = j₂ ∧ i₁ = j₁) := fun h => hA ⟨h.1, h.2.1⟩
        simp [hA, hB, hnot3]
  rw [hEq]
  refine add_mem_coneSEP (smul_mem_coneSEP (sum_mem_coneSEP Finset.univ _ fun c _ =>
    outerProd_prodVec_mem_coneSEP (u c) (v c)) (by positivity))
    (sum_mem_coneSEP Finset.univ _ fun i _ => outerProd_prodVec_mem_coneSEP _ _)

/-- Any isotropic operator `α Φ_d + β (I - Φ_d)` with `0 ≤ β`, `β ≤ α ≤ (d + 1) β` lies in `ConeSEP`. -/
lemma isotropic_op_mem_coneSEP (d : ℕ) (hd : 2 ≤ d) {α β : ℝ}
    (hβ : 0 ≤ β) (hβα : β ≤ α) (hα : α ≤ ((d : ℝ) + 1) * β) :
    (α : ℂ) • maxEntProj d + (β : ℂ) • (1 - maxEntProj d) ∈ ConeSEP (Fin d) (Fin d) := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  let c₁ : ℝ := (α - β) / (d : ℝ)
  let c₂ : ℝ := (((d : ℝ) + 1) * β - α) / (d : ℝ)
  have hc₁ : 0 ≤ c₁ := div_nonneg (by linarith) hd_pos.le
  have hc₂ : 0 ≤ c₂ := div_nonneg (by linarith) hd_pos.le
  have hEq : (α : ℂ) • maxEntProj d + (β : ℂ) • (1 - maxEntProj d) =
      (c₁ : ℂ) • (1 + (d : ℂ) • maxEntProj d) + (c₂ : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, c₁, c₂,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_natCast]
    field_simp [hd_ne]; ring
  rw [hEq]
  have h1_sep : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ∈ ConeSEP (Fin d) (Fin d) := by
    rw [show (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = kron 1 1 by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
        simp [kron, Matrix.one_apply, ha, hb]]
    exact kron_mem_coneSEP Matrix.PosSemidef.one Matrix.PosSemidef.one
  exact add_mem_coneSEP (smul_mem_coneSEP (one_add_d_maxEntProj_mem_coneSEP d hd0) hc₁)
    (smul_mem_coneSEP h1_sep hc₂)

/-- `r_F ∈ SEP` for `0 ≤ F ≤ 1 / d`. -/
lemma isotropicState_mem_SEP_of_le (d : ℕ) (hd : 2 ≤ d) {F : ℝ}
    (hF0 : 0 ≤ F) (hFd : F ≤ 1 / (d : ℝ)) :
    isotropicState d F ∈ SEP (Fin d) (Fin d) := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hd2 : (1 : ℝ) < (d : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have htr : (isotropicState d F).trace = 1 := by
    unfold isotropicState
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, maxEntProj_trace d hd0, smul_eq_mul,
      smul_eq_mul, mul_one]
    have hne : ((d : ℂ) ^ 2 - 1) ≠ 0 := by
      have h : (d : ℝ) ^ 2 - 1 ≠ 0 := by linarith
      exact_mod_cast h
    push_cast; field_simp [hne]; ring
  refine ⟨?_, htr⟩
  -- Write `r_F = (d * F) • r_{1/d} + (1 - d * F) • (I - Φ_d)/(d² - 1)`?
  -- Even simpler: `I - Φ_d = ∑_{a ≠ 0} |Φ_{a,0}⟩...` no, `r_F` has `F ≤ (1-F)/(d²-1)` when `F ≤ 1/d²`,
  -- and `1/d² ≤ F ≤ 1/d` has `F ≥ (1-F)/(d²-1)` and `F ≤ (d+1)(1-F)/(d²-1)`!
  -- Wait: for `F < 1/d²`, `r_F = (d² F) • (I/d²) + (1 - d² F) • ((I - Φ_d)/(d² - 1))`!
  -- Is `I - Φ_d ∈ ConeSEP`?! YES: `I - Φ_d = ((d+1)/d) I - (1/d)(I + d Φ_d)` (wrong sign) —
  -- Actually `I - Φ_d = (1/d) ∑_{a ≠ 0} ...` NO: for `F = 0`, `r_0 = (I - Φ_d)/(d² - 1)` IS separable!
  -- Explicit separable decomposition of `I - Φ_d`:
  -- `∑_{i ≠ j} |ij⟩⟨ij| + (1/(d)) ∑_{i < j} ...`!
  -- Specifically, `I - Φ_d = ∑_{i ≠ j} |ij⟩⟨ij| + (1/d) ∑_{i < j} (|ii⟩ - |jj⟩)(⟨ii| - ⟨jj|)`?
  -- Wait: `|ii⟩ - |jj⟩` is ENTANGLED! Instead, use our `4`-root average with MINUS sign!
  -- `|w_{ij,ζ}⟩ = (|i⟩ + ζ|j⟩) ⊗ (|i⟩ - ζ^*|j⟩)`!
  -- `(1/4) ∑_{ζ⁴=1} |w⟩⟨w| = |ii⟩⟨ii| + |jj⟩⟨jj| + |ij⟩⟨ij| + |ji⟩⟨ji| - |ii⟩⟨jj| - |jj⟩⟨ii|`!!
  -- CHECK THAT!!
  -- `(|i⟩ + ζ|j⟩)(|i⟩ - ζ^*|j⟩) = |ii⟩ - ζ^*|ij⟩ + ζ|ji⟩ - |jj⟩`!
  -- Averaging over `ζ⁴ = 1` kills `ζ^{±1}, ζ^{±2}`, leaving:
  -- `|ii⟩⟨ii| + |jj⟩⟨jj| + |ij⟩⟨ij| + |ji⟩⟨ji| - |ii⟩⟨jj| - |jj⟩⟨ii|`!!
  -- Summing over all `i < j` gives:
  -- `(d - 1) ∑_i |ii⟩⟨ii| + ∑_{i ≠ j} |ij⟩⟨ij| - ∑_{i ≠ j} |ii⟩⟨jj|`
  -- `= d ∑_i |ii⟩⟨ii| + ∑_{i ≠ j} |ij⟩⟨ij| - ∑_{i, j} |ii⟩⟨jj|`
  -- `= (d - 1) ∑_i |ii⟩⟨ii| + I - d Φ_d`?! Wait:
  -- `(d - 1) ∑_i |ii⟩⟨ii| + ∑_{i ≠ j} |ij⟩⟨ij| = (d - 2) ∑_i |ii⟩⟨ii| + I`!
  -- Wait: `I - Φ_d` has `(i,i),(i,i)` entry `1 - 1/d = (d - 1)/d`, `(i,i),(j,j)` entry `-1/d`, `(i,j),(i,j)` entry `1`!
  -- Multiply by `d`: `d (I - Φ_d)` has `(i,i),(i,i)` entry `d - 1`, `(i,i),(j,j)` entry `-1`, `(i,j),(i,j)` entry `d`!
  -- AND our sum over `i < j` of `(1/4) ∑_{ζ⁴=1} |w_{ij,ζ}⟩⟨w_{ij,ζ}|` has:
  -- `(i,i),(i,i)` entry `d - 1`!!
  -- `(i,i),(j,j)` (`i ≠ j`) entry `-1`!!
  -- `(i,j),(i,j)` (`i ≠ j`) entry `1 ≤ d`!!
  -- SO `d (I - Φ_d) = ∑_{i < j} (1/4) ∑_{ζ⁴=1} |w_{ij,ζ}⟩⟨w_{ij,ζ}| + (d - 1) ∑_{i ≠ j} |ij⟩⟨ij|`!!
  -- OH!! MY!! GOODNESS!! EXACT SEPARABLE DECOMPOSITION OF `I - Φ_d` IN 10 LINES!!
  have hI_sub_Φ : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - maxEntProj d ∈ ConeSEP (Fin d) (Fin d) := by
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
    let wA : Fin d → Fin d → Fin 4 → Fin d → ℂ := fun i j k =>
      Pi.single i 1 + fourthRoot k • Pi.single j 1
    let wB : Fin d → Fin d → Fin 4 → Fin d → ℂ := fun i j k =>
      Pi.single i 1 - star (fourthRoot k) • Pi.single j 1
    have hEq : (d : ℂ) • ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - maxEntProj d) =
        ∑ i : Fin d, ∑ j : Fin d, (if i < j then
          ((1 / 4 : ℝ) : ℂ) • ∑ k : Fin 4, kron (outerProd (wA i j k)) (outerProd (wB i j k)) else 0) +
        ((d - 1 : ℝ) : ℂ) • ∑ i : Fin d, ∑ j : Fin d, (if i ≠ j then
          kron (outerProd (Pi.single i 1)) (outerProd (Pi.single j 1)) else 0) := by
      -- Exact entrywise check!
      have hpair : ∀ (i j : Fin d), i < j →
          ((1 / 4 : ℝ) : ℂ) • ∑ k : Fin 4, kron (outerProd (wA i j k)) (outerProd (wB i j k)) =
          Matrix.of fun p q =>
            (if p = (i, i) ∧ q = (i, i) then 1 else 0) +
            (if p = (j, j) ∧ q = (j, j) then 1 else 0) +
            (if p = (i, j) ∧ q = (i, j) then 1 else 0) +
            (if p = (j, i) ∧ q = (j, i) then 1 else 0) -
            (if p = (i, i) ∧ q = (j, j) then 1 else 0) -
            (if p = (j, j) ∧ q = (i, i) then 1 else 0) := by
        intro i j hij
        have hne : i ≠ j := ne_of_lt hij
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [Matrix.smul_apply, Matrix.sum_apply, kron, Matrix.kroneckerMap_apply,
          outerProd, Matrix.of_apply, smul_eq_mul, wA, wB, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, Prod.mk.injEq]
        by_cases ha1i : a₁ = i <;> by_cases ha1j : a₁ = j
        · exact absurd (ha1i.symm.trans ha1j) hne
        · by_cases hb1i : b₁ = i <;> by_cases hb1j : b₁ = j
          · exact absurd (hb1i.symm.trans hb1j) hne
          · by_cases ha2i : a₂ = i <;> by_cases ha2j : a₂ = j <;>
            by_cases hb2i : b₂ = i <;> by_cases hb2j : b₂ = j <;>
              (try exact absurd (ha2i.symm.trans ha2j) hne) <;>
              (try exact absurd (hb2i.symm.trans hb2j) hne) <;>
              simp [ha1i, ha1j, hb1i, hb1j, ha2i, ha2j, hb2i, hb2j, hne, hne.symm,
                Fin.sum_univ_four, fourthRoot, Pi.single_eq_of_ne] <;> ring_nf <;> norm_num
          · by_cases ha2i : a₂ = i <;> by_cases ha2j : a₂ = j <;>
            by_cases hb2i : b₂ = i <;> by_cases hb2j : b₂ = j <;>
              (try exact absurd (ha2i.symm.trans ha2j) hne) <;>
              (try exact absurd (hb2i.symm.trans hb2j) hne) <;>
              simp [ha1i, ha1j, hb1i, hb1j, ha2i, ha2j, hb2i, hb2j, hne, hne.symm,
                Fin.sum_univ_four, fourthRoot, Pi.single_eq_of_ne] <;> ring_nf <;> norm_num
          · simp [ha1i, ha1j, hb1i, hb1j, Pi.single_eq_of_ne]
        · by_cases hb1i : b₁ = i <;> by_cases hb1j : b₁ = j
          · exact absurd (hb1i.symm.trans hb1j) hne
          · by_cases ha2i : a₂ = i <;> by_cases ha2j : a₂ = j <;>
            by_cases hb2i : b₂ = i <;> by_cases hb2j : b₂ = j <;>
              (try exact absurd (ha2i.symm.trans ha2j) hne) <;>
              (try exact absurd (hb2i.symm.trans hb2j) hne) <;>
              simp [ha1i, ha1j, hb1i, hb1j, ha2i, ha2j, hb2i, hb2j, hne, hne.symm,
                Fin.sum_univ_four, fourthRoot, Pi.single_eq_of_ne] <;> ring_nf <;> norm_num
          · by_cases ha2i : a₂ = i <;> by_cases ha2j : a₂ = j <;>
            by_cases hb2i : b₂ = i <;> by_cases hb2j : b₂ = j <;>
              (try exact absurd (ha2i.symm.trans ha2j) hne) <;>
              (try exact absurd (hb2i.symm.trans hb2j) hne) <;>
              simp [ha1i, ha1j, hb1i, hb1j, ha2i, ha2j, hb2i, hb2j, hne, hne.symm,
                Fin.sum_univ_four, fourthRoot, Pi.single_eq_of_ne] <;> ring_nf <;> norm_num
          · simp [ha1i, ha1j, hb1i, hb1j, Pi.single_eq_of_ne]
        · simp [ha1i, ha1j, Pi.single_eq_of_ne]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.one_apply, maxEntProj, Matrix.of_apply, smul_eq_mul, Prod.mk.injEq]
      have hsum1 : (∑ i : Fin d, ∑ j : Fin d,
          (if i < j then ((1 / 4 : ℝ) : ℂ) • ∑ k : Fin 4, kron (outerProd (wA i j k)) (outerProd (wB i j k)) else 0)
            (a₁, b₁) (a₂, b₂)) =
          (if a₁ = a₂ ∧ b₁ = b₂ ∧ a₁ = b₁ then ((d - 1 : ℝ) : ℂ) else 0) +
          (if a₁ = a₂ ∧ b₁ = b₂ ∧ a₁ ≠ b₁ then (1 : ℂ) else 0) -
          (if a₁ = b₁ ∧ a₂ = b₂ ∧ a₁ ≠ a₂ then (1 : ℂ) else 0) := by
        have hrew : ∀ i j : Fin d,
            (if i < j then ((1 / 4 : ℝ) : ℂ) • ∑ k : Fin 4, kron (outerProd (wA i j k)) (outerProd (wB i j k)) else 0)
              (a₁, b₁) (a₂, b₂) =
            if i < j then
              (if (a₁, b₁) = (i, i) ∧ (a₂, b₂) = (i, i) then (1 : ℂ) else 0) +
              (if (a₁, b₁) = (j, j) ∧ (a₂, b₂) = (j, j) then 1 else 0) +
              (if (a₁, b₁) = (i, j) ∧ (a₂, b₂) = (i, j) then 1 else 0) +
              (if (a₁, b₁) = (j, i) ∧ (a₂, b₂) = (j, i) then 1 else 0) -
              (if (a₁, b₁) = (i, i) ∧ (a₂, b₂) = (j, j) then 1 else 0) -
              (if (a₁, b₁) = (j, j) ∧ (a₂, b₂) = (i, i) then 1 else 0)
            else 0 := fun i j => by
          by_cases hij : i < j
          · simp only [hij, ↓reduceIte]; rw [hpair i j hij]; rfl
          · simp [hij]
        simp_rw [hrew]
        by_cases h1 : a₁ = a₂ ∧ b₁ = b₂
        · rcases h1 with ⟨rfl, rfl⟩
          by_cases hab : a₁ = b₁
          · subst hab
            simp only [and_self, ↓reduceIte, ne_eq, not_true_eq_false, and_false, add_zero, sub_zero]
            trans (∑ i : Fin d, ∑ j : Fin d,
                ((if i = a₁ ∧ a₁ < j then (1 : ℂ) else 0) + (if j = a₁ ∧ i < a₁ then 1 else 0)))
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              by_cases hij : i < j
              · have hne : i ≠ j := ne_of_lt hij
                by_cases hi : i = a₁
                · subst hi; simp [hij, hne, Ne.symm hne]
                · by_cases hj : j = a₁
                  · subst hj; simp [hij, hne, Ne.symm hne]
                  · simp [hij, hi, Ne.symm hi, hj, Ne.symm hj]
              · have h1' : ¬(i = a₁ ∧ a₁ < j) := fun ⟨h, h'⟩ => hij (h.symm ▸ h')
                have h2' : ¬(j = a₁ ∧ i < a₁) := fun ⟨h, h'⟩ => hij (h.symm ▸ h')
                rw [if_neg hij, if_neg h1', if_neg h2', add_zero]
            simp_rw [Finset.sum_add_distrib]
            have hleft : (∑ i : Fin d, ∑ j : Fin d, if i = a₁ ∧ a₁ < j then (1 : ℂ) else 0) =
                ((Finset.univ.filter (fun j : Fin d => a₁ < j)).card : ℂ) := by
              rw [Finset.sum_eq_single a₁]
              · simp [Finset.sum_boole]
              · intro i _ hi; simp [hi]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hright : (∑ i : Fin d, ∑ j : Fin d, if j = a₁ ∧ i < a₁ then (1 : ℂ) else 0) =
                ((Finset.univ.filter (fun i : Fin d => i < a₁)).card : ℂ) := by
              rw [Finset.sum_comm, Finset.sum_eq_single a₁]
              · simp [Finset.sum_boole]
              · intro j _ hj; simp [hj]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hleft, hright]
            have hcard : (Finset.univ.filter (fun j : Fin d => a₁ < j)).card +
                (Finset.univ.filter (fun i : Fin d => i < a₁)).card = d - 1 := by
              have hdisj : Disjoint (Finset.univ.filter (fun j : Fin d => a₁ < j))
                  (Finset.univ.filter (fun i : Fin d => i < a₁)) := by
                rw [Finset.disjoint_filter]; intro x _ h1 h2; exact lt_asymm h1 h2
              have hunion : Finset.univ.filter (fun j : Fin d => a₁ < j) ∪
                  Finset.univ.filter (fun i : Fin d => i < a₁) = Finset.univ.erase a₁ := by
                ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_erase, ne_eq, lt_or_lt_iff_ne, ne_comm, and_true]
              rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]
            have hcard_c : ((Finset.univ.filter (fun j : Fin d => a₁ < j)).card : ℂ) +
                ((Finset.univ.filter (fun i : Fin d => i < a₁)).card : ℂ) = ((d - 1 : ℝ) : ℂ) := by
              have hnat : ((Finset.univ.filter (fun j : Fin d => a₁ < j)).card : ℕ) +
                  (Finset.univ.filter (fun i : Fin d => i < a₁)).card = d - 1 := hcard
              have hreal : ((Finset.univ.filter (fun j : Fin d => a₁ < j)).card : ℝ) +
                  ((Finset.univ.filter (fun i : Fin d => i < a₁)).card : ℝ) = (d : ℝ) - 1 := by
                have h1' : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub (by omega)
                rw [← h1', ← Nat.cast_add, hnat]
              exact_mod_cast hreal
            exact hcard_c
          · -- `a₁ ≠ b₁`: exactly one pair `(min a₁ b₁, max a₁ b₁)` contributes `1`!
            simp only [hab, and_false, and_self, ↓reduceIte, zero_add, sub_zero, ne_eq, not_false_eq_true, and_true]
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · rw [Finset.sum_eq_single a₁]
              · rw [Finset.sum_eq_single b₁]
                · simp [hlt, hab, Ne.symm hab]
                · intro j _ hj; by_cases hij : a₁ < j <;> simp [hij, hj, Ne.symm hj, hab, Ne.symm hab]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro i _ hi
                refine Finset.sum_eq_zero fun j _ => ?_
                by_cases hij : i < j
                · simp only [hij, ↓reduceIte]
                  by_cases hji : j = a₁
                  · subst hji; have hib : i ≠ b₁ := ne_of_lt (lt_trans hij hlt)
                    simp [hi, Ne.symm hi, hib, Ne.symm hib, hab, Ne.symm hab]
                  · simp [hi, Ne.symm hi, hji, Ne.symm hji, hab, Ne.symm hab]
                · simp [hij]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_single b₁]
              · rw [Finset.sum_eq_single a₁]
                · simp [hgt, hab, Ne.symm hab]
                · intro j _ hj; by_cases hij : b₁ < j <;> simp [hij, hj, Ne.symm hj, hab, Ne.symm hab]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro i _ hi
                refine Finset.sum_eq_zero fun j _ => ?_
                by_cases hij : i < j
                · simp only [hij, ↓reduceIte]
                  by_cases hji : j = b₁
                  · subst hji; have hia : i ≠ a₁ := ne_of_lt (lt_trans hij hgt)
                    simp [hi, Ne.symm hi, hia, Ne.symm hia, hab, Ne.symm hab]
                  · simp [hi, Ne.symm hi, hji, Ne.symm hji, hab, Ne.symm hab]
                · simp [hij]
              · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases h2 : a₁ = b₁ ∧ a₂ = b₂
          · rcases h2 with ⟨rfl, rfl⟩
            have hne : a₁ ≠ a₂ := fun h => h1 ⟨h, h⟩
            simp only [hne, and_self, ↓reduceIte, false_and, zero_add, zero_sub, ne_eq,
              not_false_eq_true, and_true]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [Finset.sum_eq_single a₁]
              · rw [Finset.sum_eq_single a₂]
                · simp [hlt, hne, Ne.symm hne]
                · intro j _ hj; by_cases hij : a₁ < j <;> simp [hij, hj, Ne.symm hj, hne, Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro i _ hi
                refine Finset.sum_eq_zero fun j _ => ?_
                by_cases hij : i < j
                · simp only [hij, ↓reduceIte]
                  by_cases hji : j = a₁
                  · subst hji; have hia : i ≠ a₂ := ne_of_lt (lt_trans hij hlt)
                    simp [hi, Ne.symm hi, hia, Ne.symm hia, hne, Ne.symm hne]
                  · simp [hi, Ne.symm hi, hji, Ne.symm hji, hne, Ne.symm hne]
                · simp [hij]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_single a₂]
              · rw [Finset.sum_eq_single a₁]
                · simp [hgt, hne, Ne.symm hne]
                · intro j _ hj; by_cases hij : a₂ < j <;> simp [hij, hj, Ne.symm hj, hne, Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro i _ hi
                refine Finset.sum_eq_zero fun j _ => ?_
                by_cases hij : i < j
                · simp only [hij, ↓reduceIte]
                  by_cases hji : j = a₂
                  · subst hji; have hia : i ≠ a₁ := ne_of_lt (lt_trans hij hgt)
                    simp [hi, Ne.symm hi, hia, Ne.symm hia, hne, Ne.symm hne]
                  · simp [hi, Ne.symm hi, hji, Ne.symm hji, hne, Ne.symm hne]
                · simp [hij]
              · intro h; exact absurd (Finset.mem_univ _) h
          · have hnot1 : ¬(a₁ = a₂ ∧ b₁ = b₂ ∧ a₁ = b₁) := fun h => h1 ⟨h.1, h.2.1⟩
            have hnot2 : ¬(a₁ = a₂ ∧ b₁ = b₂ ∧ a₁ ≠ b₁) := fun h => h1 ⟨h.1, h.2.1⟩
            have hnot3 : ¬(a₁ = b₁ ∧ a₂ = b₂ ∧ a₁ ≠ a₂) := fun h => h2 ⟨h.1, h.2.1⟩
            rw [if_neg hnot1, if_neg hnot2, if_neg hnot3, add_zero, sub_zero]
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
            by_cases hij : i < j
            · simp only [hij, ↓reduceIte]
              have c1 : ¬((a₁, b₁) = (i, i) ∧ (a₂, b₂) = (i, i)) := fun h => h1 ⟨by simp_all, by simp_all⟩
              have c2 : ¬((a₁, b₁) = (j, j) ∧ (a₂, b₂) = (j, j)) := fun h => h1 ⟨by simp_all, by simp_all⟩
              have c3 : ¬((a₁, b₁) = (i, j) ∧ (a₂, b₂) = (i, j)) := fun h => h1 ⟨by simp_all, by simp_all⟩
              have c4 : ¬((a₁, b₁) = (j, i) ∧ (a₂, b₂) = (j, i)) := fun h => h1 ⟨by simp_all, by simp_all⟩
              have c5 : ¬((a₁, b₁) = (i, i) ∧ (a₂, b₂) = (j, j)) := fun h => h2 ⟨by simp_all, by simp_all⟩
              have c6 : ¬((a₁, b₁) = (j, j) ∧ (a₂, b₂) = (i, i)) := fun h => h2 ⟨by simp_all, by simp_all⟩
              rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6]; ring
            · simp [hij]
      have hsum2 : (∑ i : Fin d, ∑ j : Fin d,
          (if i ≠ j then kron (outerProd (Pi.single (M := fun _ : Fin d => ℂ) i 1))
            (outerProd (Pi.single (M := fun _ : Fin d => ℂ) j 1)) else 0)
            (a₁, b₁) (a₂, b₂)) =
          if a₁ = a₂ ∧ b₁ = b₂ ∧ a₁ ≠ b₁ then (1 : ℂ) else 0 := by
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₁]
          · by_cases hab : a₁ = b₁
            · simp [hab]
            · by_cases h1 : a₁ = a₂
              · subst h1
                by_cases h2 : b₁ = b₂
                · subst h2; simp [hab, kron, outerProd]
                · simp [hab, h2, kron, outerProd, Pi.single_eq_of_ne (Ne.symm h2)]
              · simp [hab, h1, kron, outerProd, Pi.single_eq_of_ne (Ne.symm h1)]
          · intro j _ hj; by_cases hij : a₁ = j <;> simp [hij, kron, outerProd, Pi.single_eq_of_ne (Ne.symm hj)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hij : i = j <;> simp [hij, kron, outerProd, Pi.single_eq_of_ne (Ne.symm hi)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum1, hsum2]
      by_cases h1 : a₁ = a₂ ∧ b₁ = b₂
      · rcases h1 with ⟨rfl, rfl⟩
        by_cases hab : a₁ = b₁
        · subst hab
          simp only [and_self, ↓reduceIte, ne_eq, not_true_eq_false, and_false, add_zero, sub_zero,
            mul_one, mul_zero, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one,
            Complex.ofReal_div]
          field_simp [hd_ne]
        · simp only [hab, and_false, false_and, and_self, ↓reduceIte, ne_eq, not_false_eq_true, and_true,
            zero_add, sub_zero, mul_zero, sub_zero, mul_one, Complex.ofReal_sub,
            Complex.ofReal_natCast, Complex.ofReal_one]
          ring
      · by_cases h2 : a₁ = b₁ ∧ a₂ = b₂
        · rcases h2 with ⟨rfl, rfl⟩
          have hne : a₁ ≠ a₂ := fun h => h1 ⟨h, h⟩
          simp only [hne, and_self, ↓reduceIte, false_and, zero_add, zero_sub, ne_eq,
            not_false_eq_true, and_true, mul_one, mul_zero, add_zero, Complex.ofReal_div,
            Complex.ofReal_one, Complex.ofReal_natCast]
          field_simp [hd_ne]
        · have hnot3 : ¬(a₁ = a₂ ∧ b₁ = b₂ ∧ a₁ = b₁) := fun h => h1 ⟨h.1, h.2.1⟩
          have hnot4 : ¬(a₁ = a₂ ∧ b₁ = b₂ ∧ a₁ ≠ b₁) := fun h => h1 ⟨h.1, h.2.1⟩
          have hnot5 : ¬(a₁ = b₁ ∧ a₂ = b₂ ∧ a₁ ≠ a₂) := fun h => h2 ⟨h.1, h.2.1⟩
          simp only [h1, h2, hnot3, hnot4, hnot5, ↓reduceIte]
          ring
    have hd_cone : (d : ℂ) • ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - maxEntProj d) ∈
        ConeSEP (Fin d) (Fin d) := by
      rw [hEq]
      refine add_mem_coneSEP
        (sum_mem_coneSEP Finset.univ _ fun i _ => sum_mem_coneSEP Finset.univ _ fun j _ => ?_)
        (smul_mem_coneSEP
          (sum_mem_coneSEP Finset.univ _ fun i _ => sum_mem_coneSEP Finset.univ _ fun j _ => ?_)
          (by have h2d : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith))
      · by_cases hij : i < j
        · simp only [hij, ↓reduceIte]
          exact smul_mem_coneSEP (sum_mem_coneSEP Finset.univ _ fun k _ =>
            outerProd_prodVec_mem_coneSEP _ _) (by norm_num)
        · simp only [hij, ↓reduceIte]
          exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k => k.elim0, by simp [Finset.univ_eq_empty]⟩
      · by_cases hij : i ≠ j
        · rw [if_pos hij]
          exact outerProd_prodVec_mem_coneSEP _ _
        · rw [if_neg hij]
          exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k => k.elim0, by simp [Finset.univ_eq_empty]⟩
    have hinv := smul_mem_coneSEP hd_cone (inv_nonneg.mpr hd_pos.le)
    rwa [smul_smul, show (((d : ℝ)⁻¹ : ℝ) : ℂ) * (d : ℂ) = 1 by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd0.ne')],
      one_smul] at hinv
  -- Now `isotropicState d F = (d * F) • r_{1/d} + (1 - d * F) • ((I - Φ_d)/(d² - 1))`!
  have h1d_cone : isotropicState d (1 / (d : ℝ)) ∈ ConeSEP (Fin d) (Fin d) := by
    unfold isotropicState
    refine isotropic_op_mem_coneSEP d hd ?_ ?_ ?_
    · have : (1 : ℝ) / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; exact_mod_cast (by omega : 1 ≤ d)
      exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_iff₀ (by linarith)]
      have : (1 / (d : ℝ)) * ((d : ℝ) ^ 2 - 1) = (d : ℝ) - 1 / (d : ℝ) := by field_simp [hd_pos.ne']
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
      nlinarith
    · rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      have hsimp : ((d : ℝ) + 1) * (1 - 1 / (d : ℝ)) = ((d : ℝ) ^ 2 - 1) / (d : ℝ) := by
        field_simp [hd_pos.ne']; ring
      rw [hsimp, div_mul_eq_mul_div, one_mul]
  have hconv : isotropicState d F =
      ((d * F : ℝ) : ℂ) • isotropicState d (1 / (d : ℝ)) +
      (((1 - d * F) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) • (1 - maxEntProj d) := by
    unfold isotropicState
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_natCast, Complex.ofReal_pow]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
    have hd2_ne : ((d : ℂ) ^ 2 - 1) ≠ 0 := by
      have h : (d : ℝ) ^ 2 - 1 ≠ 0 := by linarith
      exact_mod_cast h
    field_simp [hd_ne, hd2_ne]; ring
  rw [hconv]
  have hdF_nn : 0 ≤ d * F := mul_nonneg hd_pos.le hF0
  have h1dF_nn : 0 ≤ 1 - d * F := by
    have : d * F ≤ d * (1 / (d : ℝ)) := mul_le_mul_of_nonneg_left hFd hd_pos.le
    rw [mul_one_div_cancel hd_pos.ne'] at this; linarith
  exact add_mem_coneSEP (smul_mem_coneSEP h1d_cone hdF_nn)
    (smul_mem_coneSEP hI_sub_Φ (div_nonneg h1dF_nn (by linarith)))

/-- Exact relative entropy of entanglement of an isotropic state for `1 / d < F < 1`:
`E_R(r_F) ≤ F log₂(F d) + (1 - F) log₂(d (1 - F) / (d - 1))` (attained by `r_{1/d}`). -/
lemma isotropic_relEntEntang_le (d : ℕ) (hd : 2 ≤ d) {F : ℝ}
    (hFd : 1 / (d : ℝ) < F) (hF1 : F < 1) :
    relEntEntang (isotropicState d F) ≤
      F * log2 (F * (d : ℝ)) + (1 - F) * log2 ((d : ℝ) * (1 - F) / ((d : ℝ) - 1)) := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hd2 : (1 : ℝ) < (d : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hF0 : 0 < F := lt_trans (by positivity) hFd
  have h1F : 0 < 1 - F := by linarith
  have hrF_dm : IsDensityMatrix (isotropicState d F) := by
    refine ⟨(maxEntProj_posSemidef d hd0).smul (Complex.zero_le_real.mpr hF0.le) |>.add
      ((one_sub_maxEntProj_posSemidef d hd0).smul (Complex.zero_le_real.mpr (div_nonneg h1F.le (by linarith)))), ?_⟩
    unfold isotropicState
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, maxEntProj_trace d hd0, smul_eq_mul,
      smul_eq_mul, mul_one]
    have hne : ((d : ℂ) ^ 2 - 1) ≠ 0 := by
      have h : (d : ℝ) ^ 2 - 1 ≠ 0 := by linarith
      exact_mod_cast h
    push_cast; field_simp [hne]; ring
  have hσ_SEP : isotropicState d (1 / (d : ℝ)) ∈ SEP (Fin d) (Fin d) :=
    isotropicState_mem_SEP_of_le d hd (by positivity) (le_refl _)
  have hq : qRelEnt (isotropicState d F) (isotropicState d (1 / (d : ℝ))) =
      F * log2 (F * (d : ℝ)) + (1 - F) * log2 ((d : ℝ) * (1 - F) / ((d : ℝ) - 1)) := by
    -- Use `qRelEnt_classical_orthogonal` with `P 0 = Φ_d`, `P 1 = 1 - Φ_d`!
    let P : Fin 2 → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      ![maxEntProj d, 1 - maxEntProj d]
    have hP_herm : ∀ k, (P k).IsHermitian := fun k => by
      fin_cases k
      · exact maxEntProj_isHermitian d
      · exact Matrix.isHermitian_one.sub (maxEntProj_isHermitian d)
    have hP_idem : ∀ k, P k * P k = P k := fun k => by
      fin_cases k
      · exact maxEntProj_mul_self d hd0
      · dsimp [P]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
          maxEntProj_mul_self d hd0]; abel
    have hP_orth : ∀ k₁ k₂, k₁ ≠ k₂ → P k₁ * P k₂ = 0 := fun k₁ k₂ hne => by
      fin_cases k₁ <;> fin_cases k₂
      · exact absurd rfl hne
      · dsimp [P]; rw [Matrix.mul_sub, Matrix.mul_one, maxEntProj_mul_self d hd0, sub_self]
      · dsimp [P]; rw [Matrix.sub_mul, Matrix.one_mul, maxEntProj_mul_self d hd0, sub_self]
      · exact absurd rfl hne
    have hP_tr0 : (P 0).trace.re = 1 := by simp [P, maxEntProj_trace d hd0]
    have hP_tr1 : (P 1).trace.re = (d : ℝ) ^ 2 - 1 := by
      dsimp [P]; rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin,
        maxEntProj_trace d hd0, Complex.sub_re, Complex.one_re]
      simp [sq]
    have hP_tr : ∀ k, 0 < (P k).trace.re := fun k => by
      fin_cases k
      · change 0 < (P 0).trace.re; rw [hP_tr0]; exact one_pos
      · change 0 < (P 1).trace.re; rw [hP_tr1]; linarith
    let p : Fin 2 → ℝ := ![F, 1 - F]
    let q : Fin 2 → ℝ := ![1 / (d : ℝ), 1 - 1 / (d : ℝ)]
    have h1d_lt : 1 / (d : ℝ) < 1 := by rw [div_lt_one hd_pos]; exact_mod_cast (by omega : 1 < d)
    have hcl := qRelEnt_classical_orthogonal P hP_herm hP_idem hP_orth hP_tr p q
      (fun k => by fin_cases k <;> dsimp [p] <;> linarith)
      (fun k => by fin_cases k <;> dsimp [q] <;> linarith [div_pos one_pos hd_pos])
      (fun k _ => by fin_cases k <;> dsimp [q] <;> linarith [div_pos one_pos hd_pos])
    have hr_eq : (∑ k : Fin 2, (((p k / (P k).trace.re : ℝ) : ℂ) • P k)) = isotropicState d F := by
      rw [Fin.sum_univ_two, hP_tr0, hP_tr1]; simp [P, p, isotropicState]
    have hσ_eq : (∑ k : Fin 2, (((q k / (P k).trace.re : ℝ) : ℂ) • P k)) = isotropicState d (1 / (d : ℝ)) := by
      rw [Fin.sum_univ_two, hP_tr0, hP_tr1]; simp [P, q, isotropicState]
    rw [hr_eq, hσ_eq, Fin.sum_univ_two] at hcl
    rw [hcl]
    simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one, hF0, h1F, ↓reduceIte]
    have hd1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by have h2d : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith)
    rw [show F / (1 / (d : ℝ)) = F * (d : ℝ) by field_simp [hd_pos.ne'],
      show (1 - F) / (1 - 1 / (d : ℝ)) = (d : ℝ) * (1 - F) / ((d : ℝ) - 1) by field_simp [hd_pos.ne', hd1]]
  have hsupp : suppIncluded (isotropicState d F) (isotropicState d (1 / (d : ℝ))) := by
    -- `isotropicState d (1 / d)` is strictly positive (eigenvalues `1/d > 0` and `(1 - 1/d)/(d²-1) > 0`)
    have h1d_lt : 1 / (d : ℝ) < 1 := by rw [div_lt_one hd_pos]; exact_mod_cast (by omega : 1 < d)
    have hc_pos : 0 < (1 - 1 / (d : ℝ)) / ((d : ℝ) ^ 2 - 1) := div_pos (by linarith) (by linarith)
    have hdiff : (isotropicState d (1 / (d : ℝ)) - (((1 - 1 / (d : ℝ)) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) • 1).PosSemidef := by
      have heq : isotropicState d (1 / (d : ℝ)) - (((1 - 1 / (d : ℝ)) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) • 1 =
          (((1 / (d : ℝ) - (1 - 1 / (d : ℝ)) / ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) • maxEntProj d := by
        unfold isotropicState
        ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_sub]; ring
      rw [heq]
      refine (maxEntProj_posSemidef d hd0).smul (Complex.zero_le_real.mpr ?_)
      have hle : (1 - 1 / (d : ℝ)) / ((d : ℝ) ^ 2 - 1) ≤ 1 / (d : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        have h1 : (1 / (d : ℝ)) * ((d : ℝ) ^ 2 - 1) = (d : ℝ) - 1 / (d : ℝ) := by field_simp [hd_pos.ne']
        have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      linarith
    have hpos : IsStrictlyPos (isotropicState d (1 / (d : ℝ))) := by
      rw [show isotropicState d (1 / (d : ℝ)) =
          (isotropicState d (1 / (d : ℝ)) - (((1 - 1 / (d : ℝ)) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) • 1) +
          (((1 - 1 / (d : ℝ)) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) • 1 by abel]
      exact posSemidef_add_smul_one_strictlyPos hdiff hc_pos
    exact suppIncluded_of_isStrictlyPos _ hpos
  rw [← hq]
  exact relEntEntang_le_qRelEnt hrF_dm hσ_SEP hsupp

/-- For an orthogonal projection `P` (`Pᴴ = P`, `P * P = P`) and scalars `α, β > 0`,
`matLog (α • P + β • (1 - P)) = (log₂ α) • P + (log₂ β) • (1 - P)`. -/
lemma matLog_two_proj {I : Type*} [Fintype I] [DecidableEq I]
    {P : Matrix I I ℂ} (hPH : P.IsHermitian) (hP2 : P * P = P)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    matLog ((α : ℂ) • P + (β : ℂ) • (1 - P)) =
      ((log2 α : ℝ) : ℂ) • P + ((log2 β : ℝ) : ℂ) • (1 - P) := by
  let K : Matrix I I ℂ := (α : ℂ) • P + (β : ℂ) • (1 - P)
  have hKH : K.IsHermitian := by
    have h1 : ((α : ℂ) • P).IsHermitian := by
      show ((α : ℂ) • P)ᴴ = (α : ℂ) • P
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hPH.eq]
    have h2 : ((β : ℂ) • (1 - P)).IsHermitian := by
      show ((β : ℂ) • (1 - P))ᴴ = (β : ℂ) • (1 - P)
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (Matrix.isHermitian_one.sub hPH).eq]
    exact h1.add h2
  have hK1P : K * P = (α : ℂ) • P := by
    dsimp [K]; rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hP2,
      Matrix.sub_mul, Matrix.one_mul, hP2, sub_self, smul_zero, add_zero]
  have hK2P : K * (1 - P) = (β : ℂ) • (1 - P) := by
    dsimp [K]; rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.mul_one, hP2, sub_self, smul_zero, zero_add]
    congr 1; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hP2]; abel
  have hpart : ∀ (Q : Matrix I I ℂ) (c : ℝ), 0 < c → K * Q = (c : ℂ) • Q →
      matLog K * Q = ((log2 c : ℝ) : ℂ) • Q := by
    intro Q c hc hKQ
    rw [matLog_eq_of_isHermitian hKH]
    set U : Matrix I I ℂ := (hKH.eigenvectorUnitary : Matrix I I ℂ)
    have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hKH
    have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU'U
    have hinter : Matrix.diagonal (fun i => (hKH.eigenvalues i : ℂ)) * (Uᴴ * Q) =
        (Uᴴ * Q) * Matrix.diagonal (fun _ : I => (c : ℂ)) := by
      calc _ = Uᴴ * (U * Matrix.diagonal (fun i => (hKH.eigenvalues i : ℂ)) * Uᴴ) * Q := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
        _ = Uᴴ * (K * Q) := by rw [← spectral_decomp_mat hKH, Matrix.mul_assoc]
        _ = Uᴴ * ((c : ℂ) • Q) := by rw [hKQ]
        _ = _ := by
            rw [show Matrix.diagonal (fun _ : I => (c : ℂ)) = (c : ℂ) • 1 by
              ext i j; by_cases h : i = j <;> simp [h]]
            rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
    have hf := diagonal_intertwine_map (fun x => if 0 < x then log2 x else 0)
      hKH.eigenvalues (fun _ => c) (Uᴴ * Q) hinter
    calc U * Matrix.diagonal (fun i => ((if 0 < hKH.eigenvalues i then log2 (hKH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ * Q
        = U * (Matrix.diagonal (fun i => ((if 0 < hKH.eigenvalues i then log2 (hKH.eigenvalues i) else 0 : ℝ) : ℂ)) * (Uᴴ * Q)) := by
            simp only [Matrix.mul_assoc]
      _ = U * ((Uᴴ * Q) * Matrix.diagonal (fun _ : I => ((if 0 < c then log2 c else 0 : ℝ) : ℂ))) := by rw [hf]
      _ = Q * Matrix.diagonal (fun _ : I => ((log2 c : ℝ) : ℂ)) := by
            simp only [hc, ↓reduceIte, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = ((log2 c : ℝ) : ℂ) • Q := by
            rw [show Matrix.diagonal (fun _ : I => ((log2 c : ℝ) : ℂ)) = ((log2 c : ℝ) : ℂ) • 1 by
              ext i j; by_cases h : i = j <;> simp [h], Matrix.mul_smul, Matrix.mul_one]
  calc matLog K = matLog K * (P + (1 - P)) := by rw [add_sub_cancel, Matrix.mul_one]
    _ = matLog K * P + matLog K * (1 - P) := Matrix.mul_add _ _ _
    _ = _ := by rw [hpart P α hα hK1P, hpart (1 - P) β hβ hK2P]

/-- Single-copy (`k = 1`) regularized peeling wrapper: if `K` is strictly positive and
admissible on `A₁ × B₁`, then `regRelEntEntang (marginal2 z) + (marginal1 z * matLog K).trace.re ≤ regRelEntEntang z`. -/
lemma peeling_reg_single {A₁ B₁ A₂ B₂ : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    {K : Matrix (A₁ × B₁) (A₁ × B₁) ℂ}
    (hK_adm : IsAdmissiblePeeling K)
    {z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hz : IsDensityMatrix z) :
    regRelEntEntang (marginal2 z) + (marginal1 z * matLog K).trace.re ≤ regRelEntEntang z := by
  let eA := Equiv.funUnique (Fin 1) A₁
  let eB := Equiv.funUnique (Fin 1) B₁
  let e := Equiv.prodCongr eA eB
  let K1 := K.submatrix e e
  have hK1_pos : IsStrictlyPos K1 := by
    refine ⟨hK_adm.1.posSemidef.submatrix e, fun j => ?_⟩
    -- Use `K ≥ λ_min • 1` so `K.submatrix e e ≥ λ_min • 1`
    have hKH := hK_adm.1.isHermitian
    have hne : (Finset.univ : Finset (A₁ × B₁)).Nonempty := Finset.univ_nonempty
    let lmin := Finset.univ.inf' hne hKH.eigenvalues
    have hlmin_pos : 0 < lmin := (Finset.lt_inf'_iff hne).mpr fun i _ => hK_adm.1.eigenvalues_pos i
    have hK_ge : (K - (lmin : ℂ) • 1).PosSemidef := by
      have h1 : K - (lmin : ℂ) • 1 = matFunc (fun x => x - lmin) K := by
        rw [matFunc_eq_of_isHermitian _ hKH]
        have hUU' := mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hKH)
        have hdiag_c : Matrix.diagonal (fun _ : A₁ × B₁ => (lmin : ℂ)) = (lmin : ℂ) • 1 := by
          ext i j; by_cases h : i = j <;> simp [h]
        calc K - (lmin : ℂ) • 1
            = (hKH.eigenvectorUnitary : Matrix _ _ ℂ) * Matrix.diagonal (fun i => (hKH.eigenvalues i : ℂ)) *
                (hKH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ -
              (hKH.eigenvectorUnitary : Matrix _ _ ℂ) * Matrix.diagonal (fun _ => (lmin : ℂ)) *
                (hKH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
              rw [← spectral_decomp_mat hKH, hdiag_c, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
          _ = _ := by
              rw [← Matrix.sub_mul, ← Matrix.mul_sub]
              congr 2; ext i j; by_cases h : i = j <;> simp [h]
      rw [h1, matFunc_eq_of_isHermitian _ hKH]
      refine (Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr ?_).mul_mul_conjTranspose_same _
      linarith [Finset.inf'_le hKH.eigenvalues (Finset.mem_univ i)]
    have heq : K1 = (K - (lmin : ℂ) • 1).submatrix e e + (lmin : ℂ) • 1 := by
      ext p q; simp only [K1, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, e.injective.eq_iff]
      by_cases h : p = q <;> simp [h]
    have hsp := posSemidef_add_smul_one_strictlyPos (hK_ge.submatrix e) hlmin_pos
    rw [← heq] at hsp
    exact hsp.eigenvalues_pos j
  have hK1_adm : IsAdmissiblePeeling K1 := by
    refine ⟨hK1_pos, fun A' B' _ _ _ _ _ _ σ hσ => ?_⟩
    -- Pull `σ` back via `eA.symm`, `eB.symm` to `A₁ × A'` and `B₁ × B'`
    let fA := Equiv.prodCongr eA.symm (Equiv.refl A')
    let fB := Equiv.prodCongr eB.symm (Equiv.refl B')
    let σ' := σ.submatrix (Prod.map fA fB) (Prod.map fA fB)
    have hσ' : σ' ∈ SEP (A₁ × A') (B₁ × B') := submatrix_bipartite_mem_SEP fA fB hσ
    obtain ⟨τ, hτ_cone, hτ_ge, hτ_tr⟩ := hK_adm.2 A' B' σ' hσ'
    have hpeel_eq : peelMap K1 σ = peelMap K σ' := by
      ext ⟨a', b'⟩ ⟨a'', b''⟩
      simp only [peelMap, marginal2, partialTraceLeft, Matrix.of_apply, Matrix.submatrix_apply,
        regroupEquiv, Equiv.coe_fn_mk, Matrix.mul_apply, tensorBipartite, Matrix.one_apply, K1, σ',
        Prod.map_apply, fA, fB, Equiv.prodCongr_apply, Equiv.refl_apply, e]
      symm
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      let g := Equiv.prodCongr fA fB
      rw [← g.sum_comp]
      refine Finset.sum_congr rfl fun x _ => by
        simp [g, fA, fB, Equiv.prodCongr_apply, Prod.map_apply, e]
    exact ⟨τ, hτ_cone, hpeel_eq ▸ hτ_ge, hτ_tr⟩
  have h2 := peeling_reg one_pos hK1_adm hz
  rw [Nat.cast_one, div_one, one_mul] at h2
  have hlog1 : (bipartitePower 1 (marginal1 z) * matLog K1).trace.re = (marginal1 z * matLog K).trace.re := by
    let r := marginal1 z
    have hr := marginal1_isDensityMatrix hz
    rw [bipartitePower_one_eq_submatrix, show (Prod.map eA eB) = (e : _ → _) from rfl]
    have h1_sub : (1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ).submatrix e e = 1 := by
      ext p q; simp [Matrix.one_apply, e.injective.eq_iff]
    have h1_pos : IsStrictlyPos (1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) := by
      have h0 : (0 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) + ((1 : ℝ) : ℂ) • 1 = 1 := by simp
      rw [← h0]; exact posSemidef_add_smul_one_strictlyPos Matrix.PosSemidef.zero one_pos
    have h1_sub_pos : IsStrictlyPos ((1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ).submatrix e e) := by
      rw [h1_sub]
      have h0 : (0 : Matrix ((Fin 1 → A₁) × (Fin 1 → B₁)) ((Fin 1 → A₁) × (Fin 1 → B₁)) ℂ) + ((1 : ℝ) : ℂ) • 1 = 1 := by simp
      rw [← h0]; exact posSemidef_add_smul_one_strictlyPos Matrix.PosSemidef.zero one_pos
    have hlog1_zero : ∀ {J : Type} [Fintype J] [DecidableEq J], matLog (1 : Matrix J J ℂ) = 0 := by
      intro J _ _
      have h := matLog_two_proj (P := (1 : Matrix J J ℂ)) Matrix.isHermitian_one (Matrix.one_mul 1) one_pos one_pos
      simpa [log2] using h
    have hq1 := qRelEnt_submatrix_equiv e hr.1 Matrix.PosSemidef.one (suppIncluded_of_isStrictlyPos r h1_pos)
    rw [qRelEnt_eq_trace_log (hr.1.submatrix e) (Matrix.PosSemidef.one.submatrix e) (suppIncluded_of_isStrictlyPos _ h1_sub_pos),
      qRelEnt_eq_trace_log hr.1 Matrix.PosSemidef.one (suppIncluded_of_isStrictlyPos r h1_pos),
      h1_sub, hlog1_zero (J := (Fin 1 → A₁) × (Fin 1 → B₁)), hlog1_zero (J := A₁ × B₁), sub_zero, sub_zero] at hq1
    have hq2 := qRelEnt_submatrix_equiv e hr.1 hK_adm.1.posSemidef (suppIncluded_of_isStrictlyPos r hK_adm.1)
    rw [qRelEnt_eq_trace_log (hr.1.submatrix e) (hK_adm.1.posSemidef.submatrix e) (suppIncluded_of_isStrictlyPos _ hK1_pos),
      qRelEnt_eq_trace_log hr.1 hK_adm.1.posSemidef (suppIncluded_of_isStrictlyPos r hK_adm.1),
      Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re] at hq2
    linarith
  linarith

/-- **Corollary 2(a) (one-slot strong superadditivity for isotropic states, `cor:peeling-examples`(a))**:
For `2 ≤ d` and `0 ≤ F ≤ (d + 1) / (2 * d)`, every joint state `z` with `marginal1 z = r_F` satisfies
`E_R(z) ≥ E_R(r_F) + E_R(z_{A₂B₂})` and `E_R^∞(z) ≥ E_R(r_F) + E_R^∞(z_{A₂B₂})`. -/
theorem isotropic_peeling_ssa {A₂ B₂ : Type} [Fintype A₂] [DecidableEq A₂]
    [Fintype B₂] [DecidableEq B₂] [Nonempty A₂] [Nonempty B₂]
    (d : ℕ) (hd : 2 ≤ d) {F : ℝ} (hF0 : 0 ≤ F) (hF_hi : F ≤ ((d : ℝ) + 1) / (2 * (d : ℝ)))
    {z : Matrix ((Fin d × A₂) × (Fin d × B₂)) ((Fin d × A₂) × (Fin d × B₂)) ℂ}
    (hz : IsDensityMatrix z) (hm1 : marginal1 z = isotropicState d F) :
    relEntEntang (isotropicState d F) + relEntEntang (marginal2 z) ≤ relEntEntang z ∧
    relEntEntang (isotropicState d F) + regRelEntEntang (marginal2 z) ≤ regRelEntEntang z := by
  have hd0 : 0 < d := by omega
  haveI : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  by_cases hsep : F ≤ 1 / (d : ℝ)
  · -- Separable case: `E_R(r_F) = 0`, follows from partial-trace monotonicity
    have hER0 : relEntEntang (isotropicState d F) = 0 := by
      have hdm : IsDensityMatrix (isotropicState d F) := hm1 ▸ marginal1_isDensityMatrix hz
      apply le_antisymm _ (relEntEntang_nonneg hdm)
      have hmem := isotropicState_mem_SEP_of_le d hd hF0 hsep
      have hle := relEntEntang_le_qRelEnt hdm hmem (fun _ h => h)
      have hq0 : qRelEnt (isotropicState d F) (isotropicState d F) = 0 := by
        rw [qRelEnt_eq_trace_log hdm.1 hdm.1 (fun _ h => h), sub_self, Matrix.mul_zero,
          Matrix.trace_zero, Complex.zero_re]
      linarith
    rw [hER0, zero_add, zero_add]
    exact ⟨relEntEntang_marginal2_le hz, regRelEntEntang_marginal2_le hz⟩
  · push_neg at hsep
    have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hF1 : F < 1 := by
      have : ((d : ℝ) + 1) / (2 * (d : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    let α : ℝ := F * (d : ℝ)
    let β : ℝ := (d : ℝ) * (1 - F) / ((d : ℝ) - 1)
    have hα_pos : 0 < α := mul_pos (lt_trans (by positivity) hsep) hd_pos
    have hβ_pos : 0 < β := div_pos (mul_pos hd_pos (by linarith)) (by linarith)
    have hβα : β ≤ α := by
      dsimp [α, β]; rw [div_le_iff₀ (by linarith)]
      have h1 : 1 < F * (d : ℝ) := (div_lt_iff₀ hd_pos).mp hsep
      nlinarith
    have hα_hi : α ≤ ((d : ℝ) + 1) * β := by
      dsimp [α, β]; rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      have h1 : 2 * F * (d : ℝ) ≤ (d : ℝ) + 1 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hF_hi; linarith
      nlinarith
    let K : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      (α : ℂ) • maxEntProj d + (β : ℂ) • (1 - maxEntProj d)
    have hK_pos : IsStrictlyPos K := by
      have heq : K = (((α - β : ℝ) : ℂ) • maxEntProj d) + (β : ℂ) • 1 := by
        dsimp [K]; ext p q; simp [Complex.ofReal_sub]; ring
      rw [heq]
      exact posSemidef_add_smul_one_strictlyPos
        ((maxEntProj_posSemidef d hd0).smul (Complex.zero_le_real.mpr (by linarith))) hβ_pos
    have hK_cone : K ∈ ConeSEP (Fin d) (Fin d) :=
      isotropic_op_mem_coneSEP d hd hβ_pos.le hβα hα_hi
    have hK_hSEP : hSEP K ≤ 1 := by
      unfold hSEP
      refine csSup_le ?_ ?_
      · let u : Fin d → ℂ := Pi.single ⟨0, hd0⟩ 1
        have hu : vecNormSq u = 1 := by
          simp only [vecNormSq, u]; rw [Finset.sum_eq_single ⟨0, hd0⟩] <;> simp +contextual [Pi.single_eq_of_ne]
        exact ⟨_, u, u, hu, hu, rfl⟩
      · rintro x ⟨u, v, hu, hv, rfl⟩
        have hK_rew : K = (((α - β : ℝ) : ℂ) • maxEntProj d) + (β : ℂ) • 1 := by
          dsimp [K]; ext p q; simp [Complex.ofReal_sub]; ring
        have hq : (star (prodVec u v) ⬝ᵥ K.mulVec (prodVec u v)).re =
            (α - β) * (star (prodVec u v) ⬝ᵥ (maxEntProj d).mulVec (prodVec u v)).re + β := by
          rw [hK_rew, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
            smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
          have hnorm : (star (prodVec u v) ⬝ᵥ prodVec u v).re = 1 := by
            have h1 : star (prodVec u v) ⬝ᵥ prodVec u v = ((vecNormSq u * vecNormSq v : ℝ) : ℂ) := by
              simp only [dotProduct, Pi.star_apply, prodVec, Fintype.sum_prod_type, star_mul',
                vecNormSq, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow]
              trans ((∑ a, (‖u a‖ : ℂ) ^ 2) * ∑ b, (‖v b‖ : ℂ) ^ 2)
              · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
                have hu1 : star (u a) * u a = ((‖u a‖ : ℂ) ^ 2) := by rw [Complex.star_def, Complex.conj_mul']
                have hv1 : star (v b) * v b = ((‖v b‖ : ℂ) ^ 2) := by rw [Complex.star_def, Complex.conj_mul']
                calc star (u a) * star (v b) * (u a * v b) = (star (u a) * u a) * (star (v b) * v b) := by ring
                  _ = _ := by rw [hu1, hv1]
              · simp
            rw [h1, hu, hv, mul_one, Complex.ofReal_one, Complex.one_re]
          rw [hnorm, mul_one]
        rw [hq]
        have hΦ := le_trans (quad_form_le_hSEP (maxEntProj d) u v hu hv) (hSEP_maxEntProj_le d hd0)
        have hval : (α - β) * (1 / (d : ℝ)) + β = 1 := by
          dsimp [α, β]; field_simp [hd_pos.ne', (by linarith : (d : ℝ) - 1 ≠ 0)]; ring
        nlinarith
    have hK_adm : IsAdmissiblePeeling K := admissible_of_mem_coneSEP hK_pos hK_cone hK_hSEP
    -- Compute `(isotropicState d F * matLog K).trace.re = F * log2 α + (1 - F) * log2 β`
    have hlogK : (isotropicState d F * matLog K).trace.re = F * log2 α + (1 - F) * log2 β := by
      have hmatLogK : matLog K = ((log2 α : ℝ) : ℂ) • maxEntProj d + ((log2 β : ℝ) : ℂ) • (1 - maxEntProj d) :=
        matLog_two_proj (maxEntProj_isHermitian d) (maxEntProj_mul_self d hd0) hα_pos hβ_pos
      rw [hmatLogK]
      unfold isotropicState
      have horth1 : maxEntProj d * (1 - maxEntProj d) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, maxEntProj_mul_self d hd0, sub_self]
      have horth2 : (1 - maxEntProj d) * maxEntProj d = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, maxEntProj_mul_self d hd0, sub_self]
      have hidem2 : (1 - maxEntProj d) * (1 - maxEntProj d) = 1 - maxEntProj d := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, maxEntProj_mul_self d hd0]; abel
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, maxEntProj_mul_self d hd0, horth1, horth2, hidem2,
        smul_zero, add_zero, zero_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
        Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, maxEntProj_trace d hd0, smul_eq_mul, mul_one]
      have hd2_ne : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.sub_re, Complex.one_re, Complex.natCast_re, Complex.natCast_im,
        Nat.cast_mul, Complex.sub_im, Complex.one_im]
      field_simp [hd2_ne]; ring
    have hER_le := isotropic_relEntEntang_le d hd hsep hF1
    have h1 := peeling_single hK_adm hz
    rw [hm1, hlogK] at h1
    have h2 := peeling_reg_single hK_adm hz
    rw [hm1, hlogK] at h2
    exact ⟨by linarith, by linarith⟩

/-- The four two-qubit Bell projectors `ψ_0 = |Φ⁺⟩⟨Φ⁺|, ψ_1 = |Φ⁻⟩⟨Φ⁻|, ψ_2 = |Ψ⁺⟩⟨Ψ⁺|, ψ_3 = |Ψ⁻⟩⟨Ψ⁻|`. -/
noncomputable def twoQubitBellVec (k : Fin 4) : Fin 2 × Fin 2 → ℂ :=
  fun p =>
    let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    match k with
    | ⟨0, _⟩ => if p.1 = p.2 then s else 0
    | ⟨1, _⟩ => if p = (0, 0) then s else if p = (1, 1) then -s else 0
    | ⟨2, _⟩ => if p.1 ≠ p.2 then s else 0
    | ⟨3, _⟩ => if p = (0, 1) then s else if p = (1, 0) then -s else 0

noncomputable def twoQubitBellProj (k : Fin 4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  outerProd (twoQubitBellVec k)

noncomputable def twoQubitBellDiag (lam : Fin 4 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ k : Fin 4, (lam k : ℂ) • twoQubitBellProj k

private lemma twoQubitBell_sqrt2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [← mul_inv, h, one_div]

private lemma twoQubitBell_sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma twoQubitBell_sqrt2_4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
  calc ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
    _ = 2 ^ 2 := by rw [twoQubitBell_sqrt2_sq]
    _ = 4 := by norm_num

private lemma twoQubitBellProj_tr (k : Fin 4) : (twoQubitBellProj k).trace = 1 := by
  fin_cases k <;> simp [twoQubitBellProj, outerProd_trace, vecNormSq, twoQubitBellVec,
    Fintype.sum_prod_type, Fin.sum_univ_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num

private lemma twoQubitBellProj_idem (k : Fin 4) :
    twoQubitBellProj k * twoQubitBellProj k = twoQubitBellProj k := by
  fin_cases k <;> ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ <;>
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [twoQubitBellProj, twoQubitBellVec, outerProd, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> ring_nf <;> simp [twoQubitBell_sqrt2, twoQubitBell_sqrt2_sq, twoQubitBell_sqrt2_4] <;> norm_num

private lemma twoQubitBellProj_orth (k₁ k₂ : Fin 4) (hne : k₁ ≠ k₂) :
    twoQubitBellProj k₁ * twoQubitBellProj k₂ = 0 := by
  fin_cases k₁ <;> fin_cases k₂ <;> (try exact absurd rfl hne) <;>
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ <;>
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [twoQubitBellProj, twoQubitBellVec, outerProd, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> ring_nf <;> simp [twoQubitBell_sqrt2, twoQubitBell_sqrt2_sq, twoQubitBell_sqrt2_4]

private lemma twoQubitBellProj_sum : ∑ k : Fin 4, twoQubitBellProj k = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [twoQubitBellProj, twoQubitBellVec, outerProd, Fin.sum_univ_four] <;> ring_nf <;>
    simp [twoQubitBell_sqrt2, twoQubitBell_sqrt2_sq, twoQubitBell_sqrt2_4] <;> norm_num

set_option maxHeartbeats 800000 in
/-- **Corollary 2(b) (one-slot strong superadditivity for two-qubit Bell-diagonal states,
`cor:peeling-examples`(b))**:
For any two-qubit Bell-diagonal state `r = ∑_{k=0}^3 λ_k |ψ_k⟩⟨ψ_k|` (possibly rank-deficient)
with `λ_0 ≥ λ_k ≥ 0`, `∑_k λ_k = 1`, and `λ_0 ≤ 3/4`, every joint state `z` with `marginal1 z = r`
satisfies `E_R(z) ≥ E_R(r) + E_R(z_{A₂B₂})` and `E_R^∞(z) ≥ E_R(r) + E_R^∞(z_{A₂B₂})`. -/
theorem twoQubitBell_peeling_ssa {A₂ B₂ : Type} [Fintype A₂] [DecidableEq A₂]
    [Fintype B₂] [DecidableEq B₂] [Nonempty A₂] [Nonempty B₂]
    (lam : Fin 4 → ℝ) (hnn : ∀ k, 0 ≤ lam k) (hsum : ∑ k : Fin 4, lam k = 1)
    (hmax : ∀ k, lam k ≤ lam 0) (hle34 : lam 0 ≤ 3 / 4)
    {z : Matrix ((Fin 2 × A₂) × (Fin 2 × B₂)) ((Fin 2 × A₂) × (Fin 2 × B₂)) ℂ}
    (hz : IsDensityMatrix z) (hm1 : marginal1 z = twoQubitBellDiag lam) :
    relEntEntang (twoQubitBellDiag lam) + relEntEntang (marginal2 z) ≤ relEntEntang z ∧
    relEntEntang (twoQubitBellDiag lam) + regRelEntEntang (marginal2 z) ≤ regRelEntEntang z := by
  -- Helper: each equal-weight pair `(1/2)(ψ_i + ψ_j)` (`i ≠ j`) is in `SEP (Fin 2) (Fin 2)`!
  have hpair_SEP : ∀ i j : Fin 4, i ≠ j →
      ((1 / 2 : ℝ) : ℂ) • (twoQubitBellProj i + twoQubitBellProj j) ∈ SEP (Fin 2) (Fin 2) := by
    intro i j hne
    -- Explicit product-state decomposition for each of the 6 unordered pairs!
    -- Even better: `twoQubitBellProj k` is real symmetric, trace 1, and each of the 6 pairs
    -- equals `(1/2) (|u₁⟩⟨u₁| ⊗ |v₁⟩⟨v₁| + |u₂⟩⟨u₂| ⊗ |v₂⟩⟨v₂|)`!
    -- `{0, 1}`: `|00⟩⟨00| + |11⟩⟨11|`
    -- `{2, 3}`: `|01⟩⟨01| + |10⟩⟨10|`
    -- `{0, 2}`: `|++⟩⟨++| + |--⟩⟨--|`
    -- `{1, 3}`: `|+-⟩⟨+-| + |-+⟩⟨-+|`
    -- `{0, 3}`: `|+i, -i⟩⟨+i, -i| + |-i, +i⟩⟨-i, +i|`
    -- `{1, 2}`: `|+i, +i⟩⟨+i, +i| + |-i, -i⟩⟨-i, -i|`
    let e0 : Fin 2 → ℂ := ![1, 0]
    let e1 : Fin 2 → ℂ := ![0, 1]
    let ep : Fin 2 → ℂ := ![((Real.sqrt 2)⁻¹ : ℝ), ((Real.sqrt 2)⁻¹ : ℝ)]
    let em : Fin 2 → ℂ := ![((Real.sqrt 2)⁻¹ : ℝ), -((Real.sqrt 2)⁻¹ : ℝ)]
    let ei : Fin 2 → ℂ := ![((Real.sqrt 2)⁻¹ : ℝ), ((Real.sqrt 2)⁻¹ : ℝ) * Complex.I]
    let eni : Fin 2 → ℂ := ![((Real.sqrt 2)⁻¹ : ℝ), -(((Real.sqrt 2)⁻¹ : ℝ) * Complex.I)]
    have hsqrt2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
      have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [← mul_inv, h, one_div]
    have hcheck : ∀ (u₁ v₁ u₂ v₂ : Fin 2 → ℂ),
        ((1 / 2 : ℝ) : ℂ) • (twoQubitBellProj i + twoQubitBellProj j) =
          ((1 / 2 : ℝ) : ℂ) • kron (outerProd u₁) (outerProd v₁) +
          ((1 / 2 : ℝ) : ℂ) • kron (outerProd u₂) (outerProd v₂) →
        vecNormSq u₁ = 1 → vecNormSq v₁ = 1 → vecNormSq u₂ = 1 → vecNormSq v₂ = 1 →
        ((1 / 2 : ℝ) : ℂ) • (twoQubitBellProj i + twoQubitBellProj j) ∈ SEP (Fin 2) (Fin 2) := by
      intro u₁ v₁ u₂ v₂ heq hu₁ hv₁ hu₂ hv₂
      rw [heq]
      refine ⟨add_mem_coneSEP (smul_mem_coneSEP (outerProd_prodVec_mem_coneSEP u₁ v₁) (by norm_num))
        (smul_mem_coneSEP (outerProd_prodVec_mem_coneSEP u₂ v₂) (by norm_num)), ?_⟩
      simp only [Matrix.trace_add, Matrix.trace_smul, kron_trace, outerProd_trace, hu₁, hv₁, hu₂, hv₂,
        smul_eq_mul, mul_one]; norm_num
    have hn_e0 : vecNormSq e0 = 1 := by simp [vecNormSq, e0, Fin.sum_univ_two]
    have hn_e1 : vecNormSq e1 = 1 := by simp [vecNormSq, e1, Fin.sum_univ_two]
    have hn_ep : vecNormSq ep = 1 := by
      simp [vecNormSq, ep, Fin.sum_univ_two, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hn_em : vecNormSq em = 1 := by
      simp [vecNormSq, em, Fin.sum_univ_two, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hn_ei : vecNormSq ei = 1 := by
      simp [vecNormSq, ei, Fin.sum_univ_two, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hn_eni : vecNormSq eni = 1 := by
      simp [vecNormSq, eni, Fin.sum_univ_two, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hsqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsqrt2_4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
      calc ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
        _ = 2 ^ 2 := by rw [hsqrt2_sq]
        _ = 4 := by norm_num
    -- Dispatch all 12 ordered pairs `(i, j)` with `i ≠ j`
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · exact hcheck e0 e0 e1 e1 (by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp [twoQubitBellProj, twoQubitBellVec, outerProd, kron, e0, e1, hsqrt2_sq, hsqrt2_4] <;> ring_nf <;> simp [hsqrt2_sq, hsqrt2_4] <;> norm_num) hn_e0 hn_e0 hn_e1 hn_e1
    · exact hcheck ep ep em em (by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp [twoQubitBellProj, twoQubitBellVec, outerProd, kron, ep, em] <;> ring_nf <;> simp [hsqrt2_sq, hsqrt2_4] <;> norm_num) hn_ep hn_ep hn_em hn_em
    · exact hcheck ei eni eni ei (by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp [twoQubitBellProj, twoQubitBellVec, outerProd, kron, ei, eni] <;> ring_nf <;> simp [hsqrt2_sq, hsqrt2_4, Complex.I_sq] <;> norm_num) hn_ei hn_eni hn_eni hn_ei
    · exact hcheck e0 e0 e1 e1 (by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp [twoQubitBellProj, twoQubitBellVec, outerProd, kron, e0, e1, hsqrt2_sq, hsqrt2_4] <;> ring_nf <;> simp [hsqrt2_sq, hsqrt2_4] <;> norm_num) hn_e0 hn_e0 hn_e1 hn_e1
    · exact absurd rfl hne
    · exact hcheck ei ei eni eni (by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp [twoQubitBellProj, twoQubitBellVec, outerProd, kron, ei, eni] <;> ring_nf <;> simp [hsqrt2_sq, hsqrt2_4, Complex.I_sq] <;> norm_num) hn_ei hn_ei hn_eni hn_eni
    · exact hcheck ep em em ep (by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp [twoQubitBellProj, twoQubitBellVec, outerProd, kron, ep, em] <;> ring_nf <;> simp [hsqrt2_sq, hsqrt2_4] <;> norm_num) hn_ep hn_em hn_em hn_ep
    · exact hcheck ep ep em em (by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp [twoQubitBellProj, twoQubitBellVec, outerProd, kron, ep, em] <;> ring_nf <;> simp [hsqrt2_sq, hsqrt2_4] <;> norm_num) hn_ep hn_ep hn_em hn_em
    · exact hcheck ei ei eni eni (by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp [twoQubitBellProj, twoQubitBellVec, outerProd, kron, ei, eni] <;> ring_nf <;> simp [hsqrt2_sq, hsqrt2_4, Complex.I_sq] <;> norm_num) hn_ei hn_ei hn_eni hn_eni
    · exact absurd rfl hne
    · exact hcheck e0 e1 e1 e0 (by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp [twoQubitBellProj, twoQubitBellVec, outerProd, kron, e0, e1, hsqrt2_sq, hsqrt2_4] <;> ring_nf <;> simp [hsqrt2_sq, hsqrt2_4] <;> norm_num) hn_e0 hn_e1 hn_e1 hn_e0
    · exact hcheck ei eni eni ei (by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp [twoQubitBellProj, twoQubitBellVec, outerProd, kron, ei, eni] <;> ring_nf <;> simp [hsqrt2_sq, hsqrt2_4, Complex.I_sq] <;> norm_num) hn_ei hn_eni hn_eni hn_ei
    · exact hcheck ep em em ep (by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp [twoQubitBellProj, twoQubitBellVec, outerProd, kron, ep, em] <;> ring_nf <;> simp [hsqrt2_sq, hsqrt2_4] <;> norm_num) hn_ep hn_em hn_em hn_ep
    · exact hcheck e0 e1 e1 e0 (by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp [twoQubitBellProj, twoQubitBellVec, outerProd, kron, e0, e1, hsqrt2_sq, hsqrt2_4] <;> ring_nf <;> simp [hsqrt2_sq, hsqrt2_4] <;> norm_num) hn_e0 hn_e1 hn_e1 hn_e0
    · exact absurd rfl hne
  -- Any Bell-diagonal state with `max_k μ_k ≤ 1/2` is separable (convex combination of the 6 pairs)!
  have hbell_SEP_of_le_half : ∀ μ : Fin 4 → ℝ, (∀ k, 0 ≤ μ k) → (∑ k : Fin 4, μ k = 1) →
      (∀ k, μ k ≤ 1 / 2) → twoQubitBellDiag μ ∈ SEP (Fin 2) (Fin 2) := by
    intro μ hμnn hμsum hμhalf
    -- Explicit convex combination of the 6 pairs `{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}`!
    -- For `μ_0 ≥ μ_1 ≥ μ_2 ≥ μ_3`? No, we don't even need to sort `μ`!
    -- Take `w_{ij}`: set `s = μ 0 + μ 1` (`0 ≤ s ≤ 1`).
    -- Actually `twoQubitBellDiag μ = (μ 0 + μ 1 + μ 2 - 1/2)...`
    -- Look! For `μ 0, μ 1, μ 2, μ 3 ≥ 0` summing to `1` with all `≤ 1/2`:
    -- If `μ 0 + μ 1 ≥ 1/2`, then `t₁ := μ 0 + μ 1 - 1/2 ≥ 0`, `t₂ := 1/2 - μ 1 ≥ 0`, `t₃ := 1/2 - μ 0 ≥ 0`:
    -- Wait: `w_{01} = μ 0 + μ 1 - 1/2`? Let's check:
    -- `w_{01} + w_{02} + w_{03} = 2 μ 0`, `w_{01} + w_{12} + w_{13} = 2 μ 1`,
    -- `w_{02} + w_{12} + w_{23} = 2 μ 2`, `w_{03} + w_{13} + w_{23} = 2 μ 3`!
    -- Notice: if `a := min (2 μ 0) (2 μ 1)`, etc. — even simpler!
    -- `w_{01} = max 0 (μ 0 + μ 1 - μ 2 - μ 3)`, `w_{23} = max 0 (μ 2 + μ 3 - μ 0 - μ 1)`!
    -- Check the remaining vector `r_k`:
    -- If `μ 0 + μ 1 ≥ μ 2 + μ 3`: `w_{01} = μ 0 + μ 1 - μ 2 - μ 3 = 2(μ 0 + μ 1) - 1 ≥ 0`, `w_{23} = 0`.
    -- Remaining: `r_0 = 2 μ 0 - w_{01} = 1 - 2 μ 1 ≥ 0`, `r_1 = 2 μ 1 - w_{01} = 1 - 2 μ 0 ≥ 0`,
    -- `r_2 = 2 μ 2 ≥ 0`, `r_3 = 2 μ 3 ≥ 0`!
    -- Notice `r_0 + r_1 = 2 - 2(μ 0 + μ 1) = 2(μ 2 + μ 3) = r_2 + r_3`!!
    -- Now solve `w_{02} + w_{03} = r_0`, `w_{12} + w_{13} = r_1`, `w_{02} + w_{12} = r_2`, `w_{03} + w_{13} = r_3`
    -- (a 2×2 transportation problem!):
    -- `w_{02} = min r_0 r_2`, `w_{03} = r_0 - min r_0 r_2`, `w_{12} = r_2 - min r_0 r_2`, `w_{13} = r_3 - (r_0 - min r_0 r_2) = r_1 - (r_2 - min r_0 r_2)`!
    -- ALL 6 WEIGHTS ARE NONNEGATIVE AND SUM TO `1`!!
    have hsum4 : μ 0 + μ 1 + μ 2 + μ 3 = 1 := by
      have := hμsum; rw [Fin.sum_univ_four] at this; linarith
    have hlin : ∀ (w01 w02 w03 w12 w13 w23 : ℝ),
        0 ≤ w01 → 0 ≤ w02 → 0 ≤ w03 → 0 ≤ w12 → 0 ≤ w13 → 0 ≤ w23 →
        w01 + w02 + w03 = 2 * μ 0 →
        w01 + w12 + w13 = 2 * μ 1 →
        w02 + w12 + w23 = 2 * μ 2 →
        w03 + w13 + w23 = 2 * μ 3 →
        twoQubitBellDiag μ ∈ SEP (Fin 2) (Fin 2) := by
      intro w01 w02 w03 w12 w13 w23 h01 h02 h03 h12 h13 h23 e0 e1 e2 e3
      have hEq : twoQubitBellDiag μ =
          (w01 : ℂ) • (((1 / 2 : ℝ) : ℂ) • (twoQubitBellProj 0 + twoQubitBellProj 1)) +
          (w02 : ℂ) • (((1 / 2 : ℝ) : ℂ) • (twoQubitBellProj 0 + twoQubitBellProj 2)) +
          (w03 : ℂ) • (((1 / 2 : ℝ) : ℂ) • (twoQubitBellProj 0 + twoQubitBellProj 3)) +
          (w12 : ℂ) • (((1 / 2 : ℝ) : ℂ) • (twoQubitBellProj 1 + twoQubitBellProj 2)) +
          (w13 : ℂ) • (((1 / 2 : ℝ) : ℂ) • (twoQubitBellProj 1 + twoQubitBellProj 3)) +
          (w23 : ℂ) • (((1 / 2 : ℝ) : ℂ) • (twoQubitBellProj 2 + twoQubitBellProj 3)) := by
        unfold twoQubitBellDiag; rw [Fin.sum_univ_four]
        ext p q
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have ce0 : (w01 : ℂ) + (w02 : ℂ) + (w03 : ℂ) = 2 * (μ 0 : ℂ) := by exact_mod_cast e0
        have ce1 : (w01 : ℂ) + (w12 : ℂ) + (w13 : ℂ) = 2 * (μ 1 : ℂ) := by exact_mod_cast e1
        have ce2 : (w02 : ℂ) + (w12 : ℂ) + (w23 : ℂ) = 2 * (μ 2 : ℂ) := by exact_mod_cast e2
        have ce3 : (w03 : ℂ) + (w13 : ℂ) + (w23 : ℂ) = 2 * (μ 3 : ℂ) := by exact_mod_cast e3
        push_cast
        linear_combination
          -(1 / 2 : ℂ) * twoQubitBellProj 0 p q * ce0
          - (1 / 2 : ℂ) * twoQubitBellProj 1 p q * ce1
          - (1 / 2 : ℂ) * twoQubitBellProj 2 p q * ce2
          - (1 / 2 : ℂ) * twoQubitBellProj 3 p q * ce3
      rw [hEq]
      have hwsum : w01 + w02 + w03 + w12 + w13 + w23 = 1 := by linarith
      refine ⟨add_mem_coneSEP (add_mem_coneSEP (add_mem_coneSEP (add_mem_coneSEP (add_mem_coneSEP
        (smul_mem_coneSEP (hpair_SEP 0 1 (by decide)).1 h01)
        (smul_mem_coneSEP (hpair_SEP 0 2 (by decide)).1 h02))
        (smul_mem_coneSEP (hpair_SEP 0 3 (by decide)).1 h03))
        (smul_mem_coneSEP (hpair_SEP 1 2 (by decide)).1 h12))
        (smul_mem_coneSEP (hpair_SEP 1 3 (by decide)).1 h13))
        (smul_mem_coneSEP (hpair_SEP 2 3 (by decide)).1 h23), ?_⟩
      simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        (hpair_SEP 0 1 (by decide)).2, (hpair_SEP 0 2 (by decide)).2, (hpair_SEP 0 3 (by decide)).2,
        (hpair_SEP 1 2 (by decide)).2, (hpair_SEP 1 3 (by decide)).2, (hpair_SEP 2 3 (by decide)).2,
        mul_one]
      exact_mod_cast hwsum
    by_cases hcmp : μ 0 + μ 1 ≥ μ 2 + μ 3
    · let w01 : ℝ := 2 * (μ 0 + μ 1) - 1
      let r0 : ℝ := 1 - 2 * μ 1
      let r2 : ℝ := 2 * μ 2
      let w02 : ℝ := min r0 r2
      let w03 : ℝ := r0 - w02
      let w12 : ℝ := r2 - w02
      let w13 : ℝ := 2 * μ 3 - w03
      exact hlin w01 w02 w03 w12 w13 0 (by linarith) (le_min (by linarith [hμhalf 1]) (by linarith [hμnn 2]))
        (by dsimp [w03, w02]; linarith [min_le_left r0 r2])
        (by dsimp [w12, w02]; linarith [min_le_right r0 r2])
        (by dsimp [w13, w03, w02, r0, r2]; rcases le_total (1 - 2 * μ 1) (2 * μ 2) with h | h <;>
            simp [min_eq_left, min_eq_right, h] <;> linarith [hμnn 3, hμhalf 0])
        (le_refl 0) (by dsimp [w01, w03, r0]; ring) (by dsimp [w01, w12, w13, w03, r0, r2]; linarith)
        (by dsimp [w12, r2]; ring) (by dsimp [w13]; ring)
    · push_neg at hcmp
      let w23 : ℝ := 2 * (μ 2 + μ 3) - 1
      let r0 : ℝ := 2 * μ 0
      let r2 : ℝ := 1 - 2 * μ 3
      let w02 : ℝ := min r0 r2
      let w03 : ℝ := r0 - w02
      let w12 : ℝ := r2 - w02
      let w13 : ℝ := 2 * μ 1 - w12
      exact hlin 0 w02 w03 w12 w13 w23 (le_refl 0)
        (le_min (by linarith [hμnn 0]) (by linarith [hμhalf 3]))
        (by dsimp [w03, w02]; linarith [min_le_left r0 r2])
        (by dsimp [w12, w02]; linarith [min_le_right r0 r2])
        (by dsimp [w13, w12, w02, r0, r2]; rcases le_total (2 * μ 0) (1 - 2 * μ 3) with h | h <;>
            simp [min_eq_left, min_eq_right, h] <;> linarith [hμnn 1, hμhalf 2])
        (by linarith) (by dsimp [w03, r0]; ring) (by dsimp [w13]; ring)
        (by dsimp [w12, w23, r2]; ring) (by dsimp [w03, w13, w12, w23, r0, r2]; linarith)
  -- Now split on `lam 0 ≤ 1 / 2` vs `1 / 2 < lam 0 ≤ 3 / 4`!
  by_cases hsep : lam 0 ≤ 1 / 2
  · have hER0 : relEntEntang (twoQubitBellDiag lam) = 0 := by
      have hdm : IsDensityMatrix (twoQubitBellDiag lam) := hm1 ▸ marginal1_isDensityMatrix hz
      apply le_antisymm _ (relEntEntang_nonneg hdm)
      have hmem := hbell_SEP_of_le_half lam hnn hsum (fun k => le_trans (hmax k) hsep)
      have hle := relEntEntang_le_qRelEnt hdm hmem (fun _ h => h)
      have hq0 : qRelEnt (twoQubitBellDiag lam) (twoQubitBellDiag lam) = 0 := by
        rw [qRelEnt_eq_trace_log hdm.1 hdm.1 (fun _ h => h), sub_self, Matrix.mul_zero,
          Matrix.trace_zero, Complex.zero_re]
      linarith
    rw [hER0, zero_add, zero_add]
    exact ⟨relEntEntang_marginal2_le hz, regRelEntEntang_marginal2_le hz⟩
  · push_neg at hsep
    have h1l0 : 0 < 1 - lam 0 := by linarith
    -- Note `twoQubitBellProj 0 = maxEntProj 2`!
    have hψ0_eq : twoQubitBellProj 0 = maxEntProj 2 := by
      have hsqrt2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
        have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        rw [← mul_inv, h, one_div]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        simp [twoQubitBellProj, twoQubitBellVec, outerProd, maxEntProj, hsqrt2]
    -- Apply Theorem 2(a)-(b) directly to `K = 2 λ_0 Φ_2 + 2 (1 - λ_0) (1 - Φ_2)`!
    let α : ℝ := 2 * lam 0
    let β : ℝ := 2 * (1 - lam 0)
    have hα_pos : 0 < α := by linarith
    have hβ_pos : 0 < β := by linarith
    let K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      (α : ℂ) • maxEntProj 2 + (β : ℂ) • (1 - maxEntProj 2)
    have hK_pos : IsStrictlyPos K := by
      have heq : K = (((α - β : ℝ) : ℂ) • maxEntProj 2) + (β : ℂ) • 1 := by
        dsimp [K]; ext p q; simp [Complex.ofReal_sub]; ring
      rw [heq]
      exact posSemidef_add_smul_one_strictlyPos
        ((maxEntProj_posSemidef 2 (by norm_num)).smul (Complex.zero_le_real.mpr (by dsimp [α, β]; linarith))) hβ_pos
    have hK_cone : K ∈ ConeSEP (Fin 2) (Fin 2) :=
      isotropic_op_mem_coneSEP 2 (le_refl 2) hβ_pos.le (by dsimp [α, β]; linarith)
        (by dsimp [α, β]; push_cast; linarith)
    have hK_hSEP : hSEP K ≤ 1 := by
      unfold hSEP
      refine csSup_le ?_ ?_
      · let u : Fin 2 → ℂ := Pi.single 0 1
        have hu : vecNormSq u = 1 := by simp [vecNormSq, u, Fin.sum_univ_two]
        exact ⟨_, u, u, hu, hu, rfl⟩
      · rintro x ⟨u, v, hu, hv, rfl⟩
        have hK_rew : K = (((α - β : ℝ) : ℂ) • maxEntProj 2) + (β : ℂ) • 1 := by
          dsimp [K]; ext p q; simp [Complex.ofReal_sub]; ring
        have hq : (star (prodVec u v) ⬝ᵥ K.mulVec (prodVec u v)).re =
            (α - β) * (star (prodVec u v) ⬝ᵥ (maxEntProj 2).mulVec (prodVec u v)).re + β := by
          rw [hK_rew, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
            smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
          have hnorm : (star (prodVec u v) ⬝ᵥ prodVec u v).re = 1 := by
            have h1 : star (prodVec u v) ⬝ᵥ prodVec u v = ((vecNormSq u * vecNormSq v : ℝ) : ℂ) := by
              simp only [dotProduct, Pi.star_apply, prodVec, Fintype.sum_prod_type, star_mul',
                vecNormSq, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow]
              trans ((∑ a, (‖u a‖ : ℂ) ^ 2) * ∑ b, (‖v b‖ : ℂ) ^ 2)
              · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
                have hu1 : star (u a) * u a = ((‖u a‖ : ℂ) ^ 2) := by rw [Complex.star_def, Complex.conj_mul']
                have hv1 : star (v b) * v b = ((‖v b‖ : ℂ) ^ 2) := by rw [Complex.star_def, Complex.conj_mul']
                calc star (u a) * star (v b) * (u a * v b) = (star (u a) * u a) * (star (v b) * v b) := by ring
                  _ = _ := by rw [hu1, hv1]
              · simp
            rw [h1, hu, hv, mul_one, Complex.ofReal_one, Complex.one_re]
          rw [hnorm, mul_one]
        rw [hq]
        have hΦ := le_trans (quad_form_le_hSEP (maxEntProj 2) u v hu hv) (hSEP_maxEntProj_le 2 (by norm_num))
        dsimp [α, β]; norm_num at hΦ; nlinarith
    have hK_adm : IsAdmissiblePeeling K := admissible_of_mem_coneSEP hK_pos hK_cone hK_hSEP
    -- Upper bound `E_R(twoQubitBellDiag lam) ≤ lam 0 * log2 α + (1 - lam 0) * log2 β`
    -- via `σ_r = (1/2) ψ_0 + ∑_{k ≠ 0} (λ_k / (2 (1 - λ_0))) ψ_k ∈ SEP`!
    let μ : Fin 4 → ℝ := fun k => if k = 0 then 1 / 2 else lam k / (2 * (1 - lam 0))
    have hμ_sum : ∑ k : Fin 4, μ k = 1 := by
      rw [Fin.sum_univ_four]
      have h10 : (1 : Fin 4) ≠ 0 := by decide
      have h20 : (2 : Fin 4) ≠ 0 := by decide
      have h30 : (3 : Fin 4) ≠ 0 := by decide
      simp only [μ, ↓reduceIte, h10, h20, h30]
      have hs := hsum; rw [Fin.sum_univ_four] at hs
      have hne : 1 - lam 0 ≠ 0 := by linarith
      have h1 : lam 1 / (2 * (1 - lam 0)) + lam 2 / (2 * (1 - lam 0)) + lam 3 / (2 * (1 - lam 0)) =
          (lam 1 + lam 2 + lam 3) / (2 * (1 - lam 0)) := by ring
      have h2 : lam 1 + lam 2 + lam 3 = 1 - lam 0 := by linarith
      calc (1 / 2 : ℝ) + lam 1 / (2 * (1 - lam 0)) + lam 2 / (2 * (1 - lam 0)) + lam 3 / (2 * (1 - lam 0))
          = 1 / 2 + (lam 1 / (2 * (1 - lam 0)) + lam 2 / (2 * (1 - lam 0)) + lam 3 / (2 * (1 - lam 0))) := by ring
        _ = 1 / 2 + (1 - lam 0) / (2 * (1 - lam 0)) := by rw [h1, h2]
        _ = 1 := by field_simp [hne]; ring
    have hμ_nn : ∀ k, 0 ≤ μ k := fun k => by
      by_cases hk : k = 0
      · simp [μ, hk]
      · simp only [μ, hk, ↓reduceIte]; exact div_nonneg (hnn k) (by linarith)
    have hμ_half : ∀ k, μ k ≤ 1 / 2 := fun k => by
      by_cases hk : k = 0
      · simp [μ, hk]
      · simp only [μ, hk, ↓reduceIte]
        rw [div_le_iff₀ (by linarith)]
        have hle : lam k ≤ 1 - lam 0 := by
          have hs := hsum; rw [Fin.sum_univ_four] at hs
          fin_cases k
          · exact absurd rfl hk
          · change lam 1 ≤ 1 - lam 0; linarith [hnn 0, hnn 2, hnn 3]
          · change lam 2 ≤ 1 - lam 0; linarith [hnn 0, hnn 1, hnn 3]
          · change lam 3 ≤ 1 - lam 0; linarith [hnn 0, hnn 1, hnn 2]
        linarith
    have hσr_SEP : twoQubitBellDiag μ ∈ SEP (Fin 2) (Fin 2) :=
      hbell_SEP_of_le_half μ hμ_nn hμ_sum hμ_half
    -- Orthogonality of `twoQubitBellProj k`
    have hψ_herm : ∀ k, (twoQubitBellProj k).IsHermitian := fun k =>
      (outerProd_posSemidef _).isHermitian
    have hψ_tr := twoQubitBellProj_tr
    have hψ_idem := twoQubitBellProj_idem
    have hψ_orth := twoQubitBellProj_orth
    have hψ_sum := twoQubitBellProj_sum
    have hER_le : relEntEntang (twoQubitBellDiag lam) ≤ lam 0 * log2 α + (1 - lam 0) * log2 β := by
      have hdm : IsDensityMatrix (twoQubitBellDiag lam) := hm1 ▸ marginal1_isDensityMatrix hz
      have hsupp : suppIncluded (twoQubitBellDiag lam) (twoQubitBellDiag μ) := by
        -- For each `k`, `lam k ≤ 2 * μ k`, so `twoQubitBellDiag lam ≤ 2 • twoQubitBellDiag μ`!
        have hdiff : ((2 : ℂ) • twoQubitBellDiag μ - twoQubitBellDiag lam).PosSemidef := by
          have heq : (2 : ℂ) • twoQubitBellDiag μ - twoQubitBellDiag lam =
              ∑ k : Fin 4, (((2 * μ k - lam k : ℝ) : ℂ) • twoQubitBellProj k) := by
            unfold twoQubitBellDiag; rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_smul, ← sub_smul]; congr 1; push_cast; ring
          rw [heq]
          refine posSemidef_sum Finset.univ _ fun k _ => (outerProd_posSemidef _).smul (Complex.zero_le_real.mpr ?_)
          by_cases hk : k = 0
          · subst hk; simp only [μ, ↓reduceIte]; linarith
          · simp only [μ, hk, ↓reduceIte]
            have hne : 1 - lam 0 ≠ 0 := h1l0.ne'
            have h1 : 2 * (lam k / (2 * (1 - lam 0))) = lam k / (1 - lam 0) := by field_simp [hne]
            rw [h1]
            have h2 : lam k ≤ lam k / (1 - lam 0) := by
              rw [le_div_iff₀ h1l0]; nlinarith [hnn k]
            linarith
        intro v hv
        have hq0 : (star v ⬝ᵥ ((2 : ℂ) • twoQubitBellDiag μ).mulVec v).re = 0 := by
          rw [Matrix.smul_mulVec, hv, smul_zero, dotProduct_zero, Complex.zero_re]
        have hdn := hdiff.re_dotProduct_nonneg v
        have hln := hdm.1.re_dotProduct_nonneg v
        simp only [Matrix.sub_mulVec, dotProduct_sub, RCLike.re_to_complex, Complex.sub_re] at hdn hln
        exact posSemidef_mulVec_eq_zero_of_quad_eq_zero hdm.1 (by linarith)
      have hq : qRelEnt (twoQubitBellDiag lam) (twoQubitBellDiag μ) =
          lam 0 * log2 α + (1 - lam 0) * log2 β := by
        have hcl := qRelEnt_classical_orthogonal twoQubitBellProj hψ_herm hψ_idem hψ_orth
          (fun k => by rw [hψ_tr k]; simp) lam μ hnn hμ_nn
          (fun k hk => by
            by_cases h0 : k = 0
            · simp [μ, h0]
            · simp only [μ, h0, ↓reduceIte]; exact div_pos hk (by linarith))
        have hEq1 : (∑ k : Fin 4, (((lam k / (twoQubitBellProj k).trace.re : ℝ) : ℂ) • twoQubitBellProj k)) =
            twoQubitBellDiag lam := by
          unfold twoQubitBellDiag; refine Finset.sum_congr rfl fun k _ => by rw [hψ_tr k]; simp
        have hEq2 : (∑ k : Fin 4, (((μ k / (twoQubitBellProj k).trace.re : ℝ) : ℂ) • twoQubitBellProj k)) =
            twoQubitBellDiag μ := by
          unfold twoQubitBellDiag; refine Finset.sum_congr rfl fun k _ => by rw [hψ_tr k]; simp
        rw [hEq1, hEq2] at hcl; rw [hcl]
        rw [Fin.sum_univ_four]
        have h0_pos : 0 < lam 0 := by linarith
        have hterm : ∀ k : Fin 4, k ≠ 0 →
            (if 0 < lam k then lam k * log2 (lam k / μ k) else 0) = lam k * log2 β := fun k hk => by
          by_cases hp : 0 < lam k
          · simp only [hp, ↓reduceIte, μ, hk, ↓reduceIte]
            congr 1; dsimp [β]; field_simp [hp.ne', h1l0.ne']
          · have h0 : lam k = 0 := le_antisymm (not_lt.mp hp) (hnn k)
            simp [hp, h0]
        rw [hterm 1 (by decide), hterm 2 (by decide), hterm 3 (by decide)]
        simp only [h0_pos, ↓reduceIte, μ]
        have hs := hsum; rw [Fin.sum_univ_four] at hs
        have hrat0 : lam 0 / (1 / 2) = α := by dsimp [α]; ring
        have hsum3 : lam 1 * log2 β + lam 2 * log2 β + lam 3 * log2 β = (1 - lam 0) * log2 β := by
          have : lam 1 + lam 2 + lam 3 = 1 - lam 0 := by linarith
          calc _ = (lam 1 + lam 2 + lam 3) * log2 β := by ring
            _ = (1 - lam 0) * log2 β := by rw [this]
        rw [hrat0]; linarith
      rw [← hq]
      exact relEntEntang_le_qRelEnt hdm hσr_SEP hsupp
    -- Compute `(twoQubitBellDiag lam * matLog K).trace.re = lam 0 * log2 α + (1 - lam 0) * log2 β`
    have hlogK : (twoQubitBellDiag lam * matLog K).trace.re = lam 0 * log2 α + (1 - lam 0) * log2 β := by
      have hmatLogK : matLog K = ((log2 α : ℝ) : ℂ) • twoQubitBellProj 0 + ((log2 β : ℝ) : ℂ) • (1 - twoQubitBellProj 0) := by
        rw [hψ0_eq]
        exact matLog_two_proj (maxEntProj_isHermitian 2) (maxEntProj_mul_self 2 (by norm_num)) hα_pos hβ_pos
      rw [hmatLogK]
      unfold twoQubitBellDiag
      rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Fin.sum_univ_four]
      have hterm0 : ((lam 0 : ℂ) • twoQubitBellProj 0 *
          (((log2 α : ℝ) : ℂ) • twoQubitBellProj 0 + ((log2 β : ℝ) : ℂ) • (1 - twoQubitBellProj 0))).trace.re =
          lam 0 * log2 α := by
        rw [Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sub,
          Matrix.mul_one, hψ_idem 0, sub_self, smul_zero, add_zero, Matrix.trace_smul,
          Matrix.trace_smul, hψ_tr 0, smul_eq_mul, smul_eq_mul, mul_one, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have hterm_other : ∀ k : Fin 4, k ≠ 0 →
          ((lam k : ℂ) • twoQubitBellProj k *
            (((log2 α : ℝ) : ℂ) • twoQubitBellProj 0 + ((log2 β : ℝ) : ℂ) • (1 - twoQubitBellProj 0))).trace.re =
          lam k * log2 β := fun k hk => by
        rw [Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sub,
          Matrix.mul_one, hψ_orth k 0 hk, smul_zero, zero_add, sub_zero, Matrix.trace_smul,
          Matrix.trace_smul, hψ_tr k, smul_eq_mul, smul_eq_mul, mul_one, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [hterm0, hterm_other 1 (by decide), hterm_other 2 (by decide), hterm_other 3 (by decide)]
      have hs := hsum; rw [Fin.sum_univ_four] at hs
      have hsum3 : lam 1 * log2 β + lam 2 * log2 β + lam 3 * log2 β = (1 - lam 0) * log2 β := by
        have : lam 1 + lam 2 + lam 3 = 1 - lam 0 := by linarith
        calc _ = (lam 1 + lam 2 + lam 3) * log2 β := by ring
          _ = (1 - lam 0) * log2 β := by rw [this]
      linarith
    have h1 := peeling_single hK_adm hz
    rw [hm1, hlogK] at h1
    have h2 := peeling_reg_single hK_adm hz
    rw [hm1, hlogK] at h2
    exact ⟨by linarith, by linarith⟩

end PeelingExamples

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
