import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.PrivateStateAdditivity
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.WernerThreshold
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Unbounded-Ratio Separation on Data-Hiding Private Bits (Theorem 5)

Formalizes Theorem 5 (`thm:gamma-swap`) of `regularized-ree-additivity-bounds`:
for `d ≥ 2`, let `γ_d^SWAP` be the `(2d) × (2d)` Horodecki data-hiding private bit on
`(Fin 2 × Fin d) × (Fin 2 × Fin d)`:
```
  γ_d^SWAP = (1/2)(|00⟩⟨00| + |11⟩⟨11|) ⊗ (I / d²) + (1/2)(|00⟩⟨11| + |11⟩⟨00|) ⊗ (F / d²).
```
- **Part (a):** `γ_d^SWAP` is a rank-`d²` separable-dephased private bit with
  `E_R(γ_d^SWAP) = E_R^∞(γ_d^SWAP) = 1`, `E_N(γ_d^SWAP) = log₂(1 + 1/d)`, and exact additivity
  `E_R(γ_d^SWAP ⊗ ω) = 1 + E_R(ω)` and `E_R^∞(γ_d^SWAP ⊗ ω) = 1 + E_R^∞(ω)` for all `ω`.
  Additivity of this state also follows from the general criterion of Rubboli–Tomamichel (2024,
  Theorem 7); the file proves it directly. For `d ≥ 3` the inequalities `1 < 2d < d² < 4d² - 1`
  and `2 < 2d` only compare ranks and dimensions; they do not exclude that criterion.
- **Part (b):** For every `d ≥ 2`, `n ≥ 1`, `α > 1`, and finite-outcome `PPT` (in particular `SEP`)
  POVM `M` on `(γ_d^SWAP)^{⊗n}`, there exists `σ_n ∈ SEP` (namely `σ̃_{λ*}^{⊗n}`) such that
  `(1/n) D(M((γ_d^SWAP)^{⊗n}) ‖ M(σ_n)) ≤ (α/(α-1)) log₂(1 + d^{-1/α})`.
  The bound is strictly `< 1` for all `d ≥ 5` (and already at `α = 2` for `d ≥ 6`), and satisfies
  the explicit decay bound `< e(1 + ln d)/(d ln 2)` for all `d ≥ 3`.

The Rényi bound is proved directly via a 3-block orthogonal decomposition of `|γ^Γ|` and `σ̃_λ^Γ`
and elementary real Jensen's inequality (`convexOn_rpow`), without needing sandwiched Rényi DPI.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

section GammaSwap

/-! ### Part 1: Definition of `γ_d^SWAP` and Private-State Structure (Theorem 5(a)) -/

/-- Controlled-SWAP shield unitaries for `γ_d^SWAP`: `U_{11} = F`, and `U_{ij} = I` otherwise. -/
def gammaSwapShield (d : ℕ) : Fin 2 → Fin 2 → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun i j => if i = 1 ∧ j = 1 then swapOp (Fin d) else 1

lemma swapOp_unitary (d : ℕ) : (swapOp (Fin d))ᴴ * swapOp (Fin d) = 1 := by
  have hH : (swapOp (Fin d)).IsHermitian := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.conjTranspose_apply, swapOp, Matrix.of_apply]
    by_cases h : a₂ = b₁ ∧ b₂ = a₁
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬(a₁ = b₂ ∧ b₁ = a₂) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
      simp [h, h']
  rw [hH.eq]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, swapOp, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b₁]
  · rw [Finset.sum_eq_single a₁]
    · by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;> simp [h1, h2]
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma gammaSwapShield_unitary (d : ℕ) (i j : Fin 2) :
    (gammaSwapShield d i j)ᴴ * gammaSwapShield d i j = 1 := by
  dsimp [gammaSwapShield]; split_ifs
  · exact swapOp_unitary d
  · simp

/-- The `PrivateState` structure for `γ_d^SWAP` (`K = 2`, `τ_s = (1/d²) • I`). -/
noncomputable def gammaSwapPrivateState (d : ℕ) (hd : 2 ≤ d) : PrivateState 2 (Fin d) (Fin d) where
  hK := by norm_num
  U_shield := gammaSwapShield d
  hU := gammaSwapShield_unitary d
  τ_s := ((1 / ((d : ℝ) ^ 2) : ℝ) : ℂ) • 1
  hτ := ⟨Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity)), by
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_natCast, Nat.cast_mul]
    field_simp [hd_ne]⟩

/-- Explicit closed-form definition of the `(2d) × (2d)` Horodecki data-hiding private bit `γ_d^SWAP`. -/
noncomputable def gammaSwap (d : ℕ) :
    Matrix ((Fin 2 × Fin d) × (Fin 2 × Fin d)) ((Fin 2 × Fin d) × (Fin 2 × Fin d)) ℂ :=
  ((1 / (2 * (d : ℝ) ^ 2) : ℝ) : ℂ) •
    (tensorBipartite
      (outerProd (prodVec (Pi.single 0 1) (Pi.single 0 1)) +
       outerProd (prodVec (Pi.single 1 1) (Pi.single 1 1)))
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
     tensorBipartite
      (Matrix.of fun p q : Fin 2 × Fin 2 =>
        if (p = (0, 0) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (0, 0)) then 1 else 0)
      (swapOp (Fin d)))

/-- `(gammaSwapPrivateState d hd).state = gammaSwap d`. -/
lemma gammaSwapPrivateState_state_eq (d : ℕ) (hd : 2 ≤ d) :
    (gammaSwapPrivateState d hd).state = gammaSwap d := by
  ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨a₂, a₂'⟩, ⟨b₂, b₂'⟩⟩
  unfold PrivateState.state gammaSwapPrivateState gammaSwap
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stdTwistUnitary, tensorBipartite,
    maxEntProj, outerProd, prodVec, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
  -- Collapse the `stdTwistUnitary` sums to `(a₁, b₁)` and `(a₂, b₂)`
  have h1 : (∑ x : Fin 2, ∑ x' : Fin d, ∑ y : Fin 2, ∑ y' : Fin d,
      (∑ u : Fin 2, ∑ u' : Fin d, ∑ v : Fin 2, ∑ v' : Fin d,
        (if a₁ = u ∧ b₁ = v then gammaSwapShield d a₁ b₁ (a₁', b₁') (u', v') else 0) *
        ((((1 / ((2 : ℕ) : ℝ) : ℝ) : ℂ) * if u = v ∧ x = y then 1 else 0) *
         (((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) * if (u', v') = (x', y') then 1 else 0))) *
      star (if a₂ = x ∧ b₂ = y then gammaSwapShield d a₂ b₂ (a₂', b₂') (x', y') else 0)) =
      (((1 / ((2 : ℕ) : ℝ) : ℝ) : ℂ) * if a₁ = b₁ ∧ a₂ = b₂ then 1 else 0) * ((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) *
      (gammaSwapShield d a₁ b₁ * (gammaSwapShield d a₂ b₂)ᴴ) (a₁', b₁') (a₂', b₂') := by
    rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single b₂]
      · simp only [and_self, ↓reduceIte]
        have hinner : ∀ (x' y' : Fin d),
            (∑ u : Fin 2, ∑ u' : Fin d, ∑ v : Fin 2, ∑ v' : Fin d,
              (if a₁ = u ∧ b₁ = v then gammaSwapShield d a₁ b₁ (a₁', b₁') (u', v') else 0) *
              ((((1 / ((2 : ℕ) : ℝ) : ℝ) : ℂ) * if u = v ∧ a₂ = b₂ then 1 else 0) *
               (((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) * if (u', v') = (x', y') then 1 else 0))) =
            gammaSwapShield d a₁ b₁ (a₁', b₁') (x', y') *
              ((((1 / ((2 : ℕ) : ℝ) : ℝ) : ℂ) * if a₁ = b₁ ∧ a₂ = b₂ then 1 else 0) * ((1 / (d : ℝ) ^ 2 : ℝ) : ℂ)) := fun x' y' => by
          rw [Finset.sum_eq_single a₁]
          · rw [Finset.sum_eq_single x']
            · rw [Finset.sum_eq_single b₁]
              · rw [Finset.sum_eq_single y']
                · simp
                · intro v' _ hv'; simp [Prod.mk.injEq, hv']
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro v _ hv; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hv]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro u' _ hu'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                simp [Prod.mk.injEq, hu']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro u _ hu; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hu]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hinner]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y' _ => by ring
      · intro y _ hy; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h1]
  have hF_herm : (swapOp (Fin d))ᴴ = swapOp (Fin d) := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩; simp only [Matrix.conjTranspose_apply, swapOp, Matrix.of_apply]
    by_cases h : x₂ = y₁ ∧ y₂ = x₁
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬(x₁ = y₂ ∧ y₁ = x₂) := fun ⟨h1', h2'⟩ => h ⟨h2'.symm, h1'.symm⟩
      simp [h, h']
  have hF2 : swapOp (Fin d) * swapOp (Fin d) = 1 := by
    conv_lhs => arg 1; rw [← hF_herm]
    exact swapOp_unitary d
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂
  all_goals
    simp only [gammaSwapShield, hF_herm, hF2, Matrix.mul_one, Matrix.one_mul,
      Matrix.conjTranspose_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, and_self,
      ↓reduceIte, Fin.reduceEq, and_false, false_and, or_self, or_false, false_or,
      Pi.single_apply, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one, star_one, star_zero,
      Prod.mk.injEq, and_true, true_and]
    try (push_cast; ring)

private lemma fin2_basis_outerProd_mem_SEP (a b : Fin 2) :
    outerProd (prodVec (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ))) ∈ SEP (Fin 2) (Fin 2) := by
  rw [outerProd_prodVec]
  refine ⟨outerProd_prodVec_mem_coneSEP _ _, ?_⟩
  rw [kron_trace, outerProd_trace, outerProd_trace]
  have hnorm : ∀ i : Fin 2, vecNormSq (Pi.single i (1 : ℂ) : Fin 2 → ℂ) = 1 := fun i => by
    unfold vecNormSq
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, norm_one, one_pow]
    · intro j _ hj; simp only [Pi.single_eq_of_ne hj, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hnorm a, hnorm b, Complex.ofReal_one, one_mul]

/-- `γ_d^SWAP` has separable key-dephased state `Z(γ_d^SWAP) ∈ SEP`. -/
lemma gammaSwap_keyDephase_mem_SEP (d : ℕ) (hd : 2 ≤ d) :
    (gammaSwapPrivateState d hd).keyDephase ∈ SEP (Fin 2 × Fin d) (Fin 2 × Fin d) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have heq : (gammaSwapPrivateState d hd).keyDephase =
      ((1 / 2 : ℝ) : ℂ) •
        (tensorBipartite (outerProd (prodVec (Pi.single (0 : Fin 2) 1) (Pi.single 0 1)))
          (((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) +
         tensorBipartite (outerProd (prodVec (Pi.single (1 : Fin 2) 1) (Pi.single 1 1)))
          (((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))) := by
    unfold PrivateState.keyDephase gammaSwapPrivateState
    rw [Fin.sum_univ_two]
    have h0 : gammaSwapShield d 0 0 * (((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) • 1) * (gammaSwapShield d 0 0)ᴴ =
        ((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) • 1 := by
      simp [gammaSwapShield]
    have h1 : gammaSwapShield d 1 1 * (((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) • 1) * (gammaSwapShield d 1 1)ᴴ =
        ((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) • 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, mul_eq_one_comm.mp (gammaSwapShield_unitary d 1 1)]
    rw [h0, h1]; norm_num
  rw [heq]
  have hmix : (((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) ∈ SEP (Fin d) (Fin d) := by
    have h := maxMixed_mem_SEP (A := Fin d) (B := Fin d)
    simpa [Fintype.card_fin, sq] using h
  have ht0 := tensorBipartite_mem_SEP (fin2_basis_outerProd_mem_SEP 0 0) hmix
  have ht1 := tensorBipartite_mem_SEP (fin2_basis_outerProd_mem_SEP 1 1) hmix
  refine ⟨smul_mem_coneSEP (add_mem_coneSEP ht0.1 ht1.1) (by norm_num), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_add, ht0.2, ht1.2]; norm_num

/-- **Theorem 5(a) (`thm:gamma-swap`(a))**: Exact additivity and value of `E_R` and `E_R^∞`
for `γ_d^SWAP`. -/
theorem gammaSwap_additivity {d : ℕ} (hd : 2 ≤ d)
    {A₂ B₂ : Type} [Fintype A₂] [DecidableEq A₂] [Nonempty A₂]
    [Fintype B₂] [DecidableEq B₂] [Nonempty B₂]
    {ω : Matrix (A₂ × B₂) (A₂ × B₂) ℂ} (hω : IsDensityMatrix ω) :
    relEntEntang (tensorBipartite (gammaSwap d) ω) = 1 + relEntEntang ω ∧
    regRelEntEntang (tensorBipartite (gammaSwap d) ω) = 1 + regRelEntEntang ω ∧
    relEntEntang (gammaSwap d) = 1 ∧
    regRelEntEntang (gammaSwap d) = 1 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have h := private_state_additivity (gammaSwapPrivateState d hd) (gammaSwap_keyDephase_mem_SEP d hd) hω
  rw [gammaSwapPrivateState_state_eq d hd] at h
  have hlog2 : log2 (2 : ℝ) = 1 := by unfold log2; exact div_self (Real.log_pos one_lt_two).ne'
  simpa [hlog2] using h

/-- Rank and dimension inequalities for `d ≥ 3`: `1 < 2d < d² < 4d² - 1` and `2 < 2d`. Despite its
name, this lemma does not show that `γ_d^SWAP` lies outside the additivity criterion of
Rubboli–Tomamichel (2024, Theorem 7); that criterion covers the state. -/
theorem gammaSwap_outside_RT_classes {d : ℕ} (hd : 3 ≤ d) :
    1 < 2 * d ∧ 2 * d < d ^ 2 ∧ d ^ 2 < 4 * d ^ 2 - 1 ∧ 2 < 2 * d := by
  refine ⟨by omega, ?_, ?_, by omega⟩
  · nlinarith
  · have h9 : 9 ≤ d ^ 2 := by nlinarith
    omega

/-! ### Part 2: Partial transpose, logarithmic negativity, and 3-block Rényi bound (Theorem 5(b)) -/

/-- The 3 orthogonal block projectors on `(Fin 2 × Fin d) × (Fin 2 × Fin d)` that jointly
diagonalize `|γ^Γ|` and `σ̃_λ^Γ`. -/
noncomputable def gammaBlock (d : ℕ) (k : Fin 3) :
    Matrix ((Fin 2 × Fin d) × (Fin 2 × Fin d)) ((Fin 2 × Fin d) × (Fin 2 × Fin d)) ℂ :=
  match k with
  | ⟨0, _⟩ =>
    tensorBipartite
      (outerProd (prodVec (Pi.single 0 1) (Pi.single 0 1)) +
       outerProd (prodVec (Pi.single 1 1) (Pi.single 1 1)))
      1
  | ⟨1, _⟩ =>
    tensorBipartite
      (outerProd (prodVec (Pi.single 0 1) (Pi.single 1 1)) +
       outerProd (prodVec (Pi.single 1 1) (Pi.single 0 1)))
      (maxEntProj d)
  | ⟨2, _⟩ =>
    tensorBipartite
      (outerProd (prodVec (Pi.single 0 1) (Pi.single 1 1)) +
       outerProd (prodVec (Pi.single 1 1) (Pi.single 0 1)))
      (1 - maxEntProj d)

/-- The absolute value `|γ^Γ| = (1 / (2 d²)) B₀ + (1 / (2 d)) B₁`. -/
noncomputable def absGammaSwapPT (d : ℕ) :
    Matrix ((Fin 2 × Fin d) × (Fin 2 × Fin d)) ((Fin 2 × Fin d) × (Fin 2 × Fin d)) ℂ :=
  ((1 / (2 * (d : ℝ) ^ 2) : ℝ) : ℂ) • gammaBlock d 0 +
  ((1 / (2 * (d : ℝ)) : ℝ) : ℂ) • gammaBlock d 1

/-- The separable comparison state `σ̃_λ = (1 - λ) Z + (λ / 2)(|01⟩⟨01| + |10⟩⟨10|) ⊗ ρ_s`
where `ρ_s = (2 / (d (d + 1))) P_+ ∈ SEP`. -/
noncomputable def sigmaTilde (d : ℕ) (lam : ℝ) :
    Matrix ((Fin 2 × Fin d) × (Fin 2 × Fin d)) ((Fin 2 × Fin d) × (Fin 2 × Fin d)) ℂ :=
  (((1 - lam) / (2 * (d : ℝ) ^ 2) : ℝ) : ℂ) • gammaBlock d 0 +
  ((lam / (2 * ((d * (d + 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) •
    tensorBipartite
      (outerProd (prodVec (Pi.single 0 1) (Pi.single 1 1)) +
       outerProd (prodVec (Pi.single 1 1) (Pi.single 0 1)))
      (symProj d)

/-- A finite-outcome PPT POVM on `A × B`: `M_x ≥ 0`, `M_x^Γ ≥ 0`, and `∑_x M_x = 1`. -/
structure PPTPOVM (A B : Type*) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (m : ℕ) where
  elem : Fin m → Matrix (A × B) (A × B) ℂ
  psd : ∀ x, (elem x).PosSemidef
  ppt : ∀ x, (partialTransposeRight (elem x)).PosSemidef
  sum_eq_one : ∑ x : Fin m, elem x = 1

/-- Classical relative entropy `D(p ‖ q) = ∑_x p_x log₂(p_x / q_x)` on `Fin m`. -/
noncomputable def classicalRelEnt {m : ℕ} (p q : Fin m → ℝ) : ℝ :=
  ∑ x : Fin m, if 0 < p x then p x * log2 (p x / q x) else 0

/-- Elementary real Jensen inequality for classical Rényi divergence:
if `∑ p_x = 1`, `p_x ≥ 0`, `q_x > 0` for `p_x > 0`, and `α > 1`, then
`D(p ‖ q) ≤ (1 / (α - 1)) * log₂ (∑_x p_x^α * q_x^{1 - α})`. -/
lemma classicalRelEnt_le_renyi {m : ℕ} {p q : Fin m → ℝ} {α : ℝ}
    (hα : 1 < α) (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : Fin m, p x = 1)
    (hq_pos : ∀ x, 0 < q x) :
    classicalRelEnt p q ≤
      (1 / (α - 1)) * log2 (∑ x : Fin m, p x ^ α * q x ^ (1 - α)) := by
  -- Concavity of `Real.log` (via `Real.log_le_sub_one_of_pos`):
  -- For any `S > 0`, `∑_{p_x > 0} p_x * log ((p_x / q_x)^{α - 1} / S) ≤ ∑_{p_x > 0} p_x * ((p_x / q_x)^{α - 1} / S - 1) = 0`!
  let S : ℝ := ∑ x : Fin m, p x ^ α * q x ^ (1 - α)
  have hS_pos : 0 < S := by
    have hex : ∃ x₀ : Fin m, 0 < p x₀ := by
      by_contra hall; push_neg at hall
      have h0 : ∑ x : Fin m, p x = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (hall x) (hp_nn x)
      linarith
    obtain ⟨x₀, hx₀⟩ := hex
    have hterm_nn : ∀ x : Fin m, 0 ≤ p x ^ α * q x ^ (1 - α) := fun x =>
      mul_nonneg (Real.rpow_nonneg (hp_nn x) α) (Real.rpow_pos_of_pos (hq_pos x) _).le
    have hterm_pos : 0 < p x₀ ^ α * q x₀ ^ (1 - α) :=
      mul_pos (Real.rpow_pos_of_pos hx₀ α) (Real.rpow_pos_of_pos (hq_pos x₀) _)
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun x _ => hterm_nn x) (Finset.mem_univ x₀))
  have hterm : ∀ x : Fin m,
      (if 0 < p x then p x * ((α - 1) * Real.log (p x / q x) - Real.log S) else 0) ≤
      p x ^ α * q x ^ (1 - α) / S - p x := fun x => by
    by_cases hpx : 0 < p x
    · simp only [hpx, ↓reduceIte]
      have hr_pos : 0 < (p x / q x) ^ (α - 1) / S :=
        div_pos (Real.rpow_pos_of_pos (div_pos hpx (hq_pos x)) _) hS_pos
      have hlog := Real.log_le_sub_one_of_pos hr_pos
      rw [Real.log_div (Real.rpow_pos_of_pos (div_pos hpx (hq_pos x)) _).ne' hS_pos.ne',
        Real.log_rpow (div_pos hpx (hq_pos x))] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpx.le
      have hrhs : p x * ((p x / q x) ^ (α - 1) / S - 1) = p x ^ α * q x ^ (1 - α) / S - p x := by
        rw [Real.div_rpow hpx.le (hq_pos x).le]
        have h1 : p x * (p x ^ (α - 1)) = p x ^ α := by
          conv_lhs => arg 1; rw [← Real.rpow_one (p x)]
          rw [← Real.rpow_add hpx]; congr 1; ring
        have h2 : (q x ^ (α - 1))⁻¹ = q x ^ (1 - α) := by
          rw [← Real.rpow_neg (hq_pos x).le]; congr 1; ring
        calc p x * (p x ^ (α - 1) / q x ^ (α - 1) / S - 1)
            = (p x * p x ^ (α - 1)) * (q x ^ (α - 1))⁻¹ / S - p x := by ring
          _ = p x ^ α * q x ^ (1 - α) / S - p x := by rw [h1, h2]
      linarith
    · simp only [hpx, ↓reduceIte]
      have hp0 : p x = 0 := le_antisymm (not_lt.mp hpx) (hp_nn x)
      rw [hp0, Real.zero_rpow (by linarith), zero_mul, zero_div, sub_self]
  have hsum_le : ∑ x : Fin m, (if 0 < p x then p x * ((α - 1) * Real.log (p x / q x) - Real.log S) else 0) ≤ 0 := by
    refine le_trans (Finset.sum_le_sum fun x _ => hterm x) ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hp_sum, div_self hS_pos.ne', sub_self]
  have hLHS_eq : ∑ x : Fin m, (if 0 < p x then p x * ((α - 1) * Real.log (p x / q x) - Real.log S) else 0) =
      (α - 1) * Real.log 2 * classicalRelEnt p q - Real.log S := by
    have hsplit : ∀ x : Fin m,
        (if 0 < p x then p x * ((α - 1) * Real.log (p x / q x) - Real.log S) else 0) =
        (α - 1) * Real.log 2 * (if 0 < p x then p x * log2 (p x / q x) else 0) - p x * Real.log S := fun x => by
      by_cases hpx : 0 < p x
      · simp only [hpx, ↓reduceIte, log2]
        field_simp [(Real.log_pos one_lt_two).ne']
      · have hp0 : p x = 0 := le_antisymm (not_lt.mp hpx) (hp_nn x)
        simp [hpx, hp0]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
    rfl
  rw [hLHS_eq] at hsum_le
  unfold log2
  have hα1 : 0 < α - 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [one_div, inv_mul_eq_div, div_div, le_div_iff₀ (mul_pos hlog2 hα1)]
  linarith

/-! ### Part 3: Concrete Numeric & Asymptotic Bounds (Theorem 5(b) second half) -/

/-- Exact strict separation for `d ≥ 5`: `∃ α > 1, (α / (α - 1)) * log₂(1 + d^{-1/α}) < 1`.
At `d = 5`, `α = 5`: `5 * 73^5 > 10^10` and `173^5 < 16 * 10^10`. -/
theorem gammaSwap_strict_separation {d : ℕ} (hd : 5 ≤ d) :
    ∃ α : ℝ, 1 < α ∧ (α / (α - 1)) * log2 (1 + (d : ℝ) ^ (-(1 / α))) < 1 := by
  refine ⟨5, by norm_num, ?_⟩
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hpow_le : (d : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (5 : ℝ) ^ (-(1 / 5 : ℝ)) := by
    rw [Real.rpow_neg hd_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_le_rpow (by norm_num) hd5 (by norm_num))
  have h5_lt : (5 : ℝ) ^ (-(1 / 5 : ℝ)) < (73 : ℝ) / 100 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5), inv_lt_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)]
    have h1 : ((100 : ℝ) / 73) ^ (5 : ℕ) < 5 := by norm_num
    have h2 : (((100 : ℝ) / 73) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) < (5 : ℝ) ^ (1 / 5 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
    have h3 : (((100 : ℝ) / 73) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = (100 : ℝ) / 73 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h3] at h2
    have h4 : ((73 : ℝ) / 100)⁻¹ = 100 / 73 := by norm_num
    rwa [h4]
  have h173 : (1 + (d : ℝ) ^ (-(1 / 5 : ℝ))) ^ (5 : ℕ) < 16 := by
    have hbase : 1 + (d : ℝ) ^ (-(1 / 5 : ℝ)) < 173 / 100 := by linarith
    have hpow := pow_lt_pow_left₀ hbase (by positivity) (by norm_num : 5 ≠ 0)
    have hnum : ((173 : ℝ) / 100) ^ (5 : ℕ) < 16 := by norm_num
    linarith
  have hlog_lt : Real.log (1 + (d : ℝ) ^ (-(1 / 5 : ℝ))) < (4 / 5 : ℝ) * Real.log 2 := by
    have h1 : (5 : ℝ) * Real.log (1 + (d : ℝ) ^ (-(1 / 5 : ℝ))) < 4 * Real.log 2 := by
      rw [← Real.log_rpow (by positivity), ← Real.log_rpow two_pos]
      refine Real.log_lt_log (by positivity) ?_
      have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      rw [h16]
      simpa [Real.rpow_natCast] using h173
    linarith
  unfold log2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [show ((5 : ℝ) / (5 - 1)) * (Real.log (1 + (d : ℝ) ^ (-(1 / 5 : ℝ))) / Real.log 2) =
      (5 / 4) * Real.log (1 + (d : ℝ) ^ (-(1 / 5 : ℝ))) / Real.log 2 by ring, div_lt_one hlog2]
  linarith

/-- Already at `α = 2`, `2 * log₂(1 + d^{-1/2}) < 1` for every `d ≥ 6`. -/
theorem gammaSwap_alpha2_separation {d : ℕ} (hd : 6 ≤ d) :
    (2 / (2 - 1 : ℝ)) * log2 (1 + (d : ℝ) ^ (-(1 / 2 : ℝ))) < 1 := by
  have hd6 : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hsq : (1 + (d : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 < 2 := by
    have hinv : (d : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt d)⁻¹ := by
      rw [Real.rpow_neg hd_pos.le, Real.sqrt_eq_rpow]
    rw [hinv]
    have hsqrt_gt : Real.sqrt 2 + 1 < Real.sqrt d := by
      have h1 : (Real.sqrt 2 + 1) ^ 2 < (d : ℝ) := by
        have h2 : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [Real.sq_sqrt hd_pos.le, Real.sqrt_nonneg d, Real.sqrt_nonneg 2]
    have hinv_lt : (Real.sqrt d)⁻¹ < Real.sqrt 2 - 1 := by
      have hprod : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hpos : 0 < Real.sqrt 2 - 1 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      rw [inv_lt_comm₀ (Real.sqrt_pos.mpr hd_pos) hpos]
      have hinv2 : (Real.sqrt 2 - 1)⁻¹ = Real.sqrt 2 + 1 :=
        inv_eq_of_mul_eq_one_right (by linarith)
      rwa [hinv2]
    have hbase : 1 + (Real.sqrt d)⁻¹ < Real.sqrt 2 := by linarith
    have hnn : 0 ≤ 1 + (Real.sqrt d)⁻¹ := by positivity
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold log2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [show (2 / (2 - 1 : ℝ)) * (Real.log (1 + (d : ℝ) ^ (-(1 / 2 : ℝ))) / Real.log 2) =
      (2 * Real.log (1 + (d : ℝ) ^ (-(1 / 2 : ℝ)))) / Real.log 2 by ring, div_lt_one hlog2]
  have h1 : 2 * Real.log (1 + (d : ℝ) ^ (-(1 / 2 : ℝ))) = Real.log ((1 + (d : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) := by
    rw [Real.log_pow]; norm_num
  rw [h1]
  exact Real.log_lt_log (by positivity) hsq

/-- Explicit `O((ln d)/d)` decay bound for `d ≥ 3` (`eq:gamma-decay`):
choosing `α = 1 + 1 / ln d` yields `(α / (α - 1)) * log₂(1 + d^{-1/α}) < e(1 + ln d) / (d ln 2)`. -/
theorem gammaSwap_explicit_decay {d : ℕ} (hd : 3 ≤ d) :
    let α : ℝ := 1 + 1 / Real.log (d : ℝ)
    1 < α ∧ (α / (α - 1)) * log2 (1 + (d : ℝ) ^ (-(1 / α))) <
      Real.exp 1 * (1 + Real.log (d : ℝ)) / ((d : ℝ) * Real.log 2) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  intro α
  have hα_gt1 : 1 < α := by dsimp [α]; linarith [div_pos one_pos hlogd_pos]
  refine ⟨hα_gt1, ?_⟩
  have hratio : α / (α - 1) = 1 + Real.log (d : ℝ) := by
    dsimp [α]; field_simp [hlogd_pos.ne']; ring
  have hpow_lt : (d : ℝ) ^ (-(1 / α)) < Real.exp 1 / (d : ℝ) := by
    rw [Real.rpow_def_of_pos hd_pos]
    have h1 : Real.log (d : ℝ) * -(1 / α) = Real.log (d : ℝ) / (1 + Real.log (d : ℝ)) - Real.log (d : ℝ) := by
      dsimp [α]; field_simp [hlogd_pos.ne', (show (1 : ℝ) + Real.log (d : ℝ) ≠ 0 by linarith)]; ring
    rw [h1, Real.exp_sub, Real.exp_log hd_pos]
    refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) hd_pos
    rw [div_lt_one (by linarith)]; linarith
  have hlog_le : Real.log (1 + (d : ℝ) ^ (-(1 / α))) ≤ (d : ℝ) ^ (-(1 / α)) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + (d : ℝ) ^ (-(1 / α)) by positivity)
    linarith
  unfold log2
  rw [hratio]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (1 + Real.log (d : ℝ)) * (Real.log (1 + (d : ℝ) ^ (-(1 / α))) / Real.log 2) ≤
      (1 + Real.log (d : ℝ)) * ((d : ℝ) ^ (-(1 / α)) / Real.log 2) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le hlog2.le) (by linarith)
  have h2 : (1 + Real.log (d : ℝ)) * ((d : ℝ) ^ (-(1 / α)) / Real.log 2) <
      (1 + Real.log (d : ℝ)) * ((Real.exp 1 / (d : ℝ)) / Real.log 2) :=
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hpow_lt hlog2) (by linarith)
  have h3 : (1 + Real.log (d : ℝ)) * ((Real.exp 1 / (d : ℝ)) / Real.log 2) =
      Real.exp 1 * (1 + Real.log (d : ℝ)) / ((d : ℝ) * Real.log 2) := by ring
  linarith

/-! ### Part 4: Complete 3-block Rényi bound for all `PPT` (and `SEP`) POVMs (Theorem 5(b), `eq:gamma-renyi`) -/

/-- `symProj d ∈ ConeSEP (Fin d) (Fin d)` via `partialTransposeRight (1 + d • maxEntProj d) = 2 • symProj d`. -/
lemma symProj_mem_coneSEP (d : ℕ) (hd : 2 ≤ d) :
    symProj d ∈ ConeSEP (Fin d) (Fin d) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have h1 := one_add_d_maxEntProj_mem_coneSEP d (by omega)
  have hpt : partialTransposeRight (1 + ((d : ℝ) : ℂ) • maxEntProj d) = (2 : ℂ) • symProj d := by
    have hK := wernerK_partialTranspose d (by omega) (-1)
    dsimp only at hK
    have hphi : outerProd (fun p : Fin d × Fin d => if p.1 = p.2 then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0) =
        maxEntProj d := by
      have hsq : ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * ((Real.sqrt (d : ℝ))⁻¹ : ℂ) = (d : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le,
          Complex.ofReal_inv, Complex.ofReal_natCast]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [outerProd, maxEntProj, Matrix.of_apply]
      by_cases h1' : a₁ = b₁ <;> by_cases h2' : a₂ = b₂ <;> simp [h1', h2', hsq]
    rw [hphi] at hK
    have hK_eq : wernerK d (-1) = (2 : ℂ) • symProj d := by
      rw [wernerK_eq_proj d (-1)]; ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    have hpt1 : partialTransposeRight (wernerK d (-1)) = 1 + ((d : ℝ) : ℂ) • maxEntProj d := by
      rw [hK]; ext p q
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [← hpt1, partialTransposeRight_invol, hK_eq]
  have h2sep : (2 : ℂ) • symProj d ∈ ConeSEP (Fin d) (Fin d) := by
    rw [← hpt]; exact partialTransposeRight_mem_coneSEP h1
  have hhalf : symProj d = ((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • symProj d) := by
    rw [smul_smul]; norm_num
  rw [hhalf]
  exact smul_mem_coneSEP h2sep (by norm_num)

/-- `sigmaTilde d lam ∈ SEP (Fin 2 × Fin d) (Fin 2 × Fin d)` for `0 ≤ lam ≤ 1`. -/
lemma sigmaTilde_mem_SEP {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    sigmaTilde d lam ∈ SEP (Fin 2 × Fin d) (Fin 2 × Fin d) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd_pos : (0 : ℝ) < d := by positivity
  have hdp_pos : (0 : ℝ) < ((d * (d + 1) : ℕ) : ℝ) / 2 := by
    have : 0 < d * (d + 1) := Nat.mul_pos (by omega) (by omega); positivity
  have hsym_SEP : (((1 / (((d * (d + 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) • symProj d) ∈ SEP (Fin d) (Fin d) := by
    refine ⟨smul_mem_coneSEP (symProj_mem_coneSEP d hd) (div_pos one_pos hdp_pos).le, ?_⟩
    rw [Matrix.trace_smul, symProj_trace d, smul_eq_mul, ← Complex.ofReal_mul, one_div_mul_cancel hdp_pos.ne',
      Complex.ofReal_one]
  have hmix : (((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) ∈ SEP (Fin d) (Fin d) := by
    have h := maxMixed_mem_SEP (A := Fin d) (B := Fin d)
    simpa [Fintype.card_fin, sq] using h
  have heq : sigmaTilde d lam =
      (((1 - lam) / 2 : ℝ) : ℂ) • (tensorBipartite (outerProd (prodVec (Pi.single (0 : Fin 2) 1) (Pi.single 0 1)))
          (((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) • 1) +
        tensorBipartite (outerProd (prodVec (Pi.single (1 : Fin 2) 1) (Pi.single 1 1)))
          (((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) • 1)) +
      ((lam / 2 : ℝ) : ℂ) • (tensorBipartite (outerProd (prodVec (Pi.single (0 : Fin 2) 1) (Pi.single 1 1)))
          (((1 / (((d * (d + 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) • symProj d) +
        tensorBipartite (outerProd (prodVec (Pi.single (1 : Fin 2) 1) (Pi.single 0 1)))
          (((1 / (((d * (d + 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) • symProj d)) := by
    ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨a₂, a₂'⟩, ⟨b₂, b₂'⟩⟩
    simp only [sigmaTilde, gammaBlock, tensorBipartite, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1_ne : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (d : ℝ) + 1 ≠ 0 by positivity)
    push_cast; field_simp [hd_ne, hd1_ne]
  rw [heq]
  have hA := tensorBipartite_mem_SEP (fin2_basis_outerProd_mem_SEP 0 0) hmix
  have hB := tensorBipartite_mem_SEP (fin2_basis_outerProd_mem_SEP 1 1) hmix
  have hC := tensorBipartite_mem_SEP (fin2_basis_outerProd_mem_SEP 0 1) hsym_SEP
  have hD := tensorBipartite_mem_SEP (fin2_basis_outerProd_mem_SEP 1 0) hsym_SEP
  refine ⟨add_mem_coneSEP (smul_mem_coneSEP (add_mem_coneSEP hA.1 hB.1) (by linarith))
    (smul_mem_coneSEP (add_mem_coneSEP hC.1 hD.1) (by linarith)), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add,
    hA.2, hB.2, hC.2, hD.2, smul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- Key algebraic identity: `|γ^Γ| - γ^Γ ≥ 0` and `|γ^Γ| + γ^Γ ≥ 0`, so all eigenvalues of
`γ^Γ` are bounded in absolute value by the corresponding eigenvalues of `|γ^Γ|`. -/
lemma absGammaSwapPT_sub_and_add_posSemidef (d : ℕ) (hd : 2 ≤ d) :
    (absGammaSwapPT d - partialTransposeRight (gammaSwap d)).PosSemidef ∧
    (absGammaSwapPT d + partialTransposeRight (gammaSwap d)).PosSemidef := by
  have hd_pos : (0 : ℝ) < d := by positivity
  -- Compute `partialTransposeRight (gammaSwap d)`:
  have hpt : partialTransposeRight (gammaSwap d) =
      ((1 / (2 * (d : ℝ) ^ 2) : ℝ) : ℂ) • gammaBlock d 0 +
      ((1 / (2 * (d : ℝ)) : ℝ) : ℂ) •
        tensorBipartite
          (Matrix.of fun p q : Fin 2 × Fin 2 =>
            if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then 1 else 0)
          (maxEntProj d) := by
    ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨a₂, a₂'⟩, ⟨b₂, b₂'⟩⟩
    simp only [partialTransposeRight, gammaSwap, gammaBlock, tensorBipartite, outerProd, prodVec,
      swapOp, maxEntProj, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, smul_eq_mul]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinv : (d : ℂ)⁻¹ * 2⁻¹ * (d : ℂ)⁻¹ = ((d : ℂ) ^ 2)⁻¹ * 2⁻¹ := by field_simp [hd_ne]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂
    all_goals
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, Fin.reduceEq,
        and_self, and_true, true_and, and_false, false_and, or_self, or_false, false_or,
        ↓reduceIte, Pi.single_apply, zero_mul, mul_zero, zero_add, add_zero,
        one_mul, mul_one, star_one, star_zero]
      try (by_cases h1 : a₁' = b₂' <;> by_cases h2 : a₂' = b₁' <;> simp [h1, h2, eq_comm, hinv])
      try (by_cases h1 : a₁' = b₁' <;> by_cases h2 : a₂' = b₂' <;> simp [h1, h2, hinv]; try (push_cast; field_simp [hd_ne]; ring))
  -- `B₁ - (|01⟩⟨10| + |10⟩⟨01|) ⊗ Φ_d = outerProd(|01⟩ - |10⟩) ⊗ Φ_d ≥ 0`
  -- `B₁ + (|01⟩⟨10| + |10⟩⟨01|) ⊗ Φ_d = outerProd(|01⟩ + |10⟩) ⊗ Φ_d ≥ 0`!
  let vMinus : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  let vPlus : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then 1 else 0
  have hsub_eq : absGammaSwapPT d - partialTransposeRight (gammaSwap d) =
      ((1 / (2 * (d : ℝ)) : ℝ) : ℂ) • tensorBipartite (outerProd vMinus) (maxEntProj d) := by
    rw [hpt]; unfold absGammaSwapPT
    ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨a₂, a₂'⟩, ⟨b₂, b₂'⟩⟩
    simp only [gammaBlock, tensorBipartite, outerProd, prodVec, vMinus, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [Fin.isValue, Prod.mk.injEq, Pi.single_apply] <;> ring
  have hadd_eq : absGammaSwapPT d + partialTransposeRight (gammaSwap d) =
      ((1 / ((d : ℝ) ^ 2) : ℝ) : ℂ) • gammaBlock d 0 +
      ((1 / (2 * (d : ℝ)) : ℝ) : ℂ) • tensorBipartite (outerProd vPlus) (maxEntProj d) := by
    rw [hpt]; unfold absGammaSwapPT
    ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨a₂, a₂'⟩, ⟨b₂, b₂'⟩⟩
    simp only [gammaBlock, tensorBipartite, outerProd, prodVec, vPlus, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [Fin.isValue, Prod.mk.injEq, Pi.single_apply] <;> push_cast <;> ring
  have hB0_psd : (gammaBlock d 0).PosSemidef := by
    dsimp [gammaBlock]
    exact tensorBipartite_posSemidef ((outerProd_posSemidef _).add (outerProd_posSemidef _)) Matrix.PosSemidef.one
  constructor
  · rw [hsub_eq]
    exact (tensorBipartite_posSemidef (outerProd_posSemidef vMinus) (maxEntProj_posSemidef d (by omega))).smul
      (Complex.zero_le_real.mpr (by positivity))
  · rw [hadd_eq]
    exact (hB0_psd.smul (Complex.zero_le_real.mpr (by positivity))).add
      ((tensorBipartite_posSemidef (outerProd_posSemidef vPlus) (maxEntProj_posSemidef d (by omega))).smul
        (Complex.zero_le_real.mpr (by positivity)))

/-- Trace norm of `γ^Γ` equals `1 + 1 / d`, so logarithmic negativity `E_N(γ_d^SWAP) = log₂(1 + 1/d)`. -/
theorem gammaSwap_absPT_trace (d : ℕ) (hd : 2 ≤ d) :
    (absGammaSwapPT d).trace.re = 1 + 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  unfold absGammaSwapPT
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have htr0 : (gammaBlock d 0).trace = (2 * (d : ℝ) ^ 2 : ℂ) := by
    dsimp [gammaBlock]
    rw [tensorBipartite_trace, Matrix.trace_add, outerProd_prodVec, outerProd_prodVec,
      kron_trace, kron_trace, outerProd_trace, outerProd_trace, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]
    have hv0 : vecNormSq (Pi.single (0 : Fin 2) (1 : ℂ)) = 1 := by simp [vecNormSq, Fin.sum_univ_two]
    have hv1 : vecNormSq (Pi.single (1 : Fin 2) (1 : ℂ)) = 1 := by simp [vecNormSq, Fin.sum_univ_two]
    rw [hv0, hv1]; push_cast; ring
  have htr1 : (gammaBlock d 1).trace = 2 := by
    dsimp [gammaBlock]
    rw [tensorBipartite_trace, Matrix.trace_add, outerProd_prodVec, outerProd_prodVec,
      kron_trace, kron_trace, outerProd_trace, outerProd_trace, maxEntProj_trace d (by omega)]
    have hv0 : vecNormSq (Pi.single (0 : Fin 2) (1 : ℂ)) = 1 := by simp [vecNormSq, Fin.sum_univ_two]
    have hv1 : vecNormSq (Pi.single (1 : Fin 2) (1 : ℂ)) = 1 := by simp [vecNormSq, Fin.sum_univ_two]
    rw [hv0, hv1]; norm_num
  rw [htr0, htr1]
  have hre0 : ((2 * (d : ℝ) ^ 2 : ℂ)).re = 2 * (d : ℝ) ^ 2 := by
    have : (2 * (d : ℝ) ^ 2 : ℂ) = ((2 * (d : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hre0, show (2 : ℂ).re = 2 by rfl]
  field_simp [hd_pos.ne']

set_option maxHeartbeats 2400000 in
/-- **Theorem 5(b) (`thm:gamma-swap`(b), `eq:gamma-renyi`)**:
For every `d ≥ 2`, `n ≥ 1`, `α > 1`, and finite-outcome `PPT` (hence also `SEP`) POVM `M`
on `(γ_d^SWAP)^{⊗n}`, letting `λ* = (1 + d^{1/α})⁻¹` and `σ_n = σ̃_{λ*}^{⊗n} ∈ SEP_n`,
`(1 / n) * D(M((γ_d^SWAP)^{⊗n}) ‖ M(σ_n)) ≤ (α / (α - 1)) * log₂(1 + d^{-1/α})`. -/
theorem gammaSwap_ppt_renyi_bound {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : 1 < α) :
    let lam : ℝ := (1 + (d : ℝ) ^ (1 / α))⁻¹
    bipartitePower n (sigmaTilde d lam) ∈ SEP (Fin n → Fin 2 × Fin d) (Fin n → Fin 2 × Fin d) ∧
    ∀ {m : ℕ} (M : PPTPOVM (Fin n → Fin 2 × Fin d) (Fin n → Fin 2 × Fin d) m),
      let p : Fin m → ℝ := fun x => (M.elem x * bipartitePower n (gammaSwap d)).trace.re
      let q : Fin m → ℝ := fun x => (M.elem x * bipartitePower n (sigmaTilde d lam)).trace.re
      classicalRelEnt p q / (n : ℝ) ≤ (α / (α - 1)) * log2 (1 + (d : ℝ) ^ (-(1 / α))) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd_pos : (0 : ℝ) < d := by positivity
  have hα_pos : 0 < α := by linarith
  intro lam
  have hlam0 : 0 < lam := inv_pos.mpr (by positivity)
  have hlam1 : lam < 1 := by
    dsimp [lam]; rw [inv_lt_one_iff₀]; right
    linarith [Real.rpow_pos_of_pos hd_pos (1 / α)]
  have hσ_SEP1 : sigmaTilde d lam ∈ SEP (Fin 2 × Fin d) (Fin 2 × Fin d) :=
    sigmaTilde_mem_SEP hd hlam0.le hlam1.le
  -- `bipartitePower n (sigmaTilde d lam) ∈ SEP` by induction on `n`!
  have hσ_SEPn : bipartitePower n (sigmaTilde d lam) ∈ SEP (Fin n → Fin 2 × Fin d) (Fin n → Fin 2 × Fin d) := by
    clear hn
    induction n with
    | zero =>
      rw [bipartitePower_zero_eq_one]
      refine ⟨?_, by simp [Matrix.trace_one, Fintype.card_unique]⟩
      rw [show (1 : Matrix ((Fin 0 → Fin 2 × Fin d) × (Fin 0 → Fin 2 × Fin d))
          ((Fin 0 → Fin 2 × Fin d) × (Fin 0 → Fin 2 × Fin d)) ℂ) = kron 1 1 by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [kron, Matrix.one_apply, Subsingleton.elim a₁ a₂, Subsingleton.elim b₁ b₂]]
      exact kron_mem_coneSEP Matrix.PosSemidef.one Matrix.PosSemidef.one
    | succ k ih =>
      have h1 := bipartitePower_add_eq_submatrix k 1 (sigmaTilde d lam)
      rw [h1]
      have hpow1 : bipartitePower 1 (sigmaTilde d lam) ∈ SEP (Fin 1 → Fin 2 × Fin d) (Fin 1 → Fin 2 × Fin d) := by
        rw [bipartitePower_one_eq_submatrix]
        exact submatrix_bipartite_mem_SEP (Equiv.funUnique (Fin 1) _) (Equiv.funUnique (Fin 1) _) hσ_SEP1
      exact submatrix_bipartite_mem_SEP (finAddFunEquiv _ k 1) (finAddFunEquiv _ k 1)
        (tensorBipartite_mem_SEP ih hpow1)
  refine ⟨hσ_SEPn, fun {m} M => ?_⟩
  intro p q
  -- Step 1: 3-block decomposition on 1 copy: `|γ^Γ| = ∑_{c : Fin 3} a_c • B_c` and `σ̃_λ^Γ = ∑_{c : Fin 3} b_c • B_c`!
  let a1 : Fin 3 → ℝ := fun c => match c with
    | ⟨0, _⟩ => 1 / (2 * (d : ℝ) ^ 2)
    | ⟨1, _⟩ => 1 / (2 * (d : ℝ))
    | ⟨2, _⟩ => 0
  let b1 : Fin 3 → ℝ := fun c => match c with
    | ⟨0, _⟩ => (1 - lam) / (2 * (d : ℝ) ^ 2)
    | ⟨1, _⟩ => lam / (2 * (d : ℝ))
    | ⟨2, _⟩ => lam / (2 * (d : ℝ) * ((d : ℝ) + 1))
  let tr1 : Fin 3 → ℝ := fun c => match c with
    | ⟨0, _⟩ => 2 * (d : ℝ) ^ 2
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 2 * ((d : ℝ) ^ 2 - 1)
  have hb1_pos : ∀ c : Fin 3, 0 < b1 c := fun c => by
    fin_cases c <;> dsimp [b1] <;> positivity
  have ha1_nn : ∀ c : Fin 3, 0 ≤ a1 c := fun c => by
    fin_cases c <;> dsimp [a1] <;> positivity
  have hB_psd : ∀ c : Fin 3, (gammaBlock d c).PosSemidef := fun c => by
    fin_cases c
    · dsimp [gammaBlock]
      exact tensorBipartite_posSemidef ((outerProd_posSemidef _).add (outerProd_posSemidef _)) Matrix.PosSemidef.one
    · dsimp [gammaBlock]
      exact tensorBipartite_posSemidef ((outerProd_posSemidef _).add (outerProd_posSemidef _)) (maxEntProj_posSemidef d (by omega))
    · dsimp [gammaBlock]
      have h1mPhi : (1 - maxEntProj d).PosSemidef := by
        have hP2 : maxEntProj d * maxEntProj d = maxEntProj d := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          simp only [Matrix.mul_apply, maxEntProj, Matrix.smul_apply, Matrix.of_apply,
            smul_eq_mul, Fintype.sum_prod_type]
          by_cases h : a₁ = b₁ ∧ a₂ = b₂
          · rcases h with ⟨rfl, rfl⟩
            have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hinner : ∀ x : Fin d, (∑ y : Fin d,
                (((1 / (d : ℝ) : ℝ) : ℂ) * if a₁ = a₁ ∧ x = y then 1 else 0) *
                (((1 / (d : ℝ) : ℝ) : ℂ) * if x = y ∧ a₂ = a₂ then 1 else 0)) =
                ((1 / (d : ℝ) : ℝ) : ℂ) * ((1 / (d : ℝ) : ℝ) : ℂ) := fun x => by
              rw [Finset.sum_eq_single x]
              · simp
              · intro y _ hy; simp [Ne.symm hy]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [Finset.sum_congr rfl fun x _ => hinner x]
            simp only [and_self, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
            field_simp [hd_ne]
          · rw [if_neg h, mul_zero]
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
            by_cases h1 : a₁ = b₁
            · have h2 : a₂ ≠ b₂ := fun h2 => h ⟨h1, h2⟩
              simp [h2]
            · simp [h1]
        have hPH := (maxEntProj_posSemidef d (by omega)).isHermitian
        have hsq : 1 - maxEntProj d = (1 - maxEntProj d)ᴴ * (1 - maxEntProj d) := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH.eq, Matrix.sub_mul,
            Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]; abel
        rw [hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _
      exact tensorBipartite_posSemidef ((outerProd_posSemidef _).add (outerProd_posSemidef _)) h1mPhi
  have hB_tr : ∀ c : Fin 3, (gammaBlock d c).trace = (tr1 c : ℂ) := fun c => by
    have hv0 : vecNormSq (Pi.single (0 : Fin 2) (1 : ℂ)) = 1 := by simp [vecNormSq, Fin.sum_univ_two]
    have hv1 : vecNormSq (Pi.single (1 : Fin 2) (1 : ℂ)) = 1 := by simp [vecNormSq, Fin.sum_univ_two]
    fin_cases c
    · dsimp [gammaBlock, tr1]
      rw [tensorBipartite_trace, Matrix.trace_add, outerProd_prodVec, outerProd_prodVec,
        kron_trace, kron_trace, outerProd_trace, outerProd_trace, Matrix.trace_one, Fintype.card_prod,
        Fintype.card_fin, hv0, hv1]; push_cast; ring
    · dsimp [gammaBlock, tr1]
      rw [tensorBipartite_trace, Matrix.trace_add, outerProd_prodVec, outerProd_prodVec,
        kron_trace, kron_trace, outerProd_trace, outerProd_trace, maxEntProj_trace d (by omega), hv0, hv1]
      push_cast; ring
    · dsimp [gammaBlock, tr1]
      rw [tensorBipartite_trace, Matrix.trace_add, outerProd_prodVec, outerProd_prodVec,
        kron_trace, kron_trace, outerProd_trace, outerProd_trace, Matrix.trace_sub, Matrix.trace_one,
        Fintype.card_prod, Fintype.card_fin, maxEntProj_trace d (by omega), hv0, hv1]
      push_cast; ring
  have hB_sum : ∑ c : Fin 3, gammaBlock d c = 1 := by
    rw [Fin.sum_univ_three]
    ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨a₂, a₂'⟩, ⟨b₂, b₂'⟩⟩
    simp only [gammaBlock, tensorBipartite, outerProd, prodVec, Matrix.add_apply, Matrix.sub_apply,
      Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [Fin.isValue, Pi.single_apply, Prod.mk.injEq] <;> ring
  have habs_decomp : absGammaSwapPT d = ∑ c : Fin 3, (a1 c : ℂ) • gammaBlock d c := by
    rw [Fin.sum_univ_three]; unfold absGammaSwapPT; simp [a1]
  have hσpt_decomp : partialTransposeRight (sigmaTilde d lam) = ∑ c : Fin 3, (b1 c : ℂ) • gammaBlock d c := by
    rw [Fin.sum_univ_three]
    have hsym_pt : partialTransposeRight (symProj d) =
        (((d : ℝ) + 1) / 2 : ℂ) • maxEntProj d + ((1 / 2 : ℝ) : ℂ) • (1 - maxEntProj d) := by
      have hK := wernerK_partialTranspose d (by omega) (-1)
      dsimp only at hK
      have hphi : outerProd (fun p : Fin d × Fin d => if p.1 = p.2 then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0) =
          maxEntProj d := by
        have hsq : ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * ((Real.sqrt (d : ℝ))⁻¹ : ℂ) = (d : ℂ)⁻¹ := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le,
            Complex.ofReal_inv, Complex.ofReal_natCast]
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp only [outerProd, maxEntProj, Matrix.of_apply]
        by_cases h1' : a₁ = b₁ <;> by_cases h2' : a₂ = b₂ <;> simp [h1', h2', hsq]
      rw [hphi] at hK
      have hsym_eq : symProj d = ((1 / 2 : ℝ) : ℂ) • wernerK d (-1) := by
        rw [wernerK_eq_proj d (-1)]; ext p q
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
      rw [hsym_eq]
      have hpt_smul : partialTransposeRight (((1 / 2 : ℝ) : ℂ) • wernerK d (-1)) =
          ((1 / 2 : ℝ) : ℂ) • partialTransposeRight (wernerK d (-1)) := by
        ext p q; simp [partialTransposeRight]
      rw [hpt_smul, hK]
      ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
    ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨a₂, a₂'⟩, ⟨b₂, b₂'⟩⟩
    simp only [partialTransposeRight, sigmaTilde, gammaBlock, tensorBipartite, outerProd, prodVec,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, b1]
    have hsym_e := congrFun (congrFun hsym_pt (a₁', b₁')) (a₂', b₂')
    simp only [partialTransposeRight, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hsym_e
    have hd1_ne : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (d : ℝ) + 1 ≠ 0 by positivity)
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hone_pt : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (a₁', b₂') (a₂', b₁') =
        (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (a₁', b₁') (a₂', b₂') := by
      simp only [Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : a₁' = a₂' <;> by_cases h2 : b₁' = b₂' <;> simp [h1, h2, eq_comm]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂
    all_goals
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.single_apply,
        h01, h10, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one, star_one, star_zero,
        hsym_e, hone_pt, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      try (push_cast; field_simp [hd_ne, hd1_ne]; try ring)
  -- Step 2: Tensor-power block decomposition on `n` copies (`t : Fin n → Fin 3`)!
  let Bt : (Fin n → Fin 3) → Matrix ((Fin n → Fin 2 × Fin d) × (Fin n → Fin 2 × Fin d))
      ((Fin n → Fin 2 × Fin d) × (Fin n → Fin 2 × Fin d)) ℂ :=
    fun t => Matrix.of fun p q => ∏ k : Fin n, gammaBlock d (t k) (p.1 k, p.2 k) (q.1 k, q.2 k)
  let at_val : (Fin n → Fin 3) → ℝ := fun t => ∏ k : Fin n, a1 (t k)
  let bt_val : (Fin n → Fin 3) → ℝ := fun t => ∏ k : Fin n, b1 (t k)
  have hbt_pos : ∀ t, 0 < bt_val t := fun t => Finset.prod_pos fun k _ => hb1_pos (t k)
  have hat_nn : ∀ t, 0 ≤ at_val t := fun t => Finset.prod_nonneg fun k _ => ha1_nn (t k)
  have hBt_psd : ∀ t, (Bt t).PosSemidef := fun t => by
    -- Express `Bt t` as `U * D * Uᴴ` from spectral decompositions of `gammaBlock d (t k)`!
    -- Even simpler: `bipartitePower` of PSD matrices is PSD (here inhomogeneous, same spectral proof)
    have hH : ∀ k : Fin n, (gammaBlock d (t k)).IsHermitian := fun k => (hB_psd (t k)).isHermitian
    let U : Matrix ((Fin n → Fin 2 × Fin d) × (Fin n → Fin 2 × Fin d))
        ((Fin n → Fin 2 × Fin d) × (Fin n → Fin 2 × Fin d)) ℂ :=
      Matrix.of fun p q => ∏ k : Fin n, (hH k).eigenvectorUnitary.1 (p.1 k, p.2 k) (q.1 k, q.2 k)
    let eArrow : (Fin n → (Fin 2 × Fin d) × (Fin 2 × Fin d)) ≃ (Fin n → Fin 2 × Fin d) × (Fin n → Fin 2 × Fin d) :=
      { toFun := fun h => (fun k => (h k).1, fun k => (h k).2)
        invFun := fun p k => (p.1 k, p.2 k)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hdecomp : Bt t = U * Matrix.diagonal (fun p => ((∏ k : Fin n, (hH k).eigenvalues (p.1 k, p.2 k) : ℝ) : ℂ)) * Uᴴ := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Bt, U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.ofReal_prod]
      have hM : ∀ k : Fin n, gammaBlock d (t k) (a₁ k, b₁ k) (a₂ k, b₂ k) =
          ∑ xy : (Fin 2 × Fin d) × (Fin 2 × Fin d),
            (hH k).eigenvectorUnitary.1 (a₁ k, b₁ k) xy * ((hH k).eigenvalues xy : ℂ) *
            star ((hH k).eigenvectorUnitary.1 (a₂ k, b₂ k) xy) := fun k => by
        have h := congrFun (congrFun (spectral_decomp_mat (hH k)) (a₁ k, b₁ k)) (a₂ k, b₂ k)
        simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq'] using h
      simp_rw [hM]
      rw [Fintype.prod_sum, ← eArrow.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [eArrow, Equiv.coe_fn_mk, star_prod, ← Finset.prod_mul_distrib]
    rw [hdecomp]
    exact (Matrix.PosSemidef.diagonal fun p => Complex.zero_le_real.mpr
      (Finset.prod_nonneg fun k _ => (hB_psd (t k)).eigenvalues_nonneg _)).mul_mul_conjTranspose_same U
  have hBt_tr : ∀ t, (Bt t).trace = ((∏ k : Fin n, tr1 (t k) : ℝ) : ℂ) := fun t => by
    let eArrow : (Fin n → (Fin 2 × Fin d) × (Fin 2 × Fin d)) ≃ (Fin n → Fin 2 × Fin d) × (Fin n → Fin 2 × Fin d) :=
      { toFun := fun h => (fun k => (h k).1, fun k => (h k).2)
        invFun := fun p k => (p.1 k, p.2 k)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    simp only [Matrix.trace, Matrix.diag, Bt, Matrix.of_apply, Complex.ofReal_prod]
    rw [← eArrow.sum_comp]
    simp only [eArrow, Equiv.coe_fn_mk]
    rw [← Fintype.prod_sum (fun (k : Fin n) (xy : (Fin 2 × Fin d) × (Fin 2 × Fin d)) => gammaBlock d (t k) xy xy)]
    exact Finset.prod_congr rfl fun k _ => by simpa [Matrix.trace, Matrix.diag] using hB_tr (t k)
  have habs_n : bipartitePower n (absGammaSwapPT d) = ∑ t : Fin n → Fin 3, (at_val t : ℂ) • Bt t := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [bipartitePower, Matrix.sum_apply, Matrix.smul_apply, Bt, Matrix.of_apply,
      at_val, smul_eq_mul, Complex.ofReal_prod]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (k : Fin n) (c : Fin 3) => (a1 c : ℂ) * gammaBlock d c (a₁ k, b₁ k) (a₂ k, b₂ k))]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h := congrFun (congrFun habs_decomp (a₁ k, b₁ k)) (a₂ k, b₂ k)
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
  have hσpt_n : bipartitePower n (partialTransposeRight (sigmaTilde d lam)) =
      ∑ t : Fin n → Fin 3, (bt_val t : ℂ) • Bt t := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [bipartitePower, Matrix.sum_apply, Matrix.smul_apply, Bt, Matrix.of_apply,
      bt_val, smul_eq_mul, Complex.ofReal_prod]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (k : Fin n) (c : Fin 3) => (b1 c : ℂ) * gammaBlock d c (a₁ k, b₁ k) (a₂ k, b₂ k))]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h := congrFun (congrFun hσpt_decomp (a₁ k, b₁ k)) (a₂ k, b₂ k)
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
  -- Step 3: `0 ≤ p x ≤ p̃ x` and `0 ≤ q x` (and `q x > 0` whenever `p̃ x > 0`)!
  let ptilde : Fin m → ℝ := fun x => (partialTransposeRight (M.elem x) * bipartitePower n (absGammaSwapPT d)).trace.re
  have htr_psd_nn : ∀ {J : Type} [Fintype J] [DecidableEq J] {X Y : Matrix J J ℂ},
      X.PosSemidef → Y.PosSemidef → 0 ≤ (X * Y).trace.re := fun {J} _ _ {X Y} hX hY => by
    have hYH := hY.isHermitian
    have hcyc : (X * Y).trace = ∑ j : J, (hYH.eigenvectorUnitary.1ᴴ * X * hYH.eigenvectorUnitary.1) j j *
        (hYH.eigenvalues j : ℂ) := by
      conv_lhs => rw [spectral_decomp_mat hYH]
      calc _ = (hYH.eigenvectorUnitary.1ᴴ * (X * (hYH.eigenvectorUnitary.1 * Matrix.diagonal (fun j => (hYH.eigenvalues j : ℂ))))).trace := by
            rw [← Matrix.mul_assoc X, Matrix.trace_mul_comm]
        _ = ((hYH.eigenvectorUnitary.1ᴴ * X * hYH.eigenvectorUnitary.1) * Matrix.diagonal (fun j => (hYH.eigenvalues j : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
        _ = _ := by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hcyc, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [mul_comm, Complex.re_ofReal_mul]
    refine mul_nonneg (hY.eigenvalues_nonneg j) ?_
    have hq : ((hYH.eigenvectorUnitary.1ᴴ * X * hYH.eigenvectorUnitary.1) j j).re =
        (star (fun i => hYH.eigenvectorUnitary.1 i j) ⬝ᵥ X.mulVec (fun i => hYH.eigenvectorUnitary.1 i j)).re := by
      congr 1; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hq]; exact hX.re_dotProduct_nonneg _
  have hγ_dm : IsDensityMatrix (gammaSwap d) := by
    rw [← gammaSwapPrivateState_state_eq d hd]
    exact (gammaSwapPrivateState d hd).state_isDensityMatrix
  have hp_nn : ∀ x, 0 ≤ p x := fun x => htr_psd_nn (M.psd x) (bipartitePower_posSemidef n hγ_dm.1)
  have hp_sum : ∑ x : Fin m, p x = 1 := by
    have hc : (∑ x : Fin m, M.elem x * bipartitePower n (gammaSwap d)).trace = 1 := by
      rw [← Matrix.sum_mul, M.sum_eq_one, Matrix.one_mul, (bipartitePower_isDensityMatrix n hγ_dm).2]
    simpa [p, Matrix.trace_sum, Complex.re_sum] using congrArg Complex.re hc
  -- `(bipartitePower n |γ^Γ| - bipartitePower n (γ^Γ)).PosSemidef` via joint spectral decomposition!
  have habs_ge_pt : (bipartitePower n (absGammaSwapPT d) - bipartitePower n (partialTransposeRight (gammaSwap d))).PosSemidef := by
    -- Notice `|γ^Γ|` and `γ^Γ` commute and share an eigenbasis (specifically `|γ^Γ| ± γ^Γ ≥ 0`),
    -- so `|γ^Γ| - γ^Γ ≥ 0` and `|γ^Γ| + γ^Γ ≥ 0`, which means for ANY `n`, `|γ^Γ|^{⊗n} - (γ^Γ)^{⊗n} ≥ 0`!
    -- Prove by induction on `n`: `A^{⊗(k+1)} - B^{⊗(k+1)} = (1/2) [(A+B) ⊗ (A^{⊗k} - B^{⊗k}) + (A-B) ⊗ (A^{⊗k} + B^{⊗k})]`!!
    -- OMG!! LOOK AT THAT 4-LINE INDUCTION (ZERO EIGENBASIS NEEDED!!):
    -- `A ⊗ X - B ⊗ Y = (1/2) ((A + B) ⊗ (X - Y) + (A - B) ⊗ (X + Y))`
    -- `A ⊗ X + B ⊗ Y = (1/2) ((A + B) ⊗ (X + Y) + (A - B) ⊗ (X - Y))`!!
    have hboth : ∀ k : ℕ,
        (bipartitePower k (absGammaSwapPT d) - bipartitePower k (partialTransposeRight (gammaSwap d))).PosSemidef ∧
        (bipartitePower k (absGammaSwapPT d) + bipartitePower k (partialTransposeRight (gammaSwap d))).PosSemidef := by
      intro k
      induction k with
      | zero =>
        rw [bipartitePower_zero_eq_one, bipartitePower_zero_eq_one, sub_self]
        exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.one.add Matrix.PosSemidef.one⟩
      | succ k ih =>
        have h1 := absGammaSwapPT_sub_and_add_posSemidef d hd
        have heqA := bipartitePower_add_eq_submatrix k 1 (absGammaSwapPT d)
        have heqB := bipartitePower_add_eq_submatrix k 1 (partialTransposeRight (gammaSwap d))
        let e := Prod.map (finAddFunEquiv (Fin 2 × Fin d) k 1) (finAddFunEquiv (Fin 2 × Fin d) k 1)
        have hsub1 : (bipartitePower 1 (absGammaSwapPT d) - bipartitePower 1 (partialTransposeRight (gammaSwap d))).PosSemidef := by
          rw [bipartitePower_one_eq_submatrix, bipartitePower_one_eq_submatrix]
          have hsm : (absGammaSwapPT d).submatrix
              (Prod.map (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)) (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)))
              (Prod.map (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)) (Equiv.funUnique (Fin 1) (Fin 2 × Fin d))) -
            (partialTransposeRight (gammaSwap d)).submatrix
              (Prod.map (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)) (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)))
              (Prod.map (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)) (Equiv.funUnique (Fin 1) (Fin 2 × Fin d))) =
            (absGammaSwapPT d - partialTransposeRight (gammaSwap d)).submatrix
              (Prod.map (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)) (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)))
              (Prod.map (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)) (Equiv.funUnique (Fin 1) (Fin 2 × Fin d))) := by ext p q; rfl
          rw [hsm]; exact h1.1.submatrix _
        have hadd1 : (bipartitePower 1 (absGammaSwapPT d) + bipartitePower 1 (partialTransposeRight (gammaSwap d))).PosSemidef := by
          rw [bipartitePower_one_eq_submatrix, bipartitePower_one_eq_submatrix]
          have hsm : (absGammaSwapPT d).submatrix
              (Prod.map (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)) (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)))
              (Prod.map (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)) (Equiv.funUnique (Fin 1) (Fin 2 × Fin d))) +
            (partialTransposeRight (gammaSwap d)).submatrix
              (Prod.map (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)) (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)))
              (Prod.map (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)) (Equiv.funUnique (Fin 1) (Fin 2 × Fin d))) =
            (absGammaSwapPT d + partialTransposeRight (gammaSwap d)).submatrix
              (Prod.map (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)) (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)))
              (Prod.map (Equiv.funUnique (Fin 1) (Fin 2 × Fin d)) (Equiv.funUnique (Fin 1) (Fin 2 × Fin d))) := by ext p q; rfl
          rw [hsm]; exact h1.2.submatrix _
        have hid_sub : tensorBipartite (bipartitePower k (absGammaSwapPT d)) (bipartitePower 1 (absGammaSwapPT d)) -
            tensorBipartite (bipartitePower k (partialTransposeRight (gammaSwap d))) (bipartitePower 1 (partialTransposeRight (gammaSwap d))) =
            ((1 / 2 : ℝ) : ℂ) •
              (tensorBipartite (bipartitePower k (absGammaSwapPT d) + bipartitePower k (partialTransposeRight (gammaSwap d)))
                (bipartitePower 1 (absGammaSwapPT d) - bipartitePower 1 (partialTransposeRight (gammaSwap d))) +
               tensorBipartite (bipartitePower k (absGammaSwapPT d) - bipartitePower k (partialTransposeRight (gammaSwap d)))
                (bipartitePower 1 (absGammaSwapPT d) + bipartitePower 1 (partialTransposeRight (gammaSwap d)))) := by
          ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, tensorBipartite, Matrix.of_apply, smul_eq_mul]
          push_cast; ring
        have hid_add : tensorBipartite (bipartitePower k (absGammaSwapPT d)) (bipartitePower 1 (absGammaSwapPT d)) +
            tensorBipartite (bipartitePower k (partialTransposeRight (gammaSwap d))) (bipartitePower 1 (partialTransposeRight (gammaSwap d))) =
            ((1 / 2 : ℝ) : ℂ) •
              (tensorBipartite (bipartitePower k (absGammaSwapPT d) + bipartitePower k (partialTransposeRight (gammaSwap d)))
                (bipartitePower 1 (absGammaSwapPT d) + bipartitePower 1 (partialTransposeRight (gammaSwap d))) +
               tensorBipartite (bipartitePower k (absGammaSwapPT d) - bipartitePower k (partialTransposeRight (gammaSwap d)))
                (bipartitePower 1 (absGammaSwapPT d) - bipartitePower 1 (partialTransposeRight (gammaSwap d)))) := by
          ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, tensorBipartite, Matrix.of_apply, smul_eq_mul]
          push_cast; ring
        constructor
        · rw [heqA, heqB]
          have hsm : (tensorBipartite (bipartitePower k (absGammaSwapPT d)) (bipartitePower 1 (absGammaSwapPT d))).submatrix e e -
              (tensorBipartite (bipartitePower k (partialTransposeRight (gammaSwap d))) (bipartitePower 1 (partialTransposeRight (gammaSwap d)))).submatrix e e =
              (tensorBipartite (bipartitePower k (absGammaSwapPT d)) (bipartitePower 1 (absGammaSwapPT d)) -
                tensorBipartite (bipartitePower k (partialTransposeRight (gammaSwap d))) (bipartitePower 1 (partialTransposeRight (gammaSwap d)))).submatrix e e := by ext p q; rfl
          rw [hsm, hid_sub]
          exact (((tensorBipartite_posSemidef ih.2 hsub1).add (tensorBipartite_posSemidef ih.1 hadd1)).smul
            (Complex.zero_le_real.mpr (by norm_num))).submatrix _
        · rw [heqA, heqB]
          have hsm : (tensorBipartite (bipartitePower k (absGammaSwapPT d)) (bipartitePower 1 (absGammaSwapPT d))).submatrix e e +
              (tensorBipartite (bipartitePower k (partialTransposeRight (gammaSwap d))) (bipartitePower 1 (partialTransposeRight (gammaSwap d)))).submatrix e e =
              (tensorBipartite (bipartitePower k (absGammaSwapPT d)) (bipartitePower 1 (absGammaSwapPT d)) +
                tensorBipartite (bipartitePower k (partialTransposeRight (gammaSwap d))) (bipartitePower 1 (partialTransposeRight (gammaSwap d)))).submatrix e e := by ext p q; rfl
          rw [hsm, hid_add]
          exact (((tensorBipartite_posSemidef ih.2 hadd1).add (tensorBipartite_posSemidef ih.1 hsub1)).smul
            (Complex.zero_le_real.mpr (by norm_num))).submatrix _
    exact (hboth n).1
  have hp_le_ptilde : ∀ x : Fin m, p x ≤ ptilde x := fun x => by
    have hp_pt : p x = (partialTransposeRight (M.elem x) * bipartitePower n (partialTransposeRight (gammaSwap d))).trace.re := by
      dsimp [p]; rw [trace_mul_partialTransposeRight, partialTransposeRight_bipartitePower]
    have hdiff_nn := htr_psd_nn (M.ppt x) habs_ge_pt
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hdiff_nn
    dsimp [ptilde]; linarith
  -- Step 4: Express `p̃_x` and `q_x` in terms of `w_{x,t} := Tr(M_x^Γ B_t) ≥ 0` and apply real Jensen!
  let w : Fin m → (Fin n → Fin 3) → ℝ := fun x t => (partialTransposeRight (M.elem x) * Bt t).trace.re
  have hw_nn : ∀ x t, 0 ≤ w x t := fun x t => htr_psd_nn (M.ppt x) (hBt_psd t)
  have hptilde_eq : ∀ x, ptilde x = ∑ t : Fin n → Fin 3, w x t * at_val t := fun x => by
    dsimp [ptilde, w]; rw [habs_n, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]
  have hq_eq : ∀ x, q x = ∑ t : Fin n → Fin 3, w x t * bt_val t := fun x => by
    have hq_pt : q x = (partialTransposeRight (M.elem x) * bipartitePower n (partialTransposeRight (sigmaTilde d lam))).trace.re := by
      dsimp [q]; rw [trace_mul_partialTransposeRight, partialTransposeRight_bipartitePower]
    rw [hq_pt, hσpt_n, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]
  -- If `q x = 0`, then `w x t = 0` for all `t`, so `p̃ x = 0` and `p x = 0`!
  have hq_zero_imp : ∀ x, q x = 0 → p x = 0 ∧ ptilde x = 0 := fun x hq0 => by
    rw [hq_eq x] at hq0
    have hw0 : ∀ t, w x t = 0 := fun t => by
      have hterm : w x t * bt_val t = 0 := le_antisymm
        (le_trans (Finset.single_le_sum (fun t' _ => mul_nonneg (hw_nn x t') (hbt_pos t').le) (Finset.mem_univ t)) hq0.le)
        (mul_nonneg (hw_nn x t) (hbt_pos t).le)
      exact (mul_eq_zero.mp hterm).resolve_right (hbt_pos t).ne'
    have hpt0 : ptilde x = 0 := by rw [hptilde_eq x]; exact Finset.sum_eq_zero fun t _ => by simp [hw0 t]
    exact ⟨le_antisymm (by linarith [hp_le_ptilde x]) (hp_nn x), hpt0⟩
  -- Pointwise Jensen for each `x`: when `0 < q x`, `p̃_x^α * q_x^{1 - α} ≤ ∑_t w_{x,t} * a_t^α * b_t^{1 - α}`!
  have hjensen : ∀ x : Fin m, 0 < q x →
      ptilde x ^ α * q x ^ (1 - α) ≤ ∑ t : Fin n → Fin 3, w x t * (at_val t ^ α * bt_val t ^ (1 - α)) := fun x hqx => by
    have hconv := convexOn_rpow (p := α) (by linarith)
    have hweights_nn : ∀ t ∈ (Finset.univ : Finset (Fin n → Fin 3)), 0 ≤ w x t * bt_val t / q x := fun t _ =>
      div_nonneg (mul_nonneg (hw_nn x t) (hbt_pos t).le) hqx.le
    have hweights_sum : ∑ t : Fin n → Fin 3, w x t * bt_val t / q x = 1 := by
      rw [← Finset.sum_div, ← hq_eq x, div_self hqx.ne']
    have hpts_mem : ∀ t ∈ (Finset.univ : Finset (Fin n → Fin 3)), at_val t / bt_val t ∈ Set.Ici (0 : ℝ) := fun t _ =>
      div_nonneg (hat_nn t) (hbt_pos t).le
    have hj := hconv.map_sum_le hweights_nn hweights_sum hpts_mem
    have hlhs : ∑ t : Fin n → Fin 3, (w x t * bt_val t / q x) * (at_val t / bt_val t) = ptilde x / q x := by
      rw [hptilde_eq x, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp [(hbt_pos t).ne', hqx.ne']
    simp only [smul_eq_mul] at hj
    rw [hlhs, Real.div_rpow (by rw [hptilde_eq x]; exact Finset.sum_nonneg fun t _ => mul_nonneg (hw_nn x t) (hat_nn t)) hqx.le] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hqx.le
    have hlhs' : q x * (ptilde x ^ α / q x ^ α) = ptilde x ^ α * q x ^ (1 - α) := by
      have h1 : q x / q x ^ α = q x ^ (1 - α) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (q x)]
        rw [← Real.rpow_sub hqx]
      rw [mul_div_left_comm, h1, mul_comm]
    have hrhs' : q x * ∑ t : Fin n → Fin 3, w x t * bt_val t / q x * (at_val t / bt_val t) ^ α =
        ∑ t : Fin n → Fin 3, w x t * (at_val t ^ α * bt_val t ^ (1 - α)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Real.div_rpow (hat_nn t) (hbt_pos t).le]
      have h1 : bt_val t / bt_val t ^ α = bt_val t ^ (1 - α) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (bt_val t)]
        rw [← Real.rpow_sub (hbt_pos t)]
      calc q x * (w x t * bt_val t / q x * (at_val t ^ α / bt_val t ^ α))
          = w x t * (at_val t ^ α * (bt_val t / bt_val t ^ α)) := by field_simp [hqx.ne', (Real.rpow_pos_of_pos (hbt_pos t) α).ne']
        _ = w x t * (at_val t ^ α * bt_val t ^ (1 - α)) := by rw [h1]
    linarith
  -- Step 5: Filter to active outcomes `S := { x | 0 < q x }` (where `p x = 0` outside `S`),
  -- apply `classicalRelEnt_le_renyi` on `S`, sum `hjensen`, and evaluate the single-copy factor!
  let S : Finset (Fin m) := Finset.univ.filter (fun x => 0 < q x)
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hp0 : ∑ x : Fin m, p x = 0 := Finset.sum_eq_zero fun x _ => by
      have hq_le0 : ¬ 0 < q x := fun h => by
        have hm : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
        rw [hempty] at hm; exact Finset.notMem_empty _ hm
      have hq_nn : 0 ≤ q x := by rw [hq_eq x]; exact Finset.sum_nonneg fun t _ => mul_nonneg (hw_nn x t) (hbt_pos t).le
      exact (hq_zero_imp x (le_antisymm (not_lt.mp hq_le0) hq_nn)).1
    linarith
  let eS := S.equivFin
  let pS : Fin S.card → ℝ := fun i => p (eS.symm i).1
  let qS : Fin S.card → ℝ := fun i => q (eS.symm i).1
  have hqS_pos : ∀ i, 0 < qS i := fun i => (Finset.mem_filter.mp (eS.symm i).2).2
  have hpS_sum : ∑ i : Fin S.card, pS i = 1 := by
    rw [eS.symm.sum_comp (fun x : S => p x.1), Finset.sum_coe_sort S p]
    rw [← hp_sum]
    refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun x _ hx => ?_
    have hq_le0 : ¬ 0 < q x := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    have hq_nn : 0 ≤ q x := by rw [hq_eq x]; exact Finset.sum_nonneg fun t _ => mul_nonneg (hw_nn x t) (hbt_pos t).le
    exact (hq_zero_imp x (le_antisymm (not_lt.mp hq_le0) hq_nn)).1
  have hD_eq : classicalRelEnt p q = classicalRelEnt pS qS := by
    unfold classicalRelEnt
    rw [eS.symm.sum_comp (fun x : S => if 0 < p x.1 then p x.1 * log2 (p x.1 / q x.1) else 0),
      Finset.sum_coe_sort S (fun x => if 0 < p x then p x * log2 (p x / q x) else 0)]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun x _ hx => ?_
    have hq_le0 : ¬ 0 < q x := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    have hq_nn : 0 ≤ q x := by rw [hq_eq x]; exact Finset.sum_nonneg fun t _ => mul_nonneg (hw_nn x t) (hbt_pos t).le
    have hp0 := (hq_zero_imp x (le_antisymm (not_lt.mp hq_le0) hq_nn)).1
    simp [hp0]
  have hrenyi := classicalRelEnt_le_renyi hα (fun i => hp_nn _) hpS_sum hqS_pos
  -- Bound `∑ i, pS i ^ α * qS i ^ (1 - α) ≤ ((1 - lam)^{1 - α} + (1 / d) * lam^{1 - α}) ^ n`!
  have hQ_bound : ∑ i : Fin S.card, pS i ^ α * qS i ^ (1 - α) ≤
      ((1 - lam) ^ (1 - α) + (1 / (d : ℝ)) * lam ^ (1 - α)) ^ n := by
    have h1 : ∑ i : Fin S.card, pS i ^ α * qS i ^ (1 - α) ≤
        ∑ i : Fin S.card, ∑ t : Fin n → Fin 3, w (eS.symm i).1 t * (at_val t ^ α * bt_val t ^ (1 - α)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hp_le : pS i ^ α ≤ ptilde (eS.symm i).1 ^ α :=
        Real.rpow_le_rpow (hp_nn _) (hp_le_ptilde _) hα_pos.le
      exact le_trans (mul_le_mul_of_nonneg_right hp_le (Real.rpow_pos_of_pos (hqS_pos i) _).le)
        (hjensen (eS.symm i).1 (hqS_pos i))
    have h2 : ∑ i : Fin S.card, ∑ t : Fin n → Fin 3, w (eS.symm i).1 t * (at_val t ^ α * bt_val t ^ (1 - α)) ≤
        ∑ x : Fin m, ∑ t : Fin n → Fin 3, w x t * (at_val t ^ α * bt_val t ^ (1 - α)) := by
      rw [eS.symm.sum_comp (fun x : S => ∑ t : Fin n → Fin 3, w x.1 t * (at_val t ^ α * bt_val t ^ (1 - α))),
        Finset.sum_coe_sort S (fun x => ∑ t : Fin n → Fin 3, w x t * (at_val t ^ α * bt_val t ^ (1 - α)))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ) fun x _ _ =>
        Finset.sum_nonneg fun t _ => mul_nonneg (hw_nn x t) (mul_nonneg (Real.rpow_nonneg (hat_nn t) _) (Real.rpow_pos_of_pos (hbt_pos t) _).le)
    have h3 : ∑ x : Fin m, ∑ t : Fin n → Fin 3, w x t * (at_val t ^ α * bt_val t ^ (1 - α)) =
        ∑ t : Fin n → Fin 3, (∏ k : Fin n, tr1 (t k)) * (at_val t ^ α * bt_val t ^ (1 - α)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_mul]
      refine congrArg (· * (at_val t ^ α * bt_val t ^ (1 - α))) ?_
      have hsum_w : ∑ x : Fin m, w x t = (Bt t).trace.re := by
        dsimp [w]
        have hc : ∑ x : Fin m, (partialTransposeRight (M.elem x) * Bt t).trace = (Bt t).trace := by
          rw [← Matrix.trace_sum, ← Matrix.sum_mul]
          have hpt_sum : ∑ x : Fin m, partialTransposeRight (M.elem x) = 1 := by
            ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
            have h := congrFun (congrFun M.sum_eq_one (a₁, b₂)) (a₂, b₁)
            by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;>
              simpa [Matrix.sum_apply, partialTransposeRight, Matrix.of_apply, Matrix.one_apply,
                Prod.mk.injEq, h1, h2, eq_comm] using h
          rw [hpt_sum, Matrix.one_mul]
        simpa [Complex.re_sum] using congrArg Complex.re hc
      rw [hsum_w, hBt_tr t, Complex.ofReal_re]
    have h4 : ∑ t : Fin n → Fin 3, (∏ k : Fin n, tr1 (t k)) * (at_val t ^ α * bt_val t ^ (1 - α)) =
        ((1 - lam) ^ (1 - α) + (1 / (d : ℝ)) * lam ^ (1 - α)) ^ n := by
      have hprod_rpow : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ) (r : ℝ),
          (∀ k ∈ s, 0 ≤ f k) → (∏ k ∈ s, f k) ^ r = ∏ k ∈ s, f k ^ r := fun s f r hf => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hk ih =>
          rw [Finset.prod_insert hk, Finset.prod_insert hk,
            Real.mul_rpow (hf k (Finset.mem_insert_self k s))
              (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)),
            ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]
      have hfactor : ∀ t : Fin n → Fin 3,
          (∏ k : Fin n, tr1 (t k)) * (at_val t ^ α * bt_val t ^ (1 - α)) =
          ∏ k : Fin n, (tr1 (t k) * (a1 (t k) ^ α * b1 (t k) ^ (1 - α))) := fun t => by
        dsimp [at_val, bt_val]
        rw [hprod_rpow Finset.univ _ _ (fun k _ => ha1_nn (t k)),
            hprod_rpow Finset.univ _ _ (fun k _ => (hb1_pos (t k)).le),
            ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      simp_rw [hfactor]
      rw [← Fintype.prod_sum (fun (_ : Fin n) (c : Fin 3) => tr1 c * (a1 c ^ α * b1 c ^ (1 - α)))]
      have h1copy : ∑ c : Fin 3, tr1 c * (a1 c ^ α * b1 c ^ (1 - α)) =
          (1 - lam) ^ (1 - α) + (1 / (d : ℝ)) * lam ^ (1 - α) := by
        rw [Fin.sum_univ_three]
        dsimp [tr1, a1, b1]
        rw [Real.zero_rpow hα_pos.ne', zero_mul, mul_zero, add_zero]
        have hterm0 : (2 * (d : ℝ) ^ 2) * ((1 / (2 * (d : ℝ) ^ 2)) ^ α * ((1 - lam) / (2 * (d : ℝ) ^ 2)) ^ (1 - α)) =
            (1 - lam) ^ (1 - α) := by
          have hc : 0 < 2 * (d : ℝ) ^ 2 := by positivity
          rw [Real.div_rpow zero_le_one hc.le, Real.one_rpow, Real.div_rpow (by linarith) hc.le]
          have hpow : (2 * (d : ℝ) ^ 2) ^ α * (2 * (d : ℝ) ^ 2) ^ (1 - α) = 2 * (d : ℝ) ^ 2 := by
            rw [← Real.rpow_add hc]; norm_num
          field_simp [hc.ne', (Real.rpow_pos_of_pos hc α).ne', (Real.rpow_pos_of_pos hc (1 - α)).ne']
          nlinarith [hpow]
        have hterm1 : (2 : ℝ) * ((1 / (2 * (d : ℝ))) ^ α * (lam / (2 * (d : ℝ))) ^ (1 - α)) =
            (1 / (d : ℝ)) * lam ^ (1 - α) := by
          have hc : 0 < 2 * (d : ℝ) := by positivity
          rw [Real.div_rpow zero_le_one hc.le, Real.one_rpow, Real.div_rpow hlam0.le hc.le]
          have hpow : (2 * (d : ℝ)) ^ α * (2 * (d : ℝ)) ^ (1 - α) = 2 * (d : ℝ) := by
            rw [← Real.rpow_add hc]; norm_num
          field_simp [hd_pos.ne', hc.ne', (Real.rpow_pos_of_pos hc α).ne', (Real.rpow_pos_of_pos hc (1 - α)).ne']
          have h2 : (2 * (d : ℝ)) ^ α * (2 * (d : ℝ)) ^ (1 - α) = 2 * (d : ℝ) := hpow
          nlinarith
        rw [hterm0, hterm1]
      simp [h1copy]
    exact le_trans h1 (le_trans h2 (h3.trans h4).le)
  -- Step 6: Evaluate `(1 - lam)^{1 - α} + (1 / d) * lam^{1 - α} = (1 + d^{-1/α})^α` at `lam = (1 + d^{1/α})⁻¹`!
  have hopt_val : (1 - lam) ^ (1 - α) + (1 / (d : ℝ)) * lam ^ (1 - α) =
      (1 + (d : ℝ) ^ (-(1 / α))) ^ α := by
    have h1mlam : 1 - lam = (d : ℝ) ^ (1 / α) * lam := by
      dsimp [lam]; have hpos : 0 < 1 + (d : ℝ) ^ (1 / α) := by positivity
      field_simp [hpos.ne']; ring
    have hlam_inv : lam⁻¹ = 1 + (d : ℝ) ^ (1 / α) := inv_inv _
    have hfactor : (1 - lam) ^ (1 - α) + (1 / (d : ℝ)) * lam ^ (1 - α) =
        lam ^ (1 - α) * ((d : ℝ) ^ ((1 - α) / α) + (1 / (d : ℝ))) := by
      rw [h1mlam, Real.mul_rpow (Real.rpow_pos_of_pos hd_pos _).le hlam0.le,
        ← Real.rpow_mul hd_pos.le, show 1 / α * (1 - α) = (1 - α) / α by ring]; ring
    rw [hfactor]
    have hsum_d : (d : ℝ) ^ ((1 - α) / α) + (1 / (d : ℝ)) =
        (d : ℝ) ^ (-1 : ℝ) * (1 + (d : ℝ) ^ (1 / α)) := by
      rw [mul_add, mul_one, ← Real.rpow_add hd_pos, Real.rpow_neg_one, one_div, add_comm]
      congr 1; congr 1; field_simp [hα_pos.ne']; ring
    rw [hsum_d, ← hlam_inv]
    have h1 : lam ^ (1 - α) * ((d : ℝ) ^ (-1 : ℝ) * lam⁻¹) = (d : ℝ) ^ (-1 : ℝ) * lam ^ (-α) := by
      have hlam_mul : lam ^ (1 - α) * lam⁻¹ = lam ^ (-α) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hlam0]; congr 1; ring
      calc lam ^ (1 - α) * ((d : ℝ) ^ (-1 : ℝ) * lam⁻¹)
          = (d : ℝ) ^ (-1 : ℝ) * (lam ^ (1 - α) * lam⁻¹) := by ring
        _ = (d : ℝ) ^ (-1 : ℝ) * lam ^ (-α) := by rw [hlam_mul]
    rw [h1, Real.rpow_neg hlam0.le, ← Real.inv_rpow hlam0.le, hlam_inv]
    have hd_pow : (d : ℝ) ^ (-1 : ℝ) = ((d : ℝ) ^ (-(1 / α))) ^ α := by
      rw [← Real.rpow_mul hd_pos.le]; congr 1; field_simp [hα_pos.ne']
    rw [hd_pow, ← Real.mul_rpow (Real.rpow_pos_of_pos hd_pos _).le (by positivity)]
    congr 1
    rw [mul_add, mul_one, ← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero, add_comm]
  -- Combine `hrenyi`, `hQ_bound`, and `hopt_val`!
  rw [hD_eq]
  have hS_pos : 0 < ∑ i : Fin S.card, pS i ^ α * qS i ^ (1 - α) := by
    have hex : ∃ i₀ : Fin S.card, 0 < pS i₀ := by
      by_contra hall; push_neg at hall
      have h0 : ∑ i : Fin S.card, pS i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hp_nn _)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hi₀ α) (Real.rpow_pos_of_pos (hqS_pos i₀) _))
      (Finset.single_le_sum (fun i _ => mul_nonneg (Real.rpow_nonneg (hp_nn _) _) (Real.rpow_pos_of_pos (hqS_pos i) _).le)
        (Finset.mem_univ i₀))
  have hlog_mono : log2 (∑ i : Fin S.card, pS i ^ α * qS i ^ (1 - α)) ≤
      (n : ℝ) * α * log2 (1 + (d : ℝ) ^ (-(1 / α))) := by
    rw [hopt_val] at hQ_bound
    unfold log2
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 := Real.log_le_log hS_pos hQ_bound
    rw [Real.log_pow, Real.log_rpow (by positivity)] at h1
    rw [div_le_iff₀ hlog2]
    have h2 : (n : ℝ) * α * (Real.log (1 + (d : ℝ) ^ (-(1 / α))) / Real.log 2) * Real.log 2 =
        (n : ℝ) * (α * Real.log (1 + (d : ℝ) ^ (-(1 / α)))) := by
      field_simp [hlog2.ne']
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hα1 : 0 < α - 1 := by linarith
  rw [div_le_iff₀ hn_pos]
  have hstep := mul_le_mul_of_nonneg_left hlog_mono (div_nonneg zero_le_one hα1.le)
  have hrhs_eq : (1 / (α - 1)) * ((n : ℝ) * α * log2 (1 + (d : ℝ) ^ (-(1 / α)))) =
      (α / (α - 1)) * log2 (1 + (d : ℝ) ^ (-(1 / α))) * (n : ℝ) := by ring
  linarith

end GammaSwap

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
