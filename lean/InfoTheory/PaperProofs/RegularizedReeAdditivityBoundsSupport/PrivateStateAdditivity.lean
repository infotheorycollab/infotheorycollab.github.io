import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.GqslDistillableKey
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.PeelingCommuting
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Copy and Regularized Additivity for Separable-Dephased Private States (Corollary 3)

Formalizes Corollary 3 (`cor:private-add`) of `regularized-ree-additivity-bounds`:
for every `K`-dimensional twisted private state `γ_K = U_twist (Φ_K ⊗ τ_s) U_twist†`
whose key-dephased state `Z(γ_K) = (1/K) ∑_i |ii⟩⟨ii| ⊗ U_{ii} τ_s U_{ii}†` is separable:
1. `E_R(γ_K) = E_R^∞(γ_K) = log₂ K`,
2. `E_R(γ_K ⊗ ω) = log₂ K + E_R(ω)` for every finite-dimensional bipartite state `ω`,
3. `E_R^∞(γ_K ⊗ ω) = log₂ K + E_R^∞(ω)` for every finite-dimensional bipartite state `ω`.

The `δ, ε → 0+` limit is proved directly via elementary operator-monotonicity bounds on
`E_R((1-ε)ρ + ετ)` without needing Donald–Horodecki continuity.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

section PrivateStateAdditivity

/-! ### Part 1: Private-state density matrix and key-dephased state -/

/-- The bipartite density matrix `γ_K = U_twist (Φ_K ⊗ τ_s) U_twist†` of a `PrivateState`. -/
noncomputable def PrivateState.state {K : ℕ} {A₁ B₁ : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    (γ : PrivateState K A₁ B₁) :
    Matrix ((Fin K × A₁) × (Fin K × B₁)) ((Fin K × A₁) × (Fin K × B₁)) ℂ :=
  stdTwistUnitary γ.U_shield *
    tensorBipartite (maxEntProj K) γ.τ_s *
    (stdTwistUnitary γ.U_shield)ᴴ

/-- The key-dephased state `Z(γ_K) = (1/K) ∑_i |ii⟩⟨ii| ⊗ U_{ii} τ_s U_{ii}†`. -/
noncomputable def PrivateState.keyDephase {K : ℕ} {A₁ B₁ : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    (γ : PrivateState K A₁ B₁) :
    Matrix ((Fin K × A₁) × (Fin K × B₁)) ((Fin K × A₁) × (Fin K × B₁)) ℂ :=
  ((1 / (K : ℝ) : ℝ) : ℂ) •
    ∑ i : Fin K,
      tensorBipartite
        (outerProd (prodVec (Pi.single i 1) (Pi.single i 1)))
        (γ.U_shield i i * γ.τ_s * (γ.U_shield i i)ᴴ)

lemma stdTwistUnitary_unitary {A₀ B₀ A₁ B₁ : Type*}
    [Fintype A₀] [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀]
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    (U_shield : A₀ → B₀ → Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (hU : ∀ a₀ b₀, (U_shield a₀ b₀)ᴴ * U_shield a₀ b₀ = 1) :
    (stdTwistUnitary U_shield)ᴴ * stdTwistUnitary U_shield = 1 := by
  ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨a₂, a₂'⟩, ⟨b₂, b₂'⟩⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stdTwistUnitary, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂
  · subst ha; subst hb
    simp only [true_and]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single b₁]
      · simp only [and_self, ↓reduceIte]
        have h := congrFun (congrFun (hU a₁ b₁) (a₁', b₁')) (a₂', b₂')
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] using h
      · intro b _ hb'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        simp [hb']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [ha']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [ha, hb, and_false, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun a' _ =>
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => ?_
    split_ifs <;> simp_all
  · simp only [ha, hb, and_false, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun a' _ =>
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => ?_
    split_ifs <;> simp_all
  · simp only [ha, hb, and_false, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun a' _ =>
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => ?_
    split_ifs <;> simp_all

lemma PrivateState.state_isDensityMatrix {K : ℕ} {A₁ B₁ : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    (γ : PrivateState K A₁ B₁) :
    IsDensityMatrix γ.state := by
  have hU := stdTwistUnitary_unitary γ.U_shield γ.hU
  have hcore : (tensorBipartite (maxEntProj K) γ.τ_s).PosSemidef :=
    tensorBipartite_posSemidef (maxEntProj_posSemidef K γ.hK) γ.hτ.1
  refine ⟨hcore.mul_mul_conjTranspose_same _, ?_⟩
  unfold PrivateState.state
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    tensorBipartite_trace, maxEntProj_trace K γ.hK, γ.hτ.2, mul_one]

/-- The key-dephased state satisfies `Z(γ_K) = U_twist (Δ(Φ_K) ⊗ τ_s) U_twist†`. -/
lemma PrivateState.keyDephase_eq_twist {K : ℕ} {A₁ B₁ : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    (γ : PrivateState K A₁ B₁) :
    γ.keyDephase =
      stdTwistUnitary γ.U_shield *
        tensorBipartite
          (((1 / (K : ℝ) : ℝ) : ℂ) • ∑ i : Fin K, outerProd (prodVec (Pi.single i 1) (Pi.single i 1)))
          γ.τ_s *
        (stdTwistUnitary γ.U_shield)ᴴ := by
  ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨a₂, a₂'⟩, ⟨b₂, b₂'⟩⟩
  simp only [PrivateState.keyDephase, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, stdTwistUnitary, tensorBipartite, outerProd, prodVec,
    Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
  -- Collapse the `stdTwistUnitary` Kronecker deltas on the RHS
  have hrhs_collapse : ∀ x y : Fin K, ∀ x' : A₁, ∀ y' : B₁,
      (∑ a : Fin K, ∑ a' : A₁, ∑ b : Fin K, ∑ b' : B₁,
        (if a₁ = a ∧ b₁ = b then γ.U_shield a₁ b₁ (a₁', b₁') (a', b') else 0) *
        ((((1 / (K : ℝ) : ℝ) : ℂ) *
          ∑ i : Fin K, ((Pi.single i (1 : ℂ) : Fin K → ℂ) a * (Pi.single i (1 : ℂ) : Fin K → ℂ) b) *
            star ((Pi.single i (1 : ℂ) : Fin K → ℂ) x * (Pi.single i (1 : ℂ) : Fin K → ℂ) y)) *
          γ.τ_s (a', b') (x', y'))) =
      ∑ a' : A₁, ∑ b' : B₁,
        γ.U_shield a₁ b₁ (a₁', b₁') (a', b') *
        ((((1 / (K : ℝ) : ℝ) : ℂ) *
          ∑ i : Fin K, ((Pi.single i (1 : ℂ) : Fin K → ℂ) a₁ * (Pi.single i (1 : ℂ) : Fin K → ℂ) b₁) *
            star ((Pi.single i (1 : ℂ) : Fin K → ℂ) x * (Pi.single i (1 : ℂ) : Fin K → ℂ) y)) *
          γ.τ_s (a', b') (x', y')) := fun x y x' y' => by
    rw [Finset.sum_eq_single a₁]
    · refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp only [and_self, ↓reduceIte]
      · intro b _ hb; refine Finset.sum_eq_zero fun b' _ => by simp [Ne.symm hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  symm
  rw [Finset.sum_eq_single a₂]
  · have hstep : ∀ x' : A₁,
        (∑ y : Fin K, ∑ y' : B₁,
          (∑ a : Fin K, ∑ a' : A₁, ∑ b : Fin K, ∑ b' : B₁,
            (if a₁ = a ∧ b₁ = b then γ.U_shield a₁ b₁ (a₁', b₁') (a', b') else 0) *
            ((((1 / (K : ℝ) : ℝ) : ℂ) *
              ∑ i : Fin K, ((Pi.single i (1 : ℂ) : Fin K → ℂ) a * (Pi.single i (1 : ℂ) : Fin K → ℂ) b) *
                star ((Pi.single i (1 : ℂ) : Fin K → ℂ) a₂ * (Pi.single i (1 : ℂ) : Fin K → ℂ) y)) *
              γ.τ_s (a', b') (x', y'))) *
          star (if a₂ = a₂ ∧ b₂ = y then γ.U_shield a₂ b₂ (a₂', b₂') (x', y') else 0)) =
        ∑ y' : B₁,
          (∑ a' : A₁, ∑ b' : B₁, γ.U_shield a₁ b₁ (a₁', b₁') (a', b') *
            ((((1 / (K : ℝ) : ℝ) : ℂ) *
              ∑ i : Fin K, ((Pi.single i (1 : ℂ) : Fin K → ℂ) a₁ * (Pi.single i (1 : ℂ) : Fin K → ℂ) b₁) *
                star ((Pi.single i (1 : ℂ) : Fin K → ℂ) a₂ * (Pi.single i (1 : ℂ) : Fin K → ℂ) b₂)) *
              γ.τ_s (a', b') (x', y'))) *
          star (γ.U_shield a₂ b₂ (a₂', b₂') (x', y')) := fun x' => by
      rw [Finset.sum_eq_single b₂]
      · refine Finset.sum_congr rfl fun y' _ => ?_
        simp only [and_self, ↓reduceIte, hrhs_collapse]
      · intro y _ hy; refine Finset.sum_eq_zero fun y' _ => by simp [Ne.symm hy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Finset.sum_congr rfl fun x' _ => hstep x']
    by_cases h1 : a₁ = b₁ ∧ a₂ = b₂ ∧ a₁ = a₂
    · rcases h1 with ⟨rfl, rfl, rfl⟩
      have hone_sum : (∑ i : Fin K, ((Pi.single i (1 : ℂ) : Fin K → ℂ) a₁ * (Pi.single i (1 : ℂ) : Fin K → ℂ) a₁) *
          star ((Pi.single i (1 : ℂ) : Fin K → ℂ) a₁ * (Pi.single i (1 : ℂ) : Fin K → ℂ) a₁)) = 1 := by
        rw [Finset.sum_eq_single a₁]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hone_sum]
      symm
      rw [Finset.sum_eq_single a₁]
      · simp only [Pi.single_eq_same, mul_one, star_one, one_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ =>
          Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
      · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hzero_sum : (∑ i : Fin K, ((Pi.single i (1 : ℂ) : Fin K → ℂ) a₁ * (Pi.single i (1 : ℂ) : Fin K → ℂ) b₁) *
          star ((Pi.single i (1 : ℂ) : Fin K → ℂ) a₂ * (Pi.single i (1 : ℂ) : Fin K → ℂ) b₂)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi1 : a₁ = i
        · subst hi1
          by_cases hi2 : b₁ = a₁
          · by_cases hi3 : a₂ = a₁
            · have hi4 : b₂ ≠ a₁ := fun h => h1 ⟨hi2.symm, hi3.trans h.symm, hi3.symm⟩
              simp [Pi.single_eq_of_ne hi4]
            · simp [Pi.single_eq_of_ne hi3]
          · simp [Pi.single_eq_of_ne hi2]
        · simp [Pi.single_eq_of_ne hi1]
      rw [hzero_sum]
      simp only [mul_zero, zero_mul, Finset.sum_const_zero]
      symm; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
      by_cases hi1 : a₁ = i
      · subst hi1
        by_cases hi2 : b₁ = a₁
        · by_cases hi3 : a₂ = a₁
          · have hi4 : b₂ ≠ a₁ := fun h => h1 ⟨hi2.symm, hi3.trans h.symm, hi3.symm⟩
            simp [Pi.single_eq_of_ne hi4]
          · simp [Pi.single_eq_of_ne hi3]
        · simp [Pi.single_eq_of_ne hi2]
      · simp [Pi.single_eq_of_ne hi1]
  · intro x _ hx
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y _ =>
      Finset.sum_eq_zero fun y' _ => by simp [Ne.symm hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ### Part 2: Elementary `E_R` bounds and mixture continuity (no Donald–Horodecki needed) -/

/-- Upper bound `E_R(ρ) ≤ log₂(|A| · |B|)` for every density matrix `ρ` on `A × B`. -/
lemma relEntEntang_le_log2_card {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty A] [Nonempty B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    relEntEntang ρ ≤ log2 ((Fintype.card A * Fintype.card B : ℕ) : ℝ) := by
  let D : ℕ := Fintype.card A * Fintype.card B
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  let σ₀ : Matrix (A × B) (A × B) ℂ := ((1 / (D : ℝ) : ℝ) : ℂ) • 1
  have hσ₀_SEP : σ₀ ∈ SEP A B := maxMixed_mem_SEP
  have hσ₀_pos : IsStrictlyPos σ₀ := by
    have h := posSemidef_add_smul_one_strictlyPos (Matrix.PosSemidef.zero (n := A × B) (R := ℂ)) (div_pos one_pos hD_pos)
    have heq : σ₀ = 0 + (((1 / (D : ℝ) : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)) := (zero_add _).symm
    rw [heq]; exact h
  refine le_trans (relEntEntang_le_qRelEnt hρ hσ₀_SEP (suppIncluded_of_isStrictlyPos ρ hσ₀_pos)) ?_
  have hsc := qRelEnt_smul_right hρ.1 Matrix.PosSemidef.one (fun _ h => by rw [Matrix.one_mulVec] at h; rw [h, Matrix.mulVec_zero]) (div_pos one_pos hD_pos)
  rw [hρ.2, Complex.one_re, one_mul] at hsc
  have hq1 : qRelEnt ρ 1 ≤ 0 := by
    rw [qRelEnt_eq_trace_log hρ.1 Matrix.PosSemidef.one (fun _ h => by rw [Matrix.one_mulVec] at h; rw [h, Matrix.mulVec_zero])]
    have hlog1 : matLog (1 : Matrix (A × B) (A × B) ℂ) = 0 := by
      have hH : (1 : Matrix (A × B) (A × B) ℂ).IsHermitian := Matrix.isHermitian_one
      rw [matLog_eq_of_isHermitian hH]
      have heig : ∀ j, hH.eigenvalues j = 1 := fun j => by
        have hv := eigenvec_mulVec hH j
        rw [Matrix.one_mulVec] at hv
        have hnorm := eigenvec_norm_one hH j
        have hnz : (fun k => (hH.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ) k j) ≠ 0 := by
          intro h0; rw [h0] at hnorm; simp at hnorm
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hnz
        have hk' := congrFun hv k
        simp only [Pi.smul_apply, smul_eq_mul] at hk'
        have hc : ((hH.eigenvalues j : ℝ) : ℂ) = 1 := by
          have := mul_right_cancel₀ hk (hk'.symm.trans (one_mul _).symm)
          exact this
        exact_mod_cast hc
      have hdiag : Matrix.diagonal (fun j => ((if 0 < hH.eigenvalues j then log2 (hH.eigenvalues j) else 0 : ℝ) : ℂ)) = 0 := by
        ext i j; by_cases hij : i = j <;> simp [hij, heig, log2]
      rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]
    rw [hlog1, sub_zero]
    -- `Tr(ρ log ρ) ≤ 0` because all eigenvalues of `ρ` lie in `[0, 1]`
    have hρH := hρ.1.isHermitian
    have htr_le : (ρ * matLog ρ).trace.re ≤ 0 := by
      unfold matLog
      rw [trace_mul_matFunc_re _ ρ hρH]
      refine Finset.sum_nonpos fun j _ => ?_
      have hdiag_eq : ((hρH.eigenvectorUnitary.1ᴴ * ρ *
          hρH.eigenvectorUnitary.1) j j).re = hρH.eigenvalues j := by
        have h1 : hρH.eigenvectorUnitary.1ᴴ * ρ *
            hρH.eigenvectorUnitary.1 = Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) := by
          conv_lhs => arg 1; arg 2; rw [spectral_decomp_mat hρH]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc _ hρH.eigenvectorUnitary.1, eigenvectorUnitary_mul_left hρH,
            Matrix.one_mul, Matrix.mul_one]
        rw [h1]; simp
      rw [hdiag_eq]
      by_cases hp : 0 < hρH.eigenvalues j
      · simp only [hp, ↓reduceIte]
        have hle1 : hρH.eigenvalues j ≤ 1 := by
          have hsum : ∑ i, hρH.eigenvalues i = 1 := by
            have hc : ρ.trace = ∑ i, (hρH.eigenvalues i : ℂ) := by
              conv_lhs => rw [spectral_decomp_mat hρH]
              rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigenvectorUnitary_mul_left hρH, Matrix.one_mul]
              simp [Matrix.trace, Matrix.diag]
            have hr := congrArg Complex.re hc
            rw [hρ.2, Complex.one_re, Complex.re_sum] at hr
            simpa using hr.symm
          exact le_trans (Finset.single_le_sum (fun i _ => hρ.1.eigenvalues_nonneg i) (Finset.mem_univ j)) hsum.le
        have hlog_le : log2 (hρH.eigenvalues j) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp.le hle1) (Real.log_pos one_lt_two).le
        exact mul_nonpos_of_nonneg_of_nonpos hp.le hlog_le
      · simp [hp]
    exact htr_le
  have hlog_inv : -log2 (1 / (D : ℝ)) = log2 (D : ℝ) := by
    unfold log2; rw [one_div, Real.log_inv, neg_div, neg_neg]
  change qRelEnt ρ (((1 / (D : ℝ) : ℝ) : ℂ) • 1) ≤ log2 (D : ℝ)
  rw [hsc, ← hlog_inv]; linarith

/-- Convexity of `E_R`: `E_R(p ρ₁ + (1 - p) ρ₂) ≤ p E_R(ρ₁) + (1 - p) E_R(ρ₂)`. -/
lemma relEntEntang_convex_comb {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty A] [Nonempty B]
    {ρ₁ ρ₂ : Matrix (A × B) (A × B) ℂ} (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    relEntEntang ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) ≤
      p * relEntEntang ρ₁ + (1 - p) * relEntEntang ρ₂ := by
  have hmix : IsDensityMatrix ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) := by
    refine ⟨(hρ₁.1.smul (Complex.zero_le_real.mpr hp0)).add (hρ₂.1.smul (Complex.zero_le_real.mpr (by linarith))), ?_⟩
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ₁.2, hρ₂.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    push_cast; ring
  -- For any `σ₁, σ₂ ∈ SEP` with `suppIncluded ρ₁ σ₁` and `suppIncluded ρ₂ σ₂`,
  -- `σ := p σ₁ + (1 - p) σ₂ ∈ SEP` gives `E_R(mix) ≤ D(mix ‖ σ) ≤ p D(ρ₁ ‖ σ₁) + (1 - p) D(ρ₂ ‖ σ₂)`.
  have hpair : ∀ σ₁ ∈ SEP A B, suppIncluded ρ₁ σ₁ → ∀ σ₂ ∈ SEP A B, suppIncluded ρ₂ σ₂ →
      relEntEntang ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) ≤ p * qRelEnt ρ₁ σ₁ + (1 - p) * qRelEnt ρ₂ σ₂ := by
    intro σ₁ hσ₁ hs₁ σ₂ hσ₂ hs₂
    have hσ₁_psd := posSemidef_of_mem_coneSEP hσ₁.1
    have hσ₂_psd := posSemidef_of_mem_coneSEP hσ₂.1
    let σ := (p : ℂ) • σ₁ + ((1 - p : ℝ) : ℂ) • σ₂
    have hσ_SEP : σ ∈ SEP A B := by
      refine ⟨add_mem_coneSEP (smul_mem_coneSEP hσ₁.1 hp0) (smul_mem_coneSEP hσ₂.1 (by linarith)), ?_⟩
      simp only [σ, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hσ₁.2, hσ₂.2, mul_one]
      push_cast; ring
    have hsupp_mix : suppIncluded ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) σ := by
      intro v hv
      have hq0 : (star v ⬝ᵥ σ.mulVec v).re = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]
      have hq_split : (star v ⬝ᵥ σ.mulVec v).re =
          p * (star v ⬝ᵥ σ₁.mulVec v).re + (1 - p) * (star v ⬝ᵥ σ₂.mulVec v).re := by
        simp only [σ, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
      rw [hq_split] at hq0
      have h1_nn : 0 ≤ p * (star v ⬝ᵥ σ₁.mulVec v).re := mul_nonneg hp0 (hσ₁_psd.re_dotProduct_nonneg v)
      have h2_nn : 0 ≤ (1 - p) * (star v ⬝ᵥ σ₂.mulVec v).re := mul_nonneg (by linarith) (hσ₂_psd.re_dotProduct_nonneg v)
      have h1_eq : p * (star v ⬝ᵥ σ₁.mulVec v).re = 0 := by linarith
      have h2_eq : (1 - p) * (star v ⬝ᵥ σ₂.mulVec v).re = 0 := by linarith
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      have hA : (p : ℂ) • ρ₁.mulVec v = 0 := by
        rcases mul_eq_zero.mp h1_eq with hpz | hqv
        · rw [hpz, Complex.ofReal_zero, zero_smul]
        · rw [hs₁ v (posSemidef_mulVec_eq_zero_of_quad_eq_zero hσ₁_psd hqv), smul_zero]
      have hB : ((1 - p : ℝ) : ℂ) • ρ₂.mulVec v = 0 := by
        rcases mul_eq_zero.mp h2_eq with h1pz | hqv
        · rw [h1pz, Complex.ofReal_zero, zero_smul]
        · rw [hs₂ v (posSemidef_mulVec_eq_zero_of_quad_eq_zero hσ₂_psd hqv), smul_zero]
      rw [hA, hB, add_zero]
    refine le_trans (relEntEntang_le_qRelEnt hmix hσ_SEP hsupp_mix) ?_
    -- Use `qRelEnt_add_le` and `qRelEnt_smul_both`!
    by_cases hpz : p = 0
    · subst hpz; simp [σ]
    · by_cases hp1' : p = 1
      · subst hp1'; simp [σ]
      · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
        have h1p_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 hp1']
        have hadd := qRelEnt_add_le
          (hρ₁.1.smul (show (0 : ℂ) ≤ (p : ℂ) from Complex.zero_le_real.mpr hp0))
          (hρ₂.1.smul (show (0 : ℂ) ≤ ((1 - p : ℝ) : ℂ) from Complex.zero_le_real.mpr (by linarith)))
          (hσ₁_psd.smul (show (0 : ℂ) ≤ (p : ℂ) from Complex.zero_le_real.mpr hp0))
          (hσ₂_psd.smul (show (0 : ℂ) ≤ ((1 - p : ℝ) : ℂ) from Complex.zero_le_real.mpr (by linarith)))
          (fun v hv => by
            rw [Matrix.smul_mulVec] at hv ⊢
            rw [hs₁ v ((smul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr hp_pos.ne')), smul_zero])
          (fun v hv => by
            rw [Matrix.smul_mulVec] at hv ⊢
            rw [hs₂ v ((smul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr h1p_pos.ne')), smul_zero])
        rw [qRelEnt_smul_both hρ₁.1 hσ₁_psd hs₁ hp_pos,
            qRelEnt_smul_both hρ₂.1 hσ₂_psd hs₂ h1p_pos] at hadd
        exact hadd
  -- Take infimum over `σ₁` and `σ₂`
  by_cases hpz : p = 0
  · subst hpz
    have hmix_eq : ((0 : ℝ) : ℂ) • ρ₁ + ((1 - 0 : ℝ) : ℂ) • ρ₂ = ρ₂ := by simp
    rw [hmix_eq]; simp
  · by_cases hp1' : p = 1
    · subst hp1'
      have hmix_eq : ((1 : ℝ) : ℂ) • ρ₁ + ((1 - 1 : ℝ) : ℂ) • ρ₂ = ρ₁ := by simp
      rw [hmix_eq]; simp
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
      have h1p_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 hp1']
      have h1 : ∀ σ₂ ∈ SEP A B, suppIncluded ρ₂ σ₂ →
          (relEntEntang ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) - (1 - p) * qRelEnt ρ₂ σ₂) / p ≤ relEntEntang ρ₁ := by
        intro σ₂ hσ₂ hs₂
        refine le_relEntEntang_of_forall fun σ₁ hσ₁ hs₁ => ?_
        rw [div_le_iff₀ hp_pos]
        linarith [hpair σ₁ hσ₁ hs₁ σ₂ hσ₂ hs₂]
      have h2 : (relEntEntang ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) - p * relEntEntang ρ₁) / (1 - p) ≤ relEntEntang ρ₂ := by
        refine le_relEntEntang_of_forall fun σ₂ hσ₂ hs₂ => ?_
        rw [div_le_iff₀ h1p_pos]
        have := h1 σ₂ hσ₂ hs₂
        rw [div_le_iff₀ hp_pos] at this
        linarith
      rw [div_le_iff₀ h1p_pos] at h2
      linarith

/-- Lower bound for mixing: `p E_R(ρ₁) + (1 - p) E_R(ρ₂) + p log₂ p + (1 - p) log₂ (1 - p) ≤ E_R(p ρ₁ + (1 - p) ρ₂)`.
Proved in 10 lines via operator monotonicity of `log` (`trace_mul_matLog_mono`) — no Donald–Horodecki needed! -/
lemma relEntEntang_mix_lower {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty A] [Nonempty B]
    {ρ₁ ρ₂ : Matrix (A × B) (A × B) ℂ} (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * relEntEntang ρ₁ + (1 - p) * relEntEntang ρ₂ + p * log2 p + (1 - p) * log2 (1 - p) ≤
      relEntEntang ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) := by
  let ρ := (p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂
  have hρ : IsDensityMatrix ρ := by
    refine ⟨(hρ₁.1.smul (Complex.zero_le_real.mpr hp0.le)).add (hρ₂.1.smul (Complex.zero_le_real.mpr (by linarith))), ?_⟩
    simp only [ρ, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hρ₁.2, hρ₂.2, mul_one]
    push_cast; ring
  refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
  have hσ_psd := posSemidef_of_mem_coneSEP hσ.1
  -- Both `suppIncluded ρ₁ σ` and `suppIncluded ρ₂ σ` hold!
  have hs₁ : suppIncluded ρ₁ σ := fun v hv => by
    have h0 : ρ.mulVec v = 0 := hsupp v hv
    have hq0 : (star v ⬝ᵥ ρ.mulVec v).re = 0 := by rw [h0, dotProduct_zero, Complex.zero_re]
    have hsplit : (star v ⬝ᵥ ρ.mulVec v).re =
        p * (star v ⬝ᵥ ρ₁.mulVec v).re + (1 - p) * (star v ⬝ᵥ ρ₂.mulVec v).re := by
      simp only [ρ, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    rw [hsplit] at hq0
    have h1 : 0 ≤ p * (star v ⬝ᵥ ρ₁.mulVec v).re := mul_nonneg hp0.le (by simpa [RCLike.re_to_complex] using hρ₁.1.re_dotProduct_nonneg v)
    have h2 : 0 ≤ (1 - p) * (star v ⬝ᵥ ρ₂.mulVec v).re := mul_nonneg (show 0 ≤ 1 - p by linarith) (by simpa [RCLike.re_to_complex] using hρ₂.1.re_dotProduct_nonneg v)
    have h10 : p * (star v ⬝ᵥ ρ₁.mulVec v).re = 0 := by linarith
    have hq1 : (star v ⬝ᵥ ρ₁.mulVec v).re = 0 := (mul_eq_zero.mp h10).resolve_left hp0.ne'
    exact posSemidef_mulVec_eq_zero_of_quad_eq_zero hρ₁.1 hq1
  have hs₂ : suppIncluded ρ₂ σ := fun v hv => by
    have h0 : ρ.mulVec v = 0 := hsupp v hv
    have hq0 : (star v ⬝ᵥ ρ.mulVec v).re = 0 := by rw [h0, dotProduct_zero, Complex.zero_re]
    have hsplit : (star v ⬝ᵥ ρ.mulVec v).re =
        p * (star v ⬝ᵥ ρ₁.mulVec v).re + (1 - p) * (star v ⬝ᵥ ρ₂.mulVec v).re := by
      simp only [ρ, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    rw [hsplit] at hq0
    have h1 : 0 ≤ p * (star v ⬝ᵥ ρ₁.mulVec v).re := mul_nonneg hp0.le (by simpa [RCLike.re_to_complex] using hρ₁.1.re_dotProduct_nonneg v)
    have h2 : 0 ≤ (1 - p) * (star v ⬝ᵥ ρ₂.mulVec v).re := mul_nonneg (show 0 ≤ 1 - p by linarith) (by simpa [RCLike.re_to_complex] using hρ₂.1.re_dotProduct_nonneg v)
    have h20 : (1 - p) * (star v ⬝ᵥ ρ₂.mulVec v).re = 0 := by linarith
    have hq2 : (star v ⬝ᵥ ρ₂.mulVec v).re = 0 := (mul_eq_zero.mp h20).resolve_left (by linarith)
    exact posSemidef_mulVec_eq_zero_of_quad_eq_zero hρ₂.1 hq2
  have hle₁ : (ρ₁ * matLog ρ₁).trace.re + log2 p ≤ (ρ₁ * matLog ρ).trace.re := by
    have hs_p : suppIncluded ρ₁ ((p : ℂ) • ρ₁) := fun v hv => by
      rw [Matrix.smul_mulVec] at hv
      exact (smul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr hp0.ne')
    have hs_ρ : suppIncluded ρ₁ ρ := fun v hv => by
      have hq0 : (star v ⬝ᵥ ρ.mulVec v).re = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]
      have hsplit : (star v ⬝ᵥ ρ.mulVec v).re =
          p * (star v ⬝ᵥ ρ₁.mulVec v).re + (1 - p) * (star v ⬝ᵥ ρ₂.mulVec v).re := by
        simp only [ρ, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
      rw [hsplit] at hq0
      have h1 : 0 ≤ p * (star v ⬝ᵥ ρ₁.mulVec v).re := mul_nonneg hp0.le (by simpa [RCLike.re_to_complex] using hρ₁.1.re_dotProduct_nonneg v)
      have h2 : 0 ≤ (1 - p) * (star v ⬝ᵥ ρ₂.mulVec v).re := mul_nonneg (show 0 ≤ 1 - p by linarith) (by simpa [RCLike.re_to_complex] using hρ₂.1.re_dotProduct_nonneg v)
      have h10 : p * (star v ⬝ᵥ ρ₁.mulVec v).re = 0 := by linarith
      exact posSemidef_mulVec_eq_zero_of_quad_eq_zero hρ₁.1 ((mul_eq_zero.mp h10).resolve_left hp0.ne')
    have hmono := qRelEnt_mono_right hρ₁.1 (hρ₁.1.smul (Complex.zero_le_real.mpr hp0.le)) hρ.1 hs_p
      (by
        have heq : ρ - (p : ℂ) • ρ₁ = ((1 - p : ℝ) : ℂ) • ρ₂ := by dsimp [ρ]; abel
        rw [heq]; exact hρ₂.1.smul (Complex.zero_le_real.mpr (by linarith)))
    rw [qRelEnt_smul_right hρ₁.1 hρ₁.1 (fun _ h => h) hp0, hρ₁.2, Complex.one_re, one_mul,
      qRelEnt_eq_trace_log hρ₁.1 hρ₁.1 (fun _ h => h), sub_self, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re, zero_sub,
      qRelEnt_eq_trace_log hρ₁.1 hρ.1 hs_ρ, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hmono
    linarith
  have hle₂ : (ρ₂ * matLog ρ₂).trace.re + log2 (1 - p) ≤ (ρ₂ * matLog ρ).trace.re := by
    have h1p_pos : 0 < 1 - p := by linarith
    have hs_p : suppIncluded ρ₂ (((1 - p : ℝ) : ℂ) • ρ₂) := fun v hv => by
      rw [Matrix.smul_mulVec] at hv
      exact (smul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr h1p_pos.ne')
    have hs_ρ : suppIncluded ρ₂ ρ := fun v hv => by
      have hq0 : (star v ⬝ᵥ ρ.mulVec v).re = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]
      have hsplit : (star v ⬝ᵥ ρ.mulVec v).re =
          p * (star v ⬝ᵥ ρ₁.mulVec v).re + (1 - p) * (star v ⬝ᵥ ρ₂.mulVec v).re := by
        simp only [ρ, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
      rw [hsplit] at hq0
      have h1 : 0 ≤ p * (star v ⬝ᵥ ρ₁.mulVec v).re := mul_nonneg hp0.le (by simpa [RCLike.re_to_complex] using hρ₁.1.re_dotProduct_nonneg v)
      have h2 : 0 ≤ (1 - p) * (star v ⬝ᵥ ρ₂.mulVec v).re := mul_nonneg h1p_pos.le (by simpa [RCLike.re_to_complex] using hρ₂.1.re_dotProduct_nonneg v)
      have h20 : (1 - p) * (star v ⬝ᵥ ρ₂.mulVec v).re = 0 := by linarith
      exact posSemidef_mulVec_eq_zero_of_quad_eq_zero hρ₂.1 ((mul_eq_zero.mp h20).resolve_left h1p_pos.ne')
    have hmono := qRelEnt_mono_right hρ₂.1 (hρ₂.1.smul (Complex.zero_le_real.mpr h1p_pos.le)) hρ.1 hs_p
      (by
        have heq : ρ - ((1 - p : ℝ) : ℂ) • ρ₂ = (p : ℂ) • ρ₁ := by dsimp [ρ]; abel
        rw [heq]; exact hρ₁.1.smul (Complex.zero_le_real.mpr hp0.le))
    rw [qRelEnt_smul_right hρ₂.1 hρ₂.1 (fun _ h => h) h1p_pos, hρ₂.2, Complex.one_re, one_mul,
      qRelEnt_eq_trace_log hρ₂.1 hρ₂.1 (fun _ h => h), sub_self, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re, zero_sub,
      qRelEnt_eq_trace_log hρ₂.1 hρ.1 hs_ρ, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hmono
    linarith
  have hD_le : p * qRelEnt ρ₁ σ + (1 - p) * qRelEnt ρ₂ σ + p * log2 p + (1 - p) * log2 (1 - p) ≤
      qRelEnt ρ σ := by
    rw [qRelEnt_eq_trace_log hρ₁.1 hσ_psd hs₁, qRelEnt_eq_trace_log hρ₂.1 hσ_psd hs₂,
      qRelEnt_eq_trace_log hρ.1 hσ_psd hsupp,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re]
    have hlin1 : (ρ * matLog ρ).trace.re =
        p * (ρ₁ * matLog ρ).trace.re + (1 - p) * (ρ₂ * matLog ρ).trace.re := by
      simp only [ρ, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
    have hlin2 : (ρ * matLog σ).trace.re =
        p * (ρ₁ * matLog σ).trace.re + (1 - p) * (ρ₂ * matLog σ).trace.re := by
      simp only [ρ, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
    rw [hlin1, hlin2]
    nlinarith
  have hE₁ := relEntEntang_le_qRelEnt hρ₁ hσ hs₁
  have hE₂ := relEntEntang_le_qRelEnt hρ₂ hσ hs₂
  nlinarith

/-- Mixture continuity at `ε → 0+`: for any density matrices `ρ, τ`,
`E_R((1 - ε) ρ + ε τ) → E_R(ρ)` as `ε → 0+` along `1 / (n + 2)`. -/
lemma relEntEntang_mix_tendsto {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty A] [Nonempty B]
    {ρ τ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ) :
    Tendsto (fun n : ℕ =>
      let ε : ℝ := 1 / ((n : ℝ) + 2)
      relEntEntang (((1 - ε : ℝ) : ℂ) • ρ + (ε : ℂ) • τ)) atTop (𝓝 (relEntEntang ρ)) := by
  have hε0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_inv_nat_add_two
  have h1mε : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hε0
  have hup_tend : Tendsto (fun n : ℕ =>
      (1 - 1 / ((n : ℝ) + 2)) * relEntEntang ρ + (1 / ((n : ℝ) + 2)) * relEntEntang τ)
      atTop (𝓝 (relEntEntang ρ)) := by
    simpa using (h1mε.mul_const (relEntEntang ρ)).add (hε0.mul_const (relEntEntang τ))
  have hεlog : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2)) * log2 (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x * Real.log x) (𝓝 0) (𝓝 0) := by
      simpa using Real.continuous_mul_log.tendsto 0
    have h1 := (h0.comp hε0).div_const (Real.log 2)
    have h2 : (fun n : ℕ => (1 / ((n : ℝ) + 2)) * log2 (1 / ((n : ℝ) + 2))) =
        fun n : ℕ => ((1 / ((n : ℝ) + 2)) * Real.log (1 / ((n : ℝ) + 2))) / Real.log 2 := by
      ext n; unfold log2; ring
    rw [h2]; simpa using h1
  have h1mεlog : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * log2 (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun n : ℕ => log2 (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      have h1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1mε).div_const (Real.log 2)
      simpa [log2] using h1
    simpa using h1mε.mul hlog1
  have hlow_tend : Tendsto (fun n : ℕ =>
      (1 - 1 / ((n : ℝ) + 2)) * relEntEntang ρ + (1 / ((n : ℝ) + 2)) * relEntEntang τ +
      (1 - 1 / ((n : ℝ) + 2)) * log2 (1 - 1 / ((n : ℝ) + 2)) +
      (1 / ((n : ℝ) + 2)) * log2 (1 / ((n : ℝ) + 2))) atTop (𝓝 (relEntEntang ρ)) := by
    simpa using (hup_tend.add h1mεlog).add hεlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hup_tend
    (eventually_atTop.mpr ⟨0, fun n _ => ?_⟩) (eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
  · have hε_pos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    have hε_lt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h := relEntEntang_mix_lower hρ hτ (p := 1 - 1 / ((n : ℝ) + 2)) (by linarith) (by linarith)
    simpa [sub_sub_cancel] using h
  · have hε_pos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    have hε_lt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h := relEntEntang_convex_comb hρ hτ (p := 1 - 1 / ((n : ℝ) + 2)) (by linarith) (by linarith)
    simpa [sub_sub_cancel] using h

/-! ### Part 3: Compactness of `SEP` and existence of strictly positive minimizers -/

private lemma isStrictlyPos_add_posSemidef {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A B : Matrix I I ℂ} (hA : IsStrictlyPos A) (hB : B.PosSemidef) :
    IsStrictlyPos (A + B) := by
  have hAH := hA.1.isHermitian
  let lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty hAH.eigenvalues
  have hlmin_pos : 0 < lmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ => hA.2 k
  have hA_sub : (A - (lmin : ℂ) • 1).PosSemidef := by
    have h1 : A - (lmin : ℂ) • 1 =
        hAH.eigenvectorUnitary.1 *
          Matrix.diagonal (fun k => ((hAH.eigenvalues k - lmin : ℝ) : ℂ)) *
          hAH.eigenvectorUnitary.1ᴴ := by
      have hUU' := mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hAH)
      conv_lhs => rw [spectral_decomp_mat hAH]
      have h1_eq : (lmin : ℂ) • (1 : Matrix I I ℂ) =
          hAH.eigenvectorUnitary.1 * Matrix.diagonal (fun _ => (lmin : ℂ)) * hAH.eigenvectorUnitary.1ᴴ := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
      rw [h1_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h1]
    exact (Matrix.PosSemidef.diagonal fun k => Complex.zero_le_real.mpr
      (by linarith [Finset.inf'_le hAH.eigenvalues (Finset.mem_univ k)])).mul_mul_conjTranspose_same _
  have heq : A + B = ((A - (lmin : ℂ) • 1) + B) + (lmin : ℂ) • 1 := by abel
  rw [heq]
  exact posSemidef_add_smul_one_strictlyPos (hA_sub.add hB) hlmin_pos

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs_int : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      have h1 := IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have h2 : (∑ j ∈ s, f j) = fun x => ∑ j ∈ s, f j x := by ext x; simp
      rwa [h2] at h1
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hs_int,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- `SEP A B` is compact in `Matrix (A × B) (A × B) ℂ` (Carathéodory + compactness of unit spheres). -/
lemma isCompact_SEP {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty A] [Nonempty B] :
    IsCompact (SEP A B) := by
  -- Step 1: Compactness of unit spheres `S_A` and `S_B`
  let SA : Set (A → ℂ) := { u | vecNormSq u = 1 }
  let SB : Set (B → ℂ) := { v | vecNormSq v = 1 }
  have hcont_normSq_A : Continuous (vecNormSq : (A → ℂ) → ℝ) := by
    unfold vecNormSq; fun_prop
  have hcont_normSq_B : Continuous (vecNormSq : (B → ℂ) → ℝ) := by
    unfold vecNormSq; fun_prop
  have hSA_compact : IsCompact SA := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hcont_normSq_A continuous_const) ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    have hsq : ‖u a‖ ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (fun x _ => sq_nonneg ‖u x‖) (Finset.mem_univ a)
      have hu1 : ∑ x, ‖u x‖ ^ 2 = 1 := hu
      linarith
    nlinarith [norm_nonneg (u a)]
  have hSB_compact : IsCompact SB := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hcont_normSq_B continuous_const) ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro b
    have hsq : ‖v b‖ ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (fun x _ => sq_nonneg ‖v x‖) (Finset.mem_univ b)
      have hv1 : ∑ x, ‖v x‖ ^ 2 = 1 := hv
      linarith
    nlinarith [norm_nonneg (v b)]
  -- Step 2: Compactness of pure product states `PureSEP`
  let mkPure : (A → ℂ) × (B → ℂ) → Matrix (A × B) (A × B) ℂ :=
    fun p => outerProd (prodVec p.1 p.2)
  have hmkPure_cont : Continuous mkPure := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun p : (A → ℂ) × (B → ℂ) => p.1 i.1 * p.2 i.2 * star (p.1 j.1 * p.2 j.2))
    fun_prop
  let PureSEP : Set (Matrix (A × B) (A × B) ℂ) := mkPure '' (SA ×ˢ SB)
  have hPure_compact : IsCompact PureSEP := (hSA_compact.prod hSB_compact).image hmkPure_cont
  -- Step 3: `SEP A B = convexHull ℝ PureSEP`
  have hSEP_eq : SEP A B = convexHull ℝ PureSEP := by
    apply Set.Subset.antisymm
    · intro σ ⟨⟨m, c, u, v, hc, hσ⟩, htr⟩
      -- Normalize each nonzero term `(c k) • kron (outerProd (u k)) (outerProd (v k))`
      let w : Fin m → ℝ := fun k => c k * vecNormSq (u k) * vecNormSq (v k)
      have hw_nn : ∀ k, 0 ≤ w k := fun k =>
        mul_nonneg (mul_nonneg (hc k) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hw_sum : ∑ k : Fin m, w k = 1 := by
        have hc_tr : σ.trace = ∑ k : Fin m, (w k : ℂ) := by
          rw [hσ, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.trace_smul, kron_trace, outerProd_trace, outerProd_trace, smul_eq_mul]
          push_cast [w]; ring
        have hr := congrArg Complex.re hc_tr
        rw [htr, Complex.one_re, Complex.re_sum] at hr
        simpa using hr.symm
      obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›
      let u₀ : A → ℂ := Pi.single a₀ 1
      let v₀ : B → ℂ := Pi.single b₀ 1
      have hu₀ : u₀ ∈ SA := by
        show vecNormSq u₀ = 1; simp only [vecNormSq, u₀]
        rw [Finset.sum_eq_single a₀] <;> simp +contextual [Pi.single_eq_of_ne]
      have hv₀ : v₀ ∈ SB := by
        show vecNormSq v₀ = 1; simp only [vecNormSq, v₀]
        rw [Finset.sum_eq_single b₀] <;> simp +contextual [Pi.single_eq_of_ne]
      let P : Fin m → Matrix (A × B) (A × B) ℂ := fun k =>
        if h : vecNormSq (u k) = 0 ∨ vecNormSq (v k) = 0 then mkPure (u₀, v₀)
        else mkPure (((Real.sqrt (vecNormSq (u k)))⁻¹ : ℂ) • u k,
                     ((Real.sqrt (vecNormSq (v k)))⁻¹ : ℂ) • v k)
      have hP_mem : ∀ k, P k ∈ PureSEP := fun k => by
        dsimp [P]; split_ifs with h
        · exact ⟨(u₀, v₀), ⟨hu₀, hv₀⟩, rfl⟩
        · push_neg at h
          have hu_pos : 0 < vecNormSq (u k) :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h.1)
          have hv_pos : 0 < vecNormSq (v k) :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h.2)
          refine ⟨_, ⟨?_, ?_⟩, rfl⟩
          · show vecNormSq (((Real.sqrt (vecNormSq (u k)))⁻¹ : ℂ) • u k) = 1
            have h1 : ‖((Real.sqrt (vecNormSq (u k)))⁻¹ : ℂ)‖ ^ 2 = (vecNormSq (u k))⁻¹ := by
              rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
                inv_pow, Real.sq_sqrt hu_pos.le]
            change ∑ a, ‖((Real.sqrt (vecNormSq (u k)))⁻¹ : ℂ) * u k a‖ ^ 2 = 1
            simp_rw [norm_mul, mul_pow, h1, ← Finset.mul_sum]; exact inv_mul_cancel₀ hu_pos.ne'
          · show vecNormSq (((Real.sqrt (vecNormSq (v k)))⁻¹ : ℂ) • v k) = 1
            have h1 : ‖((Real.sqrt (vecNormSq (v k)))⁻¹ : ℂ)‖ ^ 2 = (vecNormSq (v k))⁻¹ := by
              rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
                inv_pow, Real.sq_sqrt hv_pos.le]
            change ∑ b, ‖((Real.sqrt (vecNormSq (v k)))⁻¹ : ℂ) * v k b‖ ^ 2 = 1
            simp_rw [norm_mul, mul_pow, h1, ← Finset.mul_sum]; exact inv_mul_cancel₀ hv_pos.ne'
      have hσ_eq : σ = ∑ k : Fin m, w k • P k := by
        rw [hσ]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [P]; split_ifs with h
        · have hw0 : w k = 0 := by rcases h with h0 | h0 <;> simp [w, h0]
          rw [hw0, zero_smul]
          rcases h with h1 | h2
          · have hu0 : u k = 0 := by
              ext a
              have h0 : ‖u k a‖ ^ 2 ≤ vecNormSq (u k) := Finset.single_le_sum (fun x _ => sq_nonneg ‖u k x‖) (Finset.mem_univ a)
              rw [h1] at h0; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
            ext p q; simp [hu0, kron, outerProd]
          · have hv0 : v k = 0 := by
              ext b
              have h0 : ‖v k b‖ ^ 2 ≤ vecNormSq (v k) := Finset.single_le_sum (fun x _ => sq_nonneg ‖v k x‖) (Finset.mem_univ b)
              rw [h2] at h0; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
            ext p q; simp [hv0, kron, outerProd]
        · push_neg at h
          have hu_pos : 0 < vecNormSq (u k) :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h.1)
          have hv_pos : 0 < vecNormSq (v k) :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h.2)
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          simp only [Matrix.smul_apply, kron, outerProd, prodVec, mkPure, Matrix.kroneckerMap_apply,
            Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, star_mul',
            Complex.star_def, map_mul, w]
          have hsa : (Real.sqrt (vecNormSq (u k)) : ℂ) * (Real.sqrt (vecNormSq (u k)) : ℂ) = (vecNormSq (u k) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hu_pos.le]
          have hsb : (Real.sqrt (vecNormSq (v k)) : ℂ) * (Real.sqrt (vecNormSq (v k)) : ℂ) = (vecNormSq (v k) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv_pos.le]
          have hneA : (Real.sqrt (vecNormSq (u k)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu_pos).ne'
          have hneB : (Real.sqrt (vecNormSq (v k)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv_pos).ne'
          have hcA : (starRingEnd ℂ) ((Real.sqrt (vecNormSq (u k)))⁻¹ : ℂ) = ((Real.sqrt (vecNormSq (u k)))⁻¹ : ℂ) := by
            rw [map_inv₀, Complex.conj_ofReal]
          have hcB : (starRingEnd ℂ) ((Real.sqrt (vecNormSq (v k)))⁻¹ : ℂ) = ((Real.sqrt (vecNormSq (v k)))⁻¹ : ℂ) := by
            rw [map_inv₀, Complex.conj_ofReal]
          rw [hcA, hcB]; push_cast; rw [← hsa, ← hsb]; field_simp [hneA, hneB]
      have hcm : σ = Finset.univ.centerMass w P := by
        rw [hσ_eq]; dsimp [Finset.centerMass]; rw [hw_sum, inv_one, one_smul]
      rw [hcm]
      exact Finset.centerMass_mem_convexHull Finset.univ (fun k _ => hw_nn k) (by linarith) (fun k _ => hP_mem k)
    · -- `convexHull ℝ PureSEP ⊆ SEP A B` since `SEP A B` is convex and contains `PureSEP`
      refine convexHull_min ?_ ?_
      · rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        change outerProd (prodVec u v) ∈ SEP A B
        rw [outerProd_prodVec]
        refine ⟨outerProd_prodVec_mem_coneSEP u v, ?_⟩
        rw [kron_trace, outerProd_trace, outerProd_trace, show vecNormSq u = 1 from hu,
          show vecNormSq v = 1 from hv, Complex.ofReal_one, mul_one]
      · intro σ₁ hσ₁ σ₂ hσ₂ a b ha hb hab
        have hsmul : ∀ (r : ℝ) (M : Matrix (A × B) (A × B) ℂ), r • M = (r : ℂ) • M := fun r M => by
          ext i j; simp [Complex.real_smul]
        rw [hsmul a σ₁, hsmul b σ₂]
        refine ⟨add_mem_coneSEP (smul_mem_coneSEP hσ₁.1 ha) (smul_mem_coneSEP hσ₂.1 hb), ?_⟩
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hσ₁.2, hσ₂.2, smul_eq_mul, smul_eq_mul,
          mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  -- Step 4: Carathéodory: `convexHull ℝ PureSEP` is the continuous image of `stdSimplex ℝ (Fin N) ×ˢ (Fin N → PureSEP)`
  rw [hSEP_eq]
  let N : ℕ := Module.finrank ℝ (Matrix (A × B) (A × B) ℂ) + 1
  let eval : (Fin N → ℝ) × (Fin N → Matrix (A × B) (A × B) ℂ) → Matrix (A × B) (A × B) ℂ :=
    fun p => ∑ i : Fin N, p.1 i • p.2 i
  have heval_cont : Continuous eval := by
    dsimp [eval]; fun_prop
  have hS_compact : IsCompact (stdSimplex ℝ (Fin N) ×ˢ Set.pi Set.univ (fun _ : Fin N => PureSEP)) :=
    (isCompact_stdSimplex ℝ (Fin N)).prod (isCompact_univ_pi fun _ => hPure_compact)
  have hEq : convexHull ℝ PureSEP = eval '' (stdSimplex ℝ (Fin N) ×ˢ Set.pi Set.univ (fun _ : Fin N => PureSEP)) := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [convexHull_eq_union] at hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨t, ht_sub, ht_ind, hx_t⟩ := hx
      rw [Finset.convexHull_eq] at hx_t
      obtain ⟨w, hw_nn, hw_sum, rfl⟩ := hx_t
      have hcard : t.card ≤ N := by
        have h1 := ht_ind.card_le_finrank_succ
        have h2 : t.card ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range (Subtype.val : t → Matrix (A × B) (A × B) ℂ))) + 1 := by
          simpa [Fintype.card_coe] using h1
        exact le_trans h2 (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      -- Embed `t` into `Fin N` via `Finset.equivFin` and pad with an element of `PureSEP` with weight `0`
      obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›
      let x₀ : Matrix (A × B) (A × B) ℂ := mkPure (Pi.single a₀ 1, Pi.single b₀ 1)
      have hx₀ : x₀ ∈ PureSEP := ⟨(Pi.single a₀ 1, Pi.single b₀ 1),
        ⟨by show vecNormSq _ = 1; simp only [vecNormSq]; rw [Finset.sum_eq_single a₀] <;> simp +contextual [Pi.single_eq_of_ne],
         by show vecNormSq _ = 1; simp only [vecNormSq]; rw [Finset.sum_eq_single b₀] <;> simp +contextual [Pi.single_eq_of_ne]⟩, rfl⟩
      let e := t.equivFin
      let w' : Fin N → ℝ := fun i => if h : i.val < t.card then w (e.symm ⟨i.val, h⟩).1 else 0
      let f' : Fin N → Matrix (A × B) (A × B) ℂ := fun i => if h : i.val < t.card then (e.symm ⟨i.val, h⟩).1 else x₀
      refine ⟨(w', f'), ⟨⟨fun i => by dsimp [w']; split_ifs with h; exact hw_nn _ (e.symm ⟨i.val, h⟩).2; exact le_rfl, ?_⟩,
        fun i _ => by dsimp [f']; split_ifs with h; exact ht_sub (e.symm ⟨i.val, h⟩).2; exact hx₀⟩, ?_⟩
      · have hsum_eq : ∑ i : Fin N, w' i = ∑ y ∈ t, w y := by
          have h1 : ∑ i : Fin N, w' i = ∑ i : Fin t.card, w (e.symm i).1 := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < t.card)]
            have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < t.card), w' i = 0 :=
              Finset.sum_eq_zero fun i hi => by simp [w', (Finset.mem_filter.mp hi).2]
            rw [h0, add_zero]
            refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin t.card → ℕ) h))
              (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              (fun i hi => by simp [w', (Finset.mem_filter.mp hi).2])
          rw [h1, e.symm.sum_comp (fun y : t => w y.1), Finset.sum_coe_sort t (fun y => w y)]
        rw [hsum_eq, hw_sum]
      · dsimp [eval, Finset.centerMass]; rw [hw_sum, inv_one, one_smul]
        have h1 : ∑ i : Fin N, w' i • f' i = ∑ i : Fin t.card, w (e.symm i).1 • (e.symm i).1 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < t.card)]
          have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < t.card), w' i • f' i = 0 :=
            Finset.sum_eq_zero fun i hi => by simp [w', (Finset.mem_filter.mp hi).2]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin t.card → ℕ) h))
            (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            (fun i hi => by simp [w', f', (Finset.mem_filter.mp hi).2])
        rw [h1, e.symm.sum_comp (fun y : t => w y.1 • y.1), Finset.sum_coe_sort t (fun y => w y • y)]
    · rintro _ ⟨⟨w, f⟩, ⟨⟨hw_nn, hw_sum⟩, hf⟩, rfl⟩
      have hcm : eval (w, f) = Finset.univ.centerMass w f := by
        dsimp [eval, Finset.centerMass]; rw [hw_sum, inv_one, one_smul]
      rw [hcm]
      exact Finset.centerMass_mem_convexHull Finset.univ (fun i _ => hw_nn i) (by linarith) (fun i _ => hf i trivial)
  rw [hEq]
  exact hS_compact.image heval_cont

private lemma continuous_finset_sum' {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma isOpen_isStrictlyPos_herm {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (Herm : Submodule ℝ (Matrix I I ℂ)) (hHerm : ∀ X : Herm, X.1.IsHermitian) :
    IsOpen ({ X : Herm | IsStrictlyPos X.1 } : Set Herm) := by
  rw [isOpen_iff_mem_nhds]
  intro X hX
  have hXH := hX.1.isHermitian
  let D : ℕ := Fintype.card I
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr Fintype.card_pos
  let lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty hXH.eigenvalues
  have hlmin_pos : 0 < lmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ => hX.2 k
  let δ : ℝ := lmin / (2 * (D : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let W : Set Herm := ⋂ i : I, ⋂ j : I, { Y : Herm | ‖(Y.1 - X.1) i j‖ < δ }
  have hW_open : IsOpen W := by
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    refine isOpen_lt ?_ continuous_const
    have hcont_entry : Continuous (fun Y : Herm => (Y.1 - X.1) i j) := by
      have h1 : Continuous (fun Y : Herm => Y.1 i j) := by
        have hval : Continuous (fun Y : Herm => (Y.1 : I → I → ℂ)) := continuous_subtype_val
        exact (continuous_apply j).comp ((continuous_apply i).comp hval)
      change Continuous (fun Y : Herm => Y.1 i j - X.1 i j)
      exact h1.sub continuous_const
    exact hcont_entry.norm
  have hX_W : X ∈ W := by simp [W, hδ_pos]
  refine Filter.mem_of_superset (hW_open.mem_nhds hX_W) fun Y hY => ?_
  have hY_entry : ∀ i j : I, ‖(Y.1 - X.1) i j‖ < δ := by
    simp only [W, Set.mem_iInter, Set.mem_setOf_eq] at hY
    exact hY
  have hquad_pos : ∀ v : I → ℂ, vecNormSq v = 1 → 0 < (star v ⬝ᵥ Y.1.mulVec v).re := fun v hv => by
    have hX_ge : lmin ≤ (star v ⬝ᵥ X.1.mulVec v).re := by
      have hge : (X.1 - (lmin : ℂ) • 1).PosSemidef := by
        have h1 : X.1 - (lmin : ℂ) • 1 =
            hXH.eigenvectorUnitary.1 *
              Matrix.diagonal (fun k => ((hXH.eigenvalues k - lmin : ℝ) : ℂ)) *
              hXH.eigenvectorUnitary.1ᴴ := by
          have hUU' := mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hXH)
          conv_lhs => rw [spectral_decomp_mat hXH]
          have h1_eq : (lmin : ℂ) • (1 : Matrix I I ℂ) =
              hXH.eigenvectorUnitary.1 *
                Matrix.diagonal (fun _ => (lmin : ℂ)) *
                hXH.eigenvectorUnitary.1ᴴ := by
            rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
          rw [h1_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2; ext i' j'; by_cases hij : i' = j' <;> simp [hij]
        rw [h1]
        exact (Matrix.PosSemidef.diagonal fun k => Complex.zero_le_real.mpr
          (by linarith [Finset.inf'_le hXH.eigenvalues (Finset.mem_univ k)])).mul_mul_conjTranspose_same _
      have hvv : (star v ⬝ᵥ v).re = 1 := by
        have h1 : star v ⬝ᵥ v = ((vecNormSq v : ℝ) : ℂ) := by
          simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_sum, Complex.ofReal_pow]
        rw [h1, hv, Complex.ofReal_one, Complex.one_re]
      have h0 : 0 ≤ (star v ⬝ᵥ (X.1 - (lmin : ℂ) • 1).mulVec v).re := by
        simpa [RCLike.re_to_complex] using hge.re_dotProduct_nonneg v
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, hvv, mul_one] at h0
      linarith
    have hdiff_lt : |(star v ⬝ᵥ (Y.1 - X.1).mulVec v).re| < lmin / 2 := by
      have h1 : |(star v ⬝ᵥ (Y.1 - X.1).mulVec v).re| ≤ ‖star v ⬝ᵥ (Y.1 - X.1).mulVec v‖ :=
        Complex.abs_re_le_norm _
      have hsum_v : ∑ i : I, ‖v i‖ ≤ Real.sqrt (D : ℝ) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (fun _ => (1 : ℝ)) (fun i => ‖v i‖)
        have hsq : (∑ i : I, ‖v i‖) ^ 2 ≤ (D : ℝ) := by
          have h1' : (∑ i : I, (1 : ℝ) * ‖v i‖) ^ 2 ≤ (∑ _i : I, (1 : ℝ) ^ 2) * (∑ i : I, ‖v i‖ ^ 2) := hcs
          simpa [D, show ∑ i : I, ‖v i‖ ^ 2 = 1 from hv] using h1'
        have hnn : 0 ≤ ∑ i : I, ‖v i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        nlinarith [Real.sq_sqrt hD_pos.le, Real.sqrt_nonneg (D : ℝ)]
      have hsq_v : (∑ i : I, ‖v i‖) * (∑ j : I, ‖v j‖) ≤ (D : ℝ) := by
        nlinarith [Real.sq_sqrt hD_pos.le, Real.sqrt_nonneg (D : ℝ), Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (v i)]
      have hnorm_lt : ‖star v ⬝ᵥ (Y.1 - X.1).mulVec v‖ < (D : ℝ) * δ := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine lt_of_le_of_lt (norm_sum_le _ _) ?_
        have hterm : ∀ i : I, ‖∑ j : I, star (v i) * ((Y.1 - X.1) i j * v j)‖ ≤
            ‖v i‖ * δ * ∑ j : I, ‖v j‖ := fun i => by
          refine le_trans (norm_sum_le _ _) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_mul, norm_star]
          have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hY_entry i j).le (norm_nonneg (v j))) (norm_nonneg (v i))
          linarith
        have hv_pos_ex : ∃ i₀ : I, 0 < ‖v i₀‖ := by
          by_contra hall; push_neg at hall
          have h0 : vecNormSq v = 0 := Finset.sum_eq_zero fun i _ => by
            have hi : ‖v i‖ = 0 := le_antisymm (hall i) (norm_nonneg _)
            simp [hi]
          linarith [show vecNormSq v = 1 from hv]
        obtain ⟨i₀, hi₀⟩ := hv_pos_ex
        have hterm_strict : ‖∑ j : I, star (v i₀) * ((Y.1 - X.1) i₀ j * v j)‖ <
            ‖v i₀‖ * δ * ∑ j : I, ‖v j‖ := by
          refine lt_of_le_of_lt (norm_sum_le _ _) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
          · rw [norm_mul, norm_mul, norm_star]
            have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hY_entry i₀ j).le (norm_nonneg (v j))) (norm_nonneg (v i₀))
            linarith
          · rw [norm_mul, norm_mul, norm_star]
            have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (hY_entry i₀ i₀) hi₀) hi₀
            linarith
        have hsum_strict : ∑ i : I, ‖∑ j : I, star (v i) * ((Y.1 - X.1) i j * v j)‖ <
            ∑ i : I, ‖v i‖ * δ * ∑ j : I, ‖v j‖ :=
          Finset.sum_lt_sum (fun i _ => hterm i) ⟨i₀, Finset.mem_univ _, hterm_strict⟩
        refine lt_of_lt_of_le hsum_strict ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have := mul_le_mul_of_nonneg_right hsq_v hδ_pos.le
        linarith
      have h2 : (D : ℝ) * δ = lmin / 2 := by dsimp [δ]; field_simp [hD_pos.ne']
      linarith
    have hsplit : (star v ⬝ᵥ Y.1.mulVec v).re =
        (star v ⬝ᵥ X.1.mulVec v).re + (star v ⬝ᵥ (Y.1 - X.1).mulVec v).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]; ring
    linarith [(abs_le.mp hdiff_lt.le).1]
  have hY_psd : Y.1.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm Y, fun v => ?_⟩
    by_cases hv : vecNormSq v = 0
    · have hv0 : v = 0 := by
        ext i; have h0 : ‖v i‖ ^ 2 ≤ vecNormSq v := Finset.single_le_sum (fun x _ => sq_nonneg ‖v x‖) (Finset.mem_univ i)
        rw [hv] at h0; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
      simp [hv0]
    · have hv_pos : 0 < vecNormSq v := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv)
      let v' : I → ℂ := ((Real.sqrt (vecNormSq v))⁻¹ : ℂ) • v
      have hv'_norm : vecNormSq v' = 1 := by
        have h1 : ‖((Real.sqrt (vecNormSq v))⁻¹ : ℂ)‖ ^ 2 = (vecNormSq v)⁻¹ := by
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            inv_pow, Real.sq_sqrt hv_pos.le]
        change ∑ i, ‖((Real.sqrt (vecNormSq v))⁻¹ : ℂ) * v i‖ ^ 2 = 1
        simp_rw [norm_mul, mul_pow, h1, ← Finset.mul_sum]; exact inv_mul_cancel₀ hv_pos.ne'
      have hq_sc : star v ⬝ᵥ Y.1.mulVec v = (vecNormSq v : ℂ) * (star v' ⬝ᵥ Y.1.mulVec v') := by
        have hsq : (Real.sqrt (vecNormSq v) : ℂ) * (Real.sqrt (vecNormSq v) : ℂ) = (vecNormSq v : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv_pos.le]
        have hne : (Real.sqrt (vecNormSq v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv_pos).ne'
        have h1 : star v' = ((Real.sqrt (vecNormSq v))⁻¹ : ℂ) • star v := by
          ext i; simp [v', star_mul', Complex.star_def, Complex.conj_ofReal]
        rw [h1, show Y.1.mulVec v' = ((Real.sqrt (vecNormSq v))⁻¹ : ℂ) • Y.1.mulVec v from
          Matrix.mulVec_smul Y.1 _ v, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        rw [← hsq]; push_cast; field_simp [hne]
      have hre_pos : 0 < (star v ⬝ᵥ Y.1.mulVec v).re := by
        rw [hq_sc, Complex.re_ofReal_mul]; exact mul_pos hv_pos (hquad_pos v' hv'_norm)
      have him : (star v ⬝ᵥ Y.1.mulVec v).im = 0 := by
        have hconj : star (star v ⬝ᵥ Y.1.mulVec v) = star v ⬝ᵥ Y.1.mulVec v := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have h := congrFun (congrFun (hHerm Y).eq i) j
          simp only [Matrix.conjTranspose_apply] at h
          rw [h]; ring
        have h2 := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at h2
        linarith
      rw [Complex.le_def]; exact ⟨hre_pos.le, him.symm⟩
  refine ⟨hY_psd, fun j => ?_⟩
  have hYH := hY_psd.isHermitian
  let v : I → ℂ := fun i => hYH.eigenvectorUnitary.1 i j
  have hv_norm : vecNormSq v = 1 := by
    have h1 := congrFun (congrFun (eigenvectorUnitary_mul_left hYH) j) j
    have h2 : (∑ i : I, star (v i) * v i) = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, v] using h1
    have h3 : (∑ i : I, star (v i) * v i) = ((vecNormSq v : ℝ) : ℂ) := by
      simp only [vecNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul']
    rw [h3] at h2; exact_mod_cast h2
  have hquad : (star v ⬝ᵥ Y.1.mulVec v).re = hYH.eigenvalues j := by
    rw [eigenvec_mulVec hYH j, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hvv : (star v ⬝ᵥ v).re = 1 := by
      have h1 : star v ⬝ᵥ v = ((vecNormSq v : ℝ) : ℂ) := by
        simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          Complex.ofReal_sum, Complex.ofReal_pow]
      rw [h1, hv_norm, Complex.ofReal_one, Complex.one_re]
    rw [hvv, mul_one]
  rw [← hquad]; exact hquad_pos v hv_norm

/-- Any `σ ∈ SEP` with `suppIncluded ω σ` and `qRelEnt ω σ ≤ M` has all eigenvalues bounded
below by `c₀`, hence satisfies `c₀ ≤ Re ⟨v | σ | v⟩` for every unit vector `v`. -/
private lemma sep_sublevel_lower_bound {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty A] [Nonempty B]
    {ω σ : Matrix (A × B) (A × B) ℂ} (hω : IsDensityMatrix ω)
    {lamMin M c₀ : ℝ} (hlamMin_pos : 0 < lamMin)
    (hω_ge : (ω - (lamMin : ℂ) • 1).PosSemidef)
    (hc₀_le : c₀ ≤ (2 : ℝ) ^ (-(M - (ω * matLog ω).trace.re) / lamMin) / 2)
    (hσ : σ ∈ SEP A B) (hsupp : suppIncluded ω σ) (hleM : qRelEnt ω σ ≤ M) :
    ∀ v : A × B → ℂ, vecNormSq v = 1 → c₀ ≤ (star v ⬝ᵥ σ.mulVec v).re := by
  have hσ_psd := posSemidef_of_mem_coneSEP hσ.1
  have hσH := hσ_psd.isHermitian
  have hσ_pos : IsStrictlyPos σ := ⟨hσ_psd, fun j => by
    by_contra hle
    have h0 : hσH.eigenvalues j = 0 := le_antisymm (not_lt.mp hle) (hσ_psd.eigenvalues_nonneg j)
    let v : A × B → ℂ := fun i => (hσH.eigenvectorUnitary : Matrix _ _ ℂ) i j
    have hσv : σ.mulVec v = 0 := by rw [eigenvec_mulVec hσH j, h0, Complex.ofReal_zero, zero_smul]
    have hωv : ω.mulVec v = 0 := hsupp v hσv
    have hv_norm : vecNormSq v = 1 := by
      have h1 := congrFun (congrFun (eigenvectorUnitary_mul_left hσH) j) j
      have h2 : (∑ i : A × B, star (v i) * v i) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, v] using h1
      have h3 : (∑ i : A × B, star (v i) * v i) = ((vecNormSq v : ℝ) : ℂ) := by
        simp only [vecNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
        exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul']
      rw [h3] at h2; exact_mod_cast h2
    have hq : (star v ⬝ᵥ (ω - (lamMin : ℂ) • 1).mulVec v).re = -lamMin := by
      rw [Matrix.sub_mulVec, hωv, zero_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg,
        dotProduct_smul, Complex.neg_re, smul_eq_mul, Complex.re_ofReal_mul]
      have hvv : (star v ⬝ᵥ v).re = 1 := by
        have h1 : star v ⬝ᵥ v = ((vecNormSq v : ℝ) : ℂ) := by
          simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_sum, Complex.ofReal_pow]
        rw [h1, hv_norm, Complex.ofReal_one, Complex.one_re]
      rw [hvv, mul_one]
    have h0' : 0 ≤ (star v ⬝ᵥ (ω - (lamMin : ℂ) • 1).mulVec v).re := by
      simpa [RCLike.re_to_complex] using hω_ge.re_dotProduct_nonneg v
    linarith⟩
  have heig_ge : ∀ j, c₀ ≤ hσH.eigenvalues j := fun j => by
    have hμ_pos : 0 < hσH.eigenvalues j := hσ_pos.2 j
    have hμ_le1 : ∀ k, hσH.eigenvalues k ≤ 1 := fun k => by
      have hsum : ∑ i, hσH.eigenvalues i = 1 := by
        have hc : σ.trace = ∑ i, (hσH.eigenvalues i : ℂ) := by
          conv_lhs => rw [spectral_decomp_mat hσH]
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigenvectorUnitary_mul_left hσH, Matrix.one_mul]
          simp [Matrix.trace, Matrix.diag]
        have hr := congrArg Complex.re hc
        rw [hσ.2, Complex.one_re, Complex.re_sum] at hr
        simpa using hr.symm
      exact le_trans (Finset.single_le_sum (fun i _ => hσ_psd.eigenvalues_nonneg i) (Finset.mem_univ k)) hsum.le
    have htr_neg_log : - (ω * matLog σ).trace.re ≥ lamMin * (-log2 (hσH.eigenvalues j)) := by
      unfold matLog
      rw [trace_mul_matFunc_re _ ω hσH, ← Finset.sum_neg_distrib]
      have hterm_nn : ∀ k, 0 ≤ -(((hσH.eigenvectorUnitary.1ᴴ * ω *
          hσH.eigenvectorUnitary.1) k k).re *
          (if 0 < hσH.eigenvalues k then log2 (hσH.eigenvalues k) else 0)) := fun k => by
        have hk_pos : 0 < hσH.eigenvalues k := hσ_pos.2 k
        simp only [hk_pos, ↓reduceIte, ← mul_neg]
        have hlog_neg : 0 ≤ -log2 (hσH.eigenvalues k) := by
          unfold log2; rw [← neg_div]
          exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hk_pos.le (hμ_le1 k))) (Real.log_pos one_lt_two).le
        have hq_nn : 0 ≤ ((hσH.eigenvectorUnitary.1ᴴ * ω *
            hσH.eigenvectorUnitary.1) k k).re := by
          have h1 : ((hσH.eigenvectorUnitary.1ᴴ * ω *
              hσH.eigenvectorUnitary.1) k k).re =
              (star (fun i => hσH.eigenvectorUnitary.1 i k) ⬝ᵥ
                ω.mulVec (fun i => hσH.eigenvectorUnitary.1 i k)).re := by
            congr 1; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
              Pi.star_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
          rw [h1]; simpa [RCLike.re_to_complex] using hω.1.re_dotProduct_nonneg _
        exact mul_nonneg hq_nn hlog_neg
      refine le_trans ?_ (Finset.single_le_sum (fun k _ => hterm_nn k) (Finset.mem_univ j))
      simp only [hμ_pos, ↓reduceIte, ← mul_neg]
      have hlog_neg : 0 ≤ -log2 (hσH.eigenvalues j) := by
        unfold log2; rw [← neg_div]
        exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hμ_pos.le (hμ_le1 j))) (Real.log_pos one_lt_two).le
      have hq_ge : lamMin ≤ ((hσH.eigenvectorUnitary.1ᴴ * ω *
          hσH.eigenvectorUnitary.1) j j).re := by
        let v : A × B → ℂ := fun i => hσH.eigenvectorUnitary.1 i j
        have h1 : ((hσH.eigenvectorUnitary.1ᴴ * ω *
            hσH.eigenvectorUnitary.1) j j).re = (star v ⬝ᵥ ω.mulVec v).re := by
          congr 1; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
            Pi.star_apply, Finset.sum_mul, Finset.mul_sum, v]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
        have hv_norm : (star v ⬝ᵥ v).re = 1 := by
          have hc := congrFun (congrFun (eigenvectorUnitary_mul_left hσH) j) j
          have h2 : star v ⬝ᵥ v = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dotProduct, v] using hc
          rw [h2, Complex.one_re]
        have hge0 : 0 ≤ (star v ⬝ᵥ (ω - (lamMin : ℂ) • 1).mulVec v).re := by
          simpa [RCLike.re_to_complex] using hω_ge.re_dotProduct_nonneg v
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
          Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, hv_norm, mul_one] at hge0
        linarith
      exact mul_le_mul_of_nonneg_right hq_ge hlog_neg
    rw [qRelEnt_eq_trace_log hω.1 hσ_psd hsupp, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hleM
    have hlog_ge : -(M - (ω * matLog ω).trace.re) / lamMin ≤ log2 (hσH.eigenvalues j) := by
      rw [div_le_iff₀ hlamMin_pos]; linarith
    have hrpow_le : (2 : ℝ) ^ (-(M - (ω * matLog ω).trace.re) / lamMin) ≤ hσH.eigenvalues j := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_ge
      have h2 : (2 : ℝ) ^ log2 (hσH.eigenvalues j) = hσH.eigenvalues j := by
        unfold log2
        rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log hμ_pos]
      rwa [h2] at h1
    linarith [Real.rpow_pos_of_pos two_pos (-(M - (ω * matLog ω).trace.re) / lamMin)]
  intro v hv
  have hσ_ge : (σ - (c₀ : ℂ) • 1).PosSemidef := by
    have h1 : σ - (c₀ : ℂ) • 1 =
        (hσH.eigenvectorUnitary : Matrix _ _ ℂ) *
          Matrix.diagonal (fun j => ((hσH.eigenvalues j - c₀ : ℝ) : ℂ)) *
          (hσH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
      have hUU' := mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hσH)
      conv_lhs => rw [spectral_decomp_mat hσH]
      have h1_eq : (c₀ : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) =
          (hσH.eigenvectorUnitary : Matrix _ _ ℂ) *
            Matrix.diagonal (fun _ => (c₀ : ℂ)) *
            (hσH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
      rw [h1_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h1]
    exact (Matrix.PosSemidef.diagonal fun j => Complex.zero_le_real.mpr (by linarith [heig_ge j])).mul_mul_conjTranspose_same _
  have hge0 : 0 ≤ (star v ⬝ᵥ (σ - (c₀ : ℂ) • 1).mulVec v).re := by
    simpa [RCLike.re_to_complex] using hσ_ge.re_dotProduct_nonneg v
  have hvv : (star v ⬝ᵥ v).re = 1 := by
    have h1 : star v ⬝ᵥ v = ((vecNormSq v : ℝ) : ℂ) := by
      simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_sum, Complex.ofReal_pow]
    rw [h1, hv, Complex.ofReal_one, Complex.one_re]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, hvv, mul_one] at hge0
  linarith

/-- On the set of strictly positive matrices, `X ↦ qRelEnt ω X` is continuous
(proved directly via operator monotonicity `qRelEnt_mono_right` and scaling `qRelEnt_smul_right`). -/
private lemma continuousOn_qRelEnt_strictlyPos {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {ω : Matrix I I ℂ} (hω : ω.PosSemidef) :
    ContinuousOn (fun X : Matrix I I ℂ => qRelEnt ω X) { X : Matrix I I ℂ | IsStrictlyPos X } := by
  intro B hB
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hω_tr_nn : 0 ≤ ω.trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by
      have h0 : 0 ≤ (star (Pi.single i (1 : ℂ)) ⬝ᵥ ω.mulVec (Pi.single i (1 : ℂ))).re := by
        simpa [RCLike.re_to_complex] using hω.re_dotProduct_nonneg (Pi.single i 1)
      have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ ω.mulVec (Pi.single i (1 : ℂ)) = ω i i := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      simpa [Matrix.diag, heq] using h0
  have hden_pos : 0 < 2 * (ω.trace.re + 1) := by linarith
  have hc_pos : 0 < ε / (2 * (ω.trace.re + 1)) := div_pos hε hden_pos
  have hrpow_lt1 : (2 : ℝ) ^ (-(ε / (2 * (ω.trace.re + 1)))) < 1 := by
    rw [Real.rpow_def_of_pos two_pos]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos one_lt_two) (neg_neg_of_pos hc_pos))
  let η : ℝ := min (1 / 2) (1 - (2 : ℝ) ^ (-(ε / (2 * (ω.trace.re + 1)))))
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have h1mη_pos : 0 < 1 - η := by linarith
  have h1pη_pos : 0 < 1 + η := by linarith
  have h1mη_ge : (2 : ℝ) ^ (-(ε / (2 * (ω.trace.re + 1)))) ≤ 1 - η := by
    have : η ≤ 1 - (2 : ℝ) ^ (-(ε / (2 * (ω.trace.re + 1)))) := min_le_right _ _
    linarith
  have hneg_log_le : -log2 (1 - η) ≤ ε / (2 * (ω.trace.re + 1)) := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos two_pos _) h1mη_ge
    rw [Real.log_rpow two_pos] at hlog
    unfold log2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [← neg_div, div_le_iff₀ hlog2_pos]
    linarith
  have hlog_p_le : log2 (1 + η) ≤ -log2 (1 - η) := by
    have h2 : 1 + η ≤ (1 - η)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1mη_pos]; nlinarith
    unfold log2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [← neg_div, div_le_div_iff_of_pos_right hlog2_pos, ← Real.log_inv]
    exact Real.log_le_log h1pη_pos h2
  have hBH := hB.isHermitian
  have hne_idx : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty
  let bMin : ℝ := Finset.univ.inf' hne_idx hBH.eigenvalues
  have hbMin_pos : 0 < bMin := (Finset.lt_inf'_iff hne_idx).mpr fun j _ => hB.2 j
  have hB_ge : (B - (bMin : ℂ) • 1).PosSemidef := by
    have h1 : B - (bMin : ℂ) • 1 =
        hBH.eigenvectorUnitary.1 *
          Matrix.diagonal (fun j => ((hBH.eigenvalues j - bMin : ℝ) : ℂ)) *
          hBH.eigenvectorUnitary.1ᴴ := by
      have hUU' := mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hBH)
      conv_lhs => rw [spectral_decomp_mat hBH]
      have h1_eq : (bMin : ℂ) • (1 : Matrix I I ℂ) =
          hBH.eigenvectorUnitary.1 *
            Matrix.diagonal (fun _ => (bMin : ℂ)) *
            hBH.eigenvectorUnitary.1ᴴ := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
      rw [h1_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h1]
    exact (Matrix.PosSemidef.diagonal fun j => Complex.zero_le_real.mpr
      (by linarith [Finset.inf'_le hBH.eigenvalues (Finset.mem_univ j)])).mul_mul_conjTranspose_same _
  have hd_pos : (0 : ℝ) < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let δ : ℝ := η * bMin / (Fintype.card I : ℝ)
  have hδ_pos : 0 < δ := by positivity
  let U : Set (Matrix I I ℂ) := ⋂ i : I, ⋂ j : I, { X | ‖X i j - B i j‖ < δ }
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have hcont : Continuous (fun X : Matrix I I ℂ => ‖X i j - B i j‖) :=
      (((continuous_apply j).comp (continuous_apply i : Continuous (fun X : I → I → ℂ => X i))).sub continuous_const).norm
    exact isOpen_lt hcont continuous_const
  have hB_U : B ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_setOf_eq, sub_self, norm_zero]
    exact fun _ _ => hδ_pos
  rw [Filter.eventually_iff]
  refine mem_nhdsWithin.mpr ⟨U, hU_open, hB_U, fun X ⟨hXU, hX_pos⟩ => ?_⟩
  change dist (qRelEnt ω X) (qRelEnt ω B) < ε
  -- For any `v : I → ℂ`, `|(star v ⬝ᵥ (X - B).mulVec v).re| ≤ η * (star v ⬝ᵥ B.mulVec v).re`
  have hdiff_bound : ∀ v : I → ℂ, |(star v ⬝ᵥ (X - B).mulVec v).re| ≤ η * (star v ⬝ᵥ B.mulVec v).re := by
    intro v
    have hle_norm : |(star v ⬝ᵥ (X - B).mulVec v).re| ≤ ‖star v ⬝ᵥ (X - B).mulVec v‖ :=
      Complex.abs_re_le_norm _
    have h1 : ‖star v ⬝ᵥ (X - B).mulVec v‖ ≤ δ * (∑ i : I, ‖v i‖) ^ 2 := by
      calc ‖star v ⬝ᵥ (X - B).mulVec v‖
          = ‖∑ i : I, ∑ j : I, star (v i) * ((X i j - B i j) * v j)‖ := by
              congr 1; simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Pi.star_apply, Finset.mul_sum]
        _ ≤ ∑ i : I, ‖∑ j : I, star (v i) * ((X i j - B i j) * v j)‖ := norm_sum_le _ _
        _ ≤ ∑ i : I, ∑ j : I, ‖star (v i) * ((X i j - B i j) * v j)‖ :=
              Finset.sum_le_sum fun i _ => norm_sum_le _ _
        _ ≤ ∑ i : I, ∑ j : I, δ * (‖v i‖ * ‖v j‖) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have hij : ‖X i j - B i j‖ < δ := by
                simp only [U, Set.mem_iInter, Set.mem_setOf_eq] at hXU; exact hXU i j
              rw [norm_mul, norm_mul, norm_star]
              have hle : ‖X i j - B i j‖ * ‖v j‖ ≤ δ * ‖v j‖ :=
                mul_le_mul_of_nonneg_right hij.le (norm_nonneg _)
              have hle2 := mul_le_mul_of_nonneg_left hle (norm_nonneg (v i))
              linarith
        _ = δ * (∑ i : I, ‖v i‖) ^ 2 := by
              rw [sq, Finset.sum_mul]
              simp only [Finset.mul_sum]
    have hcs : (∑ i : I, ‖v i‖) ^ 2 ≤ (Fintype.card I : ℝ) * vecNormSq v := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (fun _ => (1 : ℝ)) (fun i => ‖v i‖)
      simpa [vecNormSq] using h
    have hBv : bMin * vecNormSq v ≤ (star v ⬝ᵥ B.mulVec v).re := by
      have h0 : 0 ≤ (star v ⬝ᵥ (B - (bMin : ℂ) • 1).mulVec v).re := by
        simpa [RCLike.re_to_complex] using hB_ge.re_dotProduct_nonneg v
      have hvv : (star v ⬝ᵥ v).re = vecNormSq v := by
        have h1' : star v ⬝ᵥ v = ((vecNormSq v : ℝ) : ℂ) := by
          simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_sum, Complex.ofReal_pow]
        rw [h1', Complex.ofReal_re]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, hvv] at h0
      linarith
    have h2 : δ * (∑ i : I, ‖v i‖) ^ 2 ≤ η * bMin * vecNormSq v := by
      calc δ * (∑ i : I, ‖v i‖) ^ 2
          ≤ δ * ((Fintype.card I : ℝ) * vecNormSq v) := mul_le_mul_of_nonneg_left hcs hδ_pos.le
        _ = η * bMin * vecNormSq v := by dsimp [δ]; field_simp [hd_pos.ne']
    calc |(star v ⬝ᵥ (X - B).mulVec v).re|
        ≤ δ * (∑ i : I, ‖v i‖) ^ 2 := le_trans hle_norm h1
      _ ≤ η * bMin * vecNormSq v := h2
      _ = η * (bMin * vecNormSq v) := by ring
      _ ≤ η * (star v ⬝ᵥ B.mulVec v).re := mul_le_mul_of_nonneg_left hBv hη_pos.le
  have herm_quad_im_zero : ∀ (H : Matrix I I ℂ), H.IsHermitian → ∀ v : I → ℂ,
      (star v ⬝ᵥ H.mulVec v).im = 0 := fun H hH v => by
    have hconj : star (star v ⬝ᵥ H.mulVec v) = star v ⬝ᵥ H.mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : star (H j i) = H i j := by
        have := congrFun (congrFun hH.eq i) j
        simpa [Matrix.conjTranspose_apply] using this
      rw [hij]; ring
    have h2 := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h2
    linarith
  have hX_ge : (X - ((1 - η : ℝ) : ℂ) • B).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH : (X - ((1 - η : ℝ) : ℂ) • B).IsHermitian :=
      hX_pos.isHermitian.sub (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hBH.eq, Complex.star_def, Complex.conj_ofReal])
    refine ⟨hH, fun v => ?_⟩
    rw [Complex.le_def]
    refine ⟨?_, (herm_quad_im_zero _ hH v).symm⟩
    have hb := (abs_le.mp (hdiff_bound v)).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hb
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, sub_mul, one_mul, Complex.zero_re]
    linarith
  have hX_le : (((1 + η : ℝ) : ℂ) • B - X).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH : (((1 + η : ℝ) : ℂ) • B - X).IsHermitian :=
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hBH.eq, Complex.star_def, Complex.conj_ofReal] :
        (((1 + η : ℝ) : ℂ) • B).IsHermitian).sub hX_pos.isHermitian
    refine ⟨hH, fun v => ?_⟩
    rw [Complex.le_def]
    refine ⟨?_, (herm_quad_im_zero _ hH v).symm⟩
    have hb := (abs_le.mp (hdiff_bound v)).2
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hb
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, add_mul, one_mul, Complex.zero_re]
    linarith
  have hBm_psd : (((1 - η : ℝ) : ℂ) • B).PosSemidef := hB.1.smul (Complex.zero_le_real.mpr h1mη_pos.le)
  have hBp_psd : (((1 + η : ℝ) : ℂ) • B).PosSemidef := hB.1.smul (Complex.zero_le_real.mpr h1pη_pos.le)
  have hsupp_m : suppIncluded ω (((1 - η : ℝ) : ℂ) • B) := fun v hv => by
    rw [Matrix.smul_mulVec] at hv
    exact suppIncluded_of_isStrictlyPos ω hB v ((smul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr h1mη_pos.ne'))
  have hupper : qRelEnt ω X ≤ qRelEnt ω B - ω.trace.re * log2 (1 - η) := by
    have h1 := qRelEnt_mono_right hω hBm_psd hX_pos.1 hsupp_m hX_ge
    rw [qRelEnt_smul_right hω hB.1 (suppIncluded_of_isStrictlyPos ω hB) h1mη_pos] at h1
    exact h1
  have hlower : qRelEnt ω B - ω.trace.re * log2 (1 + η) ≤ qRelEnt ω X := by
    have h1 := qRelEnt_mono_right hω hX_pos.1 hBp_psd (suppIncluded_of_isStrictlyPos ω hX_pos) hX_le
    rw [qRelEnt_smul_right hω hB.1 (suppIncluded_of_isStrictlyPos ω hB) h1pη_pos] at h1
    exact h1
  rw [Real.dist_eq, abs_lt]
  have hbound_ε : ω.trace.re * (-log2 (1 - η)) < ε := by
    calc ω.trace.re * (-log2 (1 - η))
        ≤ ω.trace.re * (ε / (2 * (ω.trace.re + 1))) := mul_le_mul_of_nonneg_left hneg_log_le hω_tr_nn
      _ < (2 * (ω.trace.re + 1)) * (ε / (2 * (ω.trace.re + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) hc_pos
      _ = ε := mul_div_cancel₀ ε hden_pos.ne'
  have hbound_p : ω.trace.re * log2 (1 + η) < ε :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog_p_le hω_tr_nn) hbound_ε
  constructor <;> linarith

/-- For any strictly positive density matrix `ω`, there exists a strictly positive separable state
`σ₂ ∈ SEP A B` attaining `qRelEnt ω σ₂ = relEntEntang ω`. -/
lemma exists_sep_minimizer_of_strictlyPos {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty A] [Nonempty B]
    {ω : Matrix (A × B) (A × B) ℂ} (hω : IsDensityMatrix ω) (hω_pos : IsStrictlyPos ω) :
    ∃ σ₂ ∈ SEP A B, IsStrictlyPos σ₂ ∧ qRelEnt ω σ₂ = relEntEntang ω := by
  let D : ℕ := Fintype.card A * Fintype.card B
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  let σ₀ : Matrix (A × B) (A × B) ℂ := ((1 / (D : ℝ) : ℝ) : ℂ) • 1
  have hσ₀_SEP : σ₀ ∈ SEP A B := maxMixed_mem_SEP
  have hσ₀_pos : IsStrictlyPos σ₀ := by
    have h := posSemidef_add_smul_one_strictlyPos (Matrix.PosSemidef.zero (n := A × B) (R := ℂ)) (div_pos one_pos hD_pos)
    have heq : σ₀ = 0 + (((1 / (D : ℝ) : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)) := (zero_add _).symm
    rw [heq]; exact h
  have hωH := hω.1.isHermitian
  have hne_idx : (Finset.univ : Finset (A × B)).Nonempty := Finset.univ_nonempty
  let lamMin : ℝ := Finset.univ.inf' hne_idx hωH.eigenvalues
  have hlamMin_pos : 0 < lamMin := (Finset.lt_inf'_iff hne_idx).mpr fun j _ => hω_pos.2 j
  have hlamMin_le : ∀ j, lamMin ≤ hωH.eigenvalues j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
  have hω_ge : (ω - (lamMin : ℂ) • 1).PosSemidef := by
    have h1 : ω - (lamMin : ℂ) • 1 =
        (hωH.eigenvectorUnitary : Matrix _ _ ℂ) *
          Matrix.diagonal (fun j => ((hωH.eigenvalues j - lamMin : ℝ) : ℂ)) *
          (hωH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
      have hUU' := mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hωH)
      conv_lhs => rw [spectral_decomp_mat hωH]
      have h1_eq : (lamMin : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) =
          (hωH.eigenvectorUnitary : Matrix _ _ ℂ) *
            Matrix.diagonal (fun _ => (lamMin : ℂ)) *
            (hωH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
      rw [h1_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h1]
    exact (Matrix.PosSemidef.diagonal fun j => Complex.zero_le_real.mpr (by linarith [hlamMin_le j])).mul_mul_conjTranspose_same _
  let M : ℝ := qRelEnt ω σ₀ + 1
  let Hω : ℝ := (ω * matLog ω).trace.re
  let c₀ : ℝ := min (1 / (D : ℝ)) (2 ^ (-(M - Hω) / lamMin)) / 2
  have hc₀_pos : 0 < c₀ := by
    have h1 : (0 : ℝ) < 1 / (D : ℝ) := div_pos one_pos hD_pos
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(M - Hω) / lamMin) := Real.rpow_pos_of_pos two_pos _
    dsimp [c₀]; positivity
  let K : Set (Matrix (A × B) (A × B) ℂ) :=
    SEP A B ∩ ⋂ (v : A × B → ℂ) (_ : vecNormSq v = 1), { σ | c₀ ≤ (star v ⬝ᵥ σ.mulVec v).re }
  have hK_closed_in : IsClosed (⋂ (v : A × B → ℂ) (_ : vecNormSq v = 1), { σ : Matrix (A × B) (A × B) ℂ | c₀ ≤ (star v ⬝ᵥ σ.mulVec v).re }) := by
    refine isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le continuous_const ?_
    refine Complex.continuous_re.comp ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    refine continuous_finset_sum' Finset.univ fun i _ => continuous_const.mul
      (continuous_finset_sum' Finset.univ fun j _ => ?_)
    exact ((continuous_apply j).comp (continuous_apply i : Continuous (fun σ : A × B → A × B → ℂ => σ i))).mul continuous_const
  have hK_compact : IsCompact K := isCompact_SEP.inter_right hK_closed_in
  have hσ₀_K : σ₀ ∈ K := by
    refine ⟨hσ₀_SEP, ?_⟩
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro v hv
    have hquad : (star v ⬝ᵥ σ₀.mulVec v).re = 1 / (D : ℝ) := by
      simp only [σ₀, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have hvv : (star v ⬝ᵥ v).re = 1 := by
        have h1 : star v ⬝ᵥ v = ((vecNormSq v : ℝ) : ℂ) := by
          simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_sum, Complex.ofReal_pow]
        rw [h1, hv, Complex.ofReal_one, Complex.one_re]
      rw [hvv, mul_one]
    rw [hquad]
    have hle : c₀ ≤ (1 / (D : ℝ)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith [div_pos one_pos hD_pos]
  have hK_pos : ∀ σ ∈ K, IsStrictlyPos σ := fun σ hσ => by
    have hσ_psd := posSemidef_of_mem_coneSEP hσ.1.1
    refine ⟨hσ_psd, fun j => ?_⟩
    have hσH := hσ_psd.isHermitian
    let v : A × B → ℂ := fun i => (hσH.eigenvectorUnitary : Matrix _ _ ℂ) i j
    have hv_norm : vecNormSq v = 1 := by
      have h1 := congrFun (congrFun (eigenvectorUnitary_mul_left hσH) j) j
      have h2 : (∑ i : A × B, star (v i) * v i) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, v] using h1
      have h3 : (∑ i : A × B, star (v i) * v i) = ((vecNormSq v : ℝ) : ℂ) := by
        simp only [vecNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
        exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul']
      rw [h3] at h2; exact_mod_cast h2
    have hquad : (star v ⬝ᵥ σ.mulVec v).re = hσH.eigenvalues j := by
      rw [eigenvec_mulVec hσH j, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have hvv : (star v ⬝ᵥ v).re = 1 := by
        have h1 : star v ⬝ᵥ v = ((vecNormSq v : ℝ) : ℂ) := by
          simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_sum, Complex.ofReal_pow]
        rw [h1, hv_norm, Complex.ofReal_one, Complex.one_re]
      rw [hvv, mul_one]
    have hge : c₀ ≤ (star v ⬝ᵥ σ.mulVec v).re := by
      have hmem := hσ.2
      simp only [Set.mem_iInter, Set.mem_setOf_eq] at hmem
      exact hmem v hv_norm
    linarith
  have hsublevel : ∀ σ ∈ SEP A B, suppIncluded ω σ → qRelEnt ω σ ≤ M → σ ∈ K := fun σ hσ hsupp hleM => by
    refine ⟨hσ, ?_⟩
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact sep_sublevel_lower_bound hω hlamMin_pos hω_ge
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) hσ hsupp hleM
  have hcont_K : ContinuousOn (fun X : Matrix (A × B) (A × B) ℂ => qRelEnt ω X) K :=
    (continuousOn_qRelEnt_strictlyPos hω.1).mono hK_pos
  obtain ⟨σ₂, hσ₂_K, hσ₂_min⟩ := hK_compact.exists_isMinOn ⟨σ₀, hσ₀_K⟩ hcont_K
  refine ⟨σ₂, hσ₂_K.1, hK_pos σ₂ hσ₂_K, ?_⟩
  apply le_antisymm _ (relEntEntang_le_qRelEnt hω hσ₂_K.1 (suppIncluded_of_isStrictlyPos ω (hK_pos σ₂ hσ₂_K)))
  refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
  by_cases hleM : qRelEnt ω σ ≤ M
  · exact hσ₂_min (hsublevel σ hσ hsupp hleM)
  · have hσ₂_le_σ₀ : qRelEnt ω σ₂ ≤ qRelEnt ω σ₀ := hσ₂_min hσ₀_K
    have hM_def : M = qRelEnt ω σ₀ + 1 := rfl
    calc qRelEnt ω σ₂ ≤ qRelEnt ω σ₀ := hσ₂_le_σ₀
      _ ≤ M := by linarith [hM_def]
      _ ≤ qRelEnt ω σ := le_of_not_ge hleM

/-! ### Part 4: Inverse logarithmic mean, `logDerivOp`, and first-order derivative of `D(A ‖ ·)` -/

/-- Inverse logarithmic mean `L(a, b)⁻¹ = ∫_0^∞ ((a + u)(b + u))⁻¹ du` for `a, b > 0`. -/
noncomputable def invLogMean (a b : ℝ) : ℝ :=
  if a = b then a⁻¹ else (Real.log a - Real.log b) / (a - b)

lemma invLogMean_symm (a b : ℝ) : invLogMean a b = invLogMean b a := by
  unfold invLogMean
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp only [h, h', ↓reduceIte]
    have hne : a - b ≠ 0 := sub_ne_zero.mpr h
    have hne' : b - a ≠ 0 := sub_ne_zero.mpr h'
    field_simp [hne, hne']; ring

lemma invLogMean_pos_scale {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    invLogMean (c * a) (c * b) = c⁻¹ * invLogMean a b := by
  unfold invLogMean
  by_cases h : a = b
  · subst h; rw [if_pos rfl, if_pos rfl, mul_inv]
  · have h' : c * a ≠ c * b := fun heq => h (mul_left_cancel₀ hc.ne' heq)
    simp only [h, h', ↓reduceIte, Real.log_mul hc.ne' ha.ne', Real.log_mul hc.ne' hb.ne']
    have hne : a - b ≠ 0 := sub_ne_zero.mpr h
    have hne' : c * a - c * b ≠ 0 := sub_ne_zero.mpr h'
    field_simp [hc.ne', hne, hne']; ring

lemma invLogMean_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..R, ((a + u) * (b + u))⁻¹) atTop (𝓝 (invLogMean a b)) := by
  unfold invLogMean
  by_cases h : a = b
  · subst h; simp only [↓reduceIte]
    have hftc : ∀ R : ℝ, 0 ≤ R →
        (∫ u in (0 : ℝ)..R, ((a + u) * (a + u))⁻¹) = a⁻¹ - (a + R)⁻¹ := fun R hR => by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun x => -(a + x)⁻¹) (((a + u) * (a + u))⁻¹) u := fun u hu => by
        rw [Set.uIcc_of_le hR] at hu
        have hpos : 0 < a + u := by linarith [hu.1]
        have h1 : HasDerivAt (fun x => a + x) 1 u := (hasDerivAt_id u).const_add a
        have h2 := (h1.inv hpos.ne').neg
        convert h2 using 1
        ring
      have hcont : ContinuousOn (fun u : ℝ => ((a + u) * (a + u))⁻¹) (Set.uIcc (0 : ℝ) R) := by
        rw [Set.uIcc_of_le hR]
        refine ContinuousOn.inv₀ (f := fun u : ℝ => (a + u) * (a + u))
          ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id)) fun u hu => ?_
        have h0 : 0 ≤ u := hu.1
        show (a + u) * (a + u) ≠ 0
        exact mul_ne_zero (by linarith) (by linarith)
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
      rw [hint]; ring
    have htend : Tendsto (fun R : ℝ => a⁻¹ - (a + R)⁻¹) atTop (𝓝 a⁻¹) := by
      have h0 : Tendsto (fun R : ℝ => (a + R)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop a tendsto_id)
      simpa using tendsto_const_nhds.sub h0
    exact htend.congr' (eventually_atTop.mpr ⟨0, fun R hR => (hftc R hR).symm⟩)
  · simp only [h, ↓reduceIte]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hftc : ∀ R : ℝ, 0 ≤ R →
        (∫ u in (0 : ℝ)..R, ((a + u) * (b + u))⁻¹) =
        (Real.log (a + R) - Real.log (b + R)) / (b - a) + (Real.log a - Real.log b) / (a - b) := fun R hR => by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun x => (Real.log (a + x) - Real.log (b + x)) / (b - a))
            (((a + u) * (b + u))⁻¹) u := fun u hu => by
        rw [Set.uIcc_of_le hR] at hu
        have ha' : a + u ≠ 0 := by linarith [hu.1]
        have hb' : b + u ≠ 0 := by linarith [hu.1]
        have h1 : HasDerivAt (fun x => Real.log (a + x)) ((a + u)⁻¹) u := by
          simpa using ((hasDerivAt_id u).const_add a).log ha'
        have h2 : HasDerivAt (fun x => Real.log (b + x)) ((b + u)⁻¹) u := by
          simpa using ((hasDerivAt_id u).const_add b).log hb'
        have h3 := (h1.sub h2).div_const (b - a)
        have heq : ((a + u)⁻¹ - (b + u)⁻¹) / (b - a) = ((a + u) * (b + u))⁻¹ := by
          field_simp [ha', hb', hba]; ring
        rwa [heq] at h3
      have hcont : ContinuousOn (fun u : ℝ => ((a + u) * (b + u))⁻¹) (Set.uIcc (0 : ℝ) R) := by
        rw [Set.uIcc_of_le hR]
        refine ContinuousOn.inv₀ (f := fun u : ℝ => (a + u) * (b + u))
          ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id)) fun u hu => ?_
        have h0 : 0 ≤ u := hu.1
        show (a + u) * (b + u) ≠ 0
        exact mul_ne_zero (by linarith) (by linarith)
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
      rw [hint, add_zero, add_zero]
      have hab : a - b ≠ 0 := sub_ne_zero.mpr h
      field_simp [hba, hab]; ring
    have hlog_zero : Tendsto (fun R : ℝ => (Real.log (a + R) - Real.log (b + R)) / (b - a)) atTop (𝓝 0) := by
      have hratio : Tendsto (fun R : ℝ => (a + R) / (b + R)) atTop (𝓝 1) := by
        have h1 : ∀ᶠ R : ℝ in atTop, (a + R) / (b + R) = (a / R + 1) / (b / R + 1) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          have hne : R ≠ 0 := hR.ne'
          field_simp [hne]
        have h2 : Tendsto (fun R : ℝ => (a / R + 1) / (b / R + 1)) atTop (𝓝 1) := by
          have ha0 : Tendsto (fun R : ℝ => a / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
          have hb0 : Tendsto (fun R : ℝ => b / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
          have h2' := (ha0.add (tendsto_const_nhds (x := (1 : ℝ)))).div (hb0.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
          exact (h2'.congr (fun _ => rfl)).trans (by norm_num)
        exact h2.congr' (h1.mono fun R hR => hR.symm)
      have hlog1 : Tendsto (fun R : ℝ => Real.log ((a + R) / (b + R))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
      have hlog_eq : ∀ᶠ R : ℝ in atTop, Real.log (a + R) - Real.log (b + R) = Real.log ((a + R) / (b + R)) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        rw [Real.log_div (by linarith) (by linarith)]
      have hsub := hlog1.congr' (hlog_eq.mono fun R hR => hR.symm)
      simpa using hsub.div_const (b - a)
    have htend : Tendsto (fun R : ℝ => (Real.log (a + R) - Real.log (b + R)) / (b - a) +
        (Real.log a - Real.log b) / (a - b)) atTop (𝓝 ((Real.log a - Real.log b) / (a - b))) := by
      simpa using hlog_zero.add tendsto_const_nhds
    exact htend.congr' (eventually_atTop.mpr ⟨0, fun R hR => (hftc R hR).symm⟩)

/-- The Frechet-derivative operator `G(A, B) = ∫_0^∞ (B + u I)⁻¹ A (B + u I)⁻¹ du`,
defined in closed form via the spectral decomposition of `B` and `invLogMean`. -/
noncomputable def logDerivOp {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) : Matrix I I ℂ :=
  if hB : B.IsHermitian then
    let U : Matrix I I ℂ := hB.eigenvectorUnitary
    let μ := hB.eigenvalues
    U * (Matrix.of fun j k => (invLogMean (μ j) (μ k) : ℂ) * (Uᴴ * A * U) j k) * Uᴴ
  else 0

/-- `logDerivOp A B` is positive semidefinite whenever `A ≥ 0` and `B > 0`. -/
lemma logDerivOp_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : IsStrictlyPos B) :
    (logDerivOp A B).PosSemidef := by
  have hBH := hB.isHermitian
  let U : Matrix I I ℂ := hBH.eigenvectorUnitary
  let μ := hBH.eigenvalues
  let M : Matrix I I ℂ := Matrix.of fun j k => (invLogMean (μ j) (μ k) : ℂ) * (Uᴴ * A * U) j k
  have heq : logDerivOp A B = U * M * Uᴴ := by
    unfold logDerivOp; rw [dif_pos hBH]
  rw [heq]
  -- Show `M.PosSemidef` by `M = lim_{R → ∞} ∫_0^R D_u (Uᴴ A U) D_u du`
  have hM_psd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hUAU : (Uᴴ * A * U).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using hA.mul_mul_conjTranspose_same Uᴴ
    have hMH : M.IsHermitian := by
      ext j k
      simp only [Matrix.conjTranspose_apply, M, Matrix.of_apply, star_mul',
        Complex.star_def, Complex.conj_ofReal, invLogMean_symm]
      have h := congrFun (congrFun hUAU.isHermitian.eq j) k
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      rw [h]
    refine ⟨hMH, fun v => ?_⟩
    have him : (star v ⬝ᵥ M.mulVec v).im = 0 := by
      have hconj : star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have h := congrFun (congrFun hMH.eq i) j
        simp only [Matrix.conjTranspose_apply] at h
        rw [h]; ring
      have h2 := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h2
      linarith
    rw [Complex.le_def]; refine ⟨?_, him.symm⟩
    -- Express `(star v ⬝ᵥ M.mulVec v).re` as the limit as `R → ∞` of `∫_0^R ⟨w(u) | Uᴴ A U | w(u)⟩.re du ≥ 0`
    let f : ℝ → ℝ := fun u =>
      (star (fun j => (((μ j + u)⁻¹ : ℝ) : ℂ) * v j) ⬝ᵥ
        (Uᴴ * A * U).mulVec (fun k => (((μ k + u)⁻¹ : ℝ) : ℂ) * v k)).re
    have hf_nn : ∀ u : ℝ, 0 ≤ f u := fun u => hUAU.re_dotProduct_nonneg _
    have hf_expand : ∀ u : ℝ, f u = ∑ j : I, ∑ k : I,
        ((μ j + u) * (μ k + u))⁻¹ * (star (v j) * (Uᴴ * A * U) j k * v k).re := fun u => by
      dsimp [f]; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hrew : star ((((μ j + u)⁻¹ : ℝ) : ℂ) * v j) * ((Uᴴ * A * U) j k * ((((μ k + u)⁻¹ : ℝ) : ℂ) * v k)) =
          ((((μ j + u) * (μ k + u))⁻¹ : ℝ) : ℂ) * (star (v j) * (Uᴴ * A * U) j k * v k) := by
        have hs : star ((((μ j + u)⁻¹ : ℝ) : ℂ) * v j) = (((μ j + u)⁻¹ : ℝ) : ℂ) * star (v j) := by
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
        rw [hs, mul_inv]; push_cast; ring
      rw [hrew, Complex.re_ofReal_mul]; simp only [Complex.star_def]
    have hM_re : (star v ⬝ᵥ M.mulVec v).re = ∑ j : I, ∑ k : I,
        invLogMean (μ j) (μ k) * (star (v j) * (Uᴴ * A * U) j k * v k).re := by
      simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hrew : star (v j) * ((invLogMean (μ j) (μ k) : ℂ) * (Uᴴ * A * U) j k * v k) =
          (invLogMean (μ j) (μ k) : ℂ) * (star (v j) * (Uᴴ * A * U) j k * v k) := by ring
      rw [hrew, Complex.re_ofReal_mul]
    have htend_int : Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..R, f u) atTop (𝓝 (star v ⬝ᵥ M.mulVec v).re) := by
      rw [hM_re]
      have hsum_tend : Tendsto (fun R : ℝ => ∑ j : I, ∑ k : I,
          (∫ u in (0 : ℝ)..R, ((μ j + u) * (μ k + u))⁻¹) * (star (v j) * (Uᴴ * A * U) j k * v k).re)
          atTop (𝓝 (∑ j : I, ∑ k : I, invLogMean (μ j) (μ k) * (star (v j) * (Uᴴ * A * U) j k * v k).re)) :=
        tendsto_finset_sum' _ fun j _ => tendsto_finset_sum' _ fun k _ =>
          (invLogMean_integral (hB.2 j) (hB.2 k)).mul_const _
      refine hsum_tend.congr' (eventually_atTop.mpr ⟨0, fun R hR => ?_⟩)
      have hint_term : ∀ j k : I, IntervalIntegrable
          (fun u : ℝ => ((μ j + u) * (μ k + u))⁻¹ * (star (v j) * (Uᴴ * A * U) j k * v k).re) volume 0 R := fun j k => by
        refine (ContinuousOn.mul (ContinuousOn.inv₀ (f := fun u : ℝ => (μ j + u) * (μ k + u))
          ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id)) fun u hu => ?_) continuousOn_const).intervalIntegrable
        rw [Set.uIcc_of_le hR] at hu
        have h0 : 0 ≤ u := hu.1
        show (μ j + u) * (μ k + u) ≠ 0
        exact mul_ne_zero (by linarith [hB.2 j]) (by linarith [hB.2 k])
      have hinner_int : ∀ j : I, IntervalIntegrable
          (fun u : ℝ => ∑ k : I, ((μ j + u) * (μ k + u))⁻¹ * (star (v j) * (Uᴴ * A * U) j k * v k).re) volume 0 R := fun j => by
        have h1 := IntervalIntegrable.sum Finset.univ fun k _ => hint_term j k
        have h2 : (∑ k : I, fun u : ℝ => ((μ j + u) * (μ k + u))⁻¹ * (star (v j) * (Uᴴ * A * U) j k * v k).re) =
            fun u : ℝ => ∑ k : I, ((μ j + u) * (μ k + u))⁻¹ * (star (v j) * (Uᴴ * A * U) j k * v k).re := by
          ext u; simp
        rwa [h2] at h1
      simp_rw [hf_expand]
      rw [integral_finset_sum' Finset.univ fun j _ => hinner_int j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finset_sum' Finset.univ fun k _ => hint_term j k]
      exact Finset.sum_congr rfl fun k _ => (intervalIntegral.integral_mul_const _ _).symm
    exact ge_of_tendsto htend_int (eventually_atTop.mpr ⟨0, fun R hR =>
      intervalIntegral.integral_nonneg hR fun u _ => hf_nn u⟩)
  exact hM_psd.mul_mul_conjTranspose_same U

/-- Trace of `logDerivOp A B * B` equals `A.trace.re` whenever `B > 0` and `A` is Hermitian. -/
lemma trace_logDerivOp_mul_self {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.IsHermitian) (hB : IsStrictlyPos B) :
    (logDerivOp A B * B).trace.re = A.trace.re := by
  have hBH := hB.isHermitian
  let U : Matrix I I ℂ := hBH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hBH
  let μ := hBH.eigenvalues
  have heq : logDerivOp A B = U * (Matrix.of fun j k => (invLogMean (μ j) (μ k) : ℂ) * (Uᴴ * A * U) j k) * Uᴴ := by
    unfold logDerivOp; rw [dif_pos hBH]
  rw [heq]
  have hcyc : (U * (Matrix.of fun j k => (invLogMean (μ j) (μ k) : ℂ) * (Uᴴ * A * U) j k) * Uᴴ * B).trace =
      ((Matrix.of fun j k => (invLogMean (μ j) (μ k) : ℂ) * (Uᴴ * A * U) j k) *
        Matrix.diagonal (fun j => (μ j : ℂ))).trace := by
    conv_lhs => rw [spectral_decomp_mat hBH]
    calc (U * (Matrix.of fun j k => (invLogMean (μ j) (μ k) : ℂ) * (Uᴴ * A * U) j k) * Uᴴ *
            (U * Matrix.diagonal (fun j => (μ j : ℂ)) * Uᴴ)).trace
        = (Uᴴ * (U * (Matrix.of fun j k => (invLogMean (μ j) (μ k) : ℂ) * (Uᴴ * A * U) j k) *
            (Uᴴ * U) * Matrix.diagonal (fun j => (μ j : ℂ)))).trace := by
          rw [← Matrix.mul_assoc ((U * _) * Uᴴ), Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ((Uᴴ * U) * (Matrix.of fun j k => (invLogMean (μ j) (μ k) : ℂ) * (Uᴴ * A * U) j k) *
            (Uᴴ * U) * Matrix.diagonal (fun j => (μ j : ℂ))).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
  have htr : (logDerivOp A B * B).trace = A.trace := by
    rw [heq, hcyc]
    have h1 : ((Matrix.of fun j k => (invLogMean (μ j) (μ k) : ℂ) * (Uᴴ * A * U) j k) *
        Matrix.diagonal (fun j => (μ j : ℂ))).trace = (Uᴴ * A * U).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [invLogMean, ↓reduceIte]
      have hne : (μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hB.2 j).ne'
      rw [Complex.ofReal_inv]; field_simp [hne]
    rw [h1, Matrix.trace_mul_comm (Uᴴ * A) U, ← Matrix.mul_assoc, mul_eq_one_comm.mp hU'U, Matrix.one_mul]
  rw [← heq, htr]

private lemma trace_resolvent_second_order {I : Type*} [Fintype I] [DecidableEq I]
    {A Δ P Q X Y : Matrix I I ℂ} {t : ℝ} (ht0 : t ≠ 0)
    (hXP : X * P = 1) (hQY : Q * Y = 1) (hPQ : P - Q = (t : ℂ) • Δ) :
    (A * (Y - X)).trace.re =
      t * (A * X * Δ * X).trace.re + t ^ 2 * (Y * (Δ * X * A * X * Δ)).trace.re := by
  have hPX : P * X = 1 := mul_eq_one_comm.mp hXP
  have hYQ : Y * Q = 1 := mul_eq_one_comm.mp hQY
  have hres1 : Y - X = X * ((t : ℂ) • Δ) * Y := by
    calc Y - X = X * P * Y - X * Q * Y := by rw [hXP, Matrix.one_mul, Matrix.mul_assoc, hQY, Matrix.mul_one]
      _ = X * (P - Q) * Y := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = X * ((t : ℂ) • Δ) * Y := by rw [hPQ]
  have hcomm : X * Δ * Y = Y * Δ * X := by
    have h1' : Y - X = Y * ((t : ℂ) • Δ) * X := by
      calc Y - X = Y * P * X - Y * Q * X := by rw [Matrix.mul_assoc, hPX, Matrix.mul_one, hYQ, Matrix.one_mul]
        _ = Y * (P - Q) * X := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = Y * ((t : ℂ) • Δ) * X := by rw [hPQ]
    have h2' := hres1.symm.trans h1'
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul] at h2'
    exact smul_right_injective (Matrix I I ℂ) (Complex.ofReal_ne_zero.mpr ht0) h2'
  have hres2 : Y - X = (t : ℂ) • (X * Δ * X) + ((t ^ 2 : ℝ) : ℂ) • (X * Δ * Y * Δ * X) := by
    have hstep : Y = X + (t : ℂ) • (X * Δ * Y) := by
      rw [Matrix.mul_smul, Matrix.smul_mul] at hres1
      exact eq_add_of_sub_eq' hres1
    calc Y - X = (t : ℂ) • (X * Δ * Y) := by rw [hres1, Matrix.mul_smul, Matrix.smul_mul]
      _ = (t : ℂ) • (X * Δ * (X + (t : ℂ) • (X * Δ * Y))) := by conv_lhs => rw [hstep]
      _ = (t : ℂ) • (X * Δ * X) + ((t ^ 2 : ℝ) : ℂ) • (X * Δ * X * Δ * Y) := by
          rw [Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul]
          simp only [Matrix.mul_assoc, sq]; push_cast; rfl
      _ = (t : ℂ) • (X * Δ * X) + ((t ^ 2 : ℝ) : ℂ) • (X * Δ * Y * Δ * X) := by
          congr 2
          calc X * Δ * X * Δ * Y = X * Δ * (X * Δ * Y) := by simp only [Matrix.mul_assoc]
            _ = X * Δ * (Y * Δ * X) := by rw [hcomm]
            _ = X * Δ * Y * Δ * X := by simp only [Matrix.mul_assoc]
  have htr2 : (A * (X * Δ * Y * Δ * X)).trace = (Y * (Δ * X * A * X * Δ)).trace := by
    calc (A * (X * Δ * Y * Δ * X)).trace = ((A * X * Δ) * (Y * Δ * X)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Y * Δ * X) * (A * X * Δ)).trace := Matrix.trace_mul_comm _ _
      _ = (Y * (Δ * X * A * X * Δ)).trace := by simp only [Matrix.mul_assoc]
  have htr_eq : (A * (Y - X)).trace =
      (t : ℂ) * (A * X * Δ * X).trace + ((t ^ 2 : ℝ) : ℂ) * (Y * (Δ * X * A * X * Δ)).trace := by
    rw [hres2, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, htr2]
    simp only [Matrix.mul_assoc]
  have hre := congrArg Complex.re htr_eq
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hre
  exact hre

private lemma intervalIntegrable_finset_sum' {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b := by
  induction s using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const
  | insert i s hi ih =>
    have h1 : (fun u => ∑ j ∈ insert i s, f j u) = fun u => f i u + ∑ j ∈ s, f j u :=
      funext fun u => Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma trace_mul_diag_mul_diag_re {I : Type*} [Fintype I] [DecidableEq I]
    (M₁ M₂ : Matrix I I ℂ) (μ : I → ℝ) (u : ℝ) :
    (M₁ * Matrix.diagonal (fun j => (((μ j + u)⁻¹ : ℝ) : ℂ)) * M₂ *
        Matrix.diagonal (fun j => (((μ j + u)⁻¹ : ℝ) : ℂ))).trace.re =
      ∑ j : I, ∑ k : I, ((μ j + u) * (μ k + u))⁻¹ * (M₁ j k * M₂ k j).re := by
  rw [Matrix.mul_assoc (M₁ * Matrix.diagonal _)]
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (M₁ * Matrix.diagonal (fun j => (((μ j + u)⁻¹ : ℝ) : ℂ))) j k =
      M₁ j k * (((μ k + u)⁻¹ : ℝ) : ℂ) := Matrix.mul_diagonal (fun j => (((μ j + u)⁻¹ : ℝ) : ℂ)) M₁ j k
  have h2 : (M₂ * Matrix.diagonal (fun j => (((μ j + u)⁻¹ : ℝ) : ℂ))) k j =
      M₂ k j * (((μ j + u)⁻¹ : ℝ) : ℂ) := Matrix.mul_diagonal (fun j => (((μ j + u)⁻¹ : ℝ) : ℂ)) M₂ k j
  rw [h1, h2]
  have hrew : M₁ j k * (((μ k + u)⁻¹ : ℝ) : ℂ) * (M₂ k j * (((μ j + u)⁻¹ : ℝ) : ℂ)) =
      ((((μ j + u) * (μ k + u))⁻¹ : ℝ) : ℂ) * (M₁ j k * M₂ k j) := by
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, mul_inv]; ring
  rw [hrew, Complex.re_ofReal_mul]

private lemma trace_resolvent_first_order_expand {I : Type*} [Fintype I] [DecidableEq I]
    (A Δ : Matrix I I ℂ) {B : Matrix I I ℂ} (hBH : B.IsHermitian) (u : ℝ) :
    (A * matFunc (fun x => (x + u)⁻¹) B * Δ * matFunc (fun x => (x + u)⁻¹) B).trace.re =
      ∑ j : I, ∑ k : I,
        ((hBH.eigenvalues j + u) * (hBH.eigenvalues k + u))⁻¹ *
          ((hBH.eigenvectorUnitary.1ᴴ * A * hBH.eigenvectorUnitary.1) j k *
           (hBH.eigenvectorUnitary.1ᴴ * Δ * hBH.eigenvectorUnitary.1) k j).re := by
  set D : Matrix I I ℂ := Matrix.diagonal (fun j => (((hBH.eigenvalues j + u)⁻¹ : ℝ) : ℂ))
  have hBu_eq : matFunc (fun x => (x + u)⁻¹) B =
      hBH.eigenvectorUnitary.1 * D * hBH.eigenvectorUnitary.1ᴴ := matFunc_eq_of_isHermitian _ hBH
  have hcyc : (A * matFunc (fun x => (x + u)⁻¹) B * Δ * matFunc (fun x => (x + u)⁻¹) B).trace =
      ((hBH.eigenvectorUnitary.1ᴴ * A * hBH.eigenvectorUnitary.1) * D *
        (hBH.eigenvectorUnitary.1ᴴ * Δ * hBH.eigenvectorUnitary.1) * D).trace := by
    rw [hBu_eq]
    calc (A * (hBH.eigenvectorUnitary.1 * D * hBH.eigenvectorUnitary.1ᴴ) * Δ *
            (hBH.eigenvectorUnitary.1 * D * hBH.eigenvectorUnitary.1ᴴ)).trace
        = ((A * (hBH.eigenvectorUnitary.1 * D * hBH.eigenvectorUnitary.1ᴴ) * Δ *
            (hBH.eigenvectorUnitary.1 * D)) * hBH.eigenvectorUnitary.1ᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (hBH.eigenvectorUnitary.1ᴴ *
            (A * (hBH.eigenvectorUnitary.1 * D * hBH.eigenvectorUnitary.1ᴴ) * Δ *
              (hBH.eigenvectorUnitary.1 * D))).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hcyc]
  exact trace_mul_diag_mul_diag_re _ _ hBH.eigenvalues u

private lemma resolvent_first_order_tendsto {I : Type*} [Fintype I] [DecidableEq I]
    {A B Δ : Matrix I I ℂ} (hB : IsStrictlyPos B) :
    Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..R,
        (A * matFunc (fun x => (x + u)⁻¹) B * Δ * matFunc (fun x => (x + u)⁻¹) B).trace.re)
      atTop (𝓝 (logDerivOp A B * Δ).trace.re) := by
  have hBH := hB.isHermitian
  have hlogD_expand : (logDerivOp A B * Δ).trace.re =
      ∑ j : I, ∑ k : I, invLogMean (hBH.eigenvalues j) (hBH.eigenvalues k) *
        ((hBH.eigenvectorUnitary.1ᴴ * A * hBH.eigenvectorUnitary.1) j k *
         (hBH.eigenvectorUnitary.1ᴴ * Δ * hBH.eigenvectorUnitary.1) k j).re := by
    set M : Matrix I I ℂ := Matrix.of fun j k =>
      (invLogMean (hBH.eigenvalues j) (hBH.eigenvalues k) : ℂ) *
        (hBH.eigenvectorUnitary.1ᴴ * A * hBH.eigenvectorUnitary.1) j k
    have hLD : logDerivOp A B = hBH.eigenvectorUnitary.1 * M * hBH.eigenvectorUnitary.1ᴴ := by
      unfold logDerivOp; rw [dif_pos hBH]
    have hcyc : (logDerivOp A B * Δ).trace =
        (M * (hBH.eigenvectorUnitary.1ᴴ * Δ * hBH.eigenvectorUnitary.1)).trace := by
      rw [hLD]
      calc (hBH.eigenvectorUnitary.1 * M * hBH.eigenvectorUnitary.1ᴴ * Δ).trace
          = ((hBH.eigenvectorUnitary.1 * M) * (hBH.eigenvectorUnitary.1ᴴ * Δ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((hBH.eigenvectorUnitary.1ᴴ * Δ) * (hBH.eigenvectorUnitary.1 * M)).trace :=
            Matrix.trace_mul_comm _ _
        _ = (((hBH.eigenvectorUnitary.1ᴴ * Δ * hBH.eigenvectorUnitary.1) * M)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (M * (hBH.eigenvectorUnitary.1ᴴ * Δ * hBH.eigenvectorUnitary.1)).trace :=
            Matrix.trace_mul_comm _ _
    rw [hcyc]
    simp only [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul]
  rw [hlogD_expand]
  have hsum_tend : Tendsto (fun R : ℝ => ∑ j : I, ∑ k : I,
      (∫ u in (0 : ℝ)..R, ((hBH.eigenvalues j + u) * (hBH.eigenvalues k + u))⁻¹) *
        ((hBH.eigenvectorUnitary.1ᴴ * A * hBH.eigenvectorUnitary.1) j k *
         (hBH.eigenvectorUnitary.1ᴴ * Δ * hBH.eigenvectorUnitary.1) k j).re)
      atTop (𝓝 (∑ j : I, ∑ k : I, invLogMean (hBH.eigenvalues j) (hBH.eigenvalues k) *
        ((hBH.eigenvectorUnitary.1ᴴ * A * hBH.eigenvectorUnitary.1) j k *
         (hBH.eigenvectorUnitary.1ᴴ * Δ * hBH.eigenvectorUnitary.1) k j).re)) :=
    tendsto_finset_sum' _ fun j _ => tendsto_finset_sum' _ fun k _ =>
      (invLogMean_integral (hB.2 j) (hB.2 k)).mul_const _
  refine hsum_tend.congr' (eventually_atTop.mpr ⟨0, fun R hR => ?_⟩)
  have hint_term : ∀ j k : I, IntervalIntegrable
      (fun u : ℝ => ((hBH.eigenvalues j + u) * (hBH.eigenvalues k + u))⁻¹ *
        ((hBH.eigenvectorUnitary.1ᴴ * A * hBH.eigenvectorUnitary.1) j k *
         (hBH.eigenvectorUnitary.1ᴴ * Δ * hBH.eigenvectorUnitary.1) k j).re) volume 0 R := fun j k =>
    ((ContinuousOn.inv₀ (f := fun u : ℝ => (hBH.eigenvalues j + u) * (hBH.eigenvalues k + u))
      ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id)) fun u hu => by
      rw [Set.uIcc_of_le hR] at hu; have h0 : 0 ≤ u := hu.1
      show (hBH.eigenvalues j + u) * (hBH.eigenvalues k + u) ≠ 0
      exact mul_ne_zero (by linarith [hB.2 j]) (by linarith [hB.2 k])).mul
      continuousOn_const).intervalIntegrable
  have hint_inner : ∀ j : I, IntervalIntegrable
      (fun u : ℝ => ∑ k : I, ((hBH.eigenvalues j + u) * (hBH.eigenvalues k + u))⁻¹ *
        ((hBH.eigenvectorUnitary.1ᴴ * A * hBH.eigenvectorUnitary.1) j k *
         (hBH.eigenvectorUnitary.1ᴴ * Δ * hBH.eigenvectorUnitary.1) k j).re) volume 0 R := fun j =>
    intervalIntegrable_finset_sum' Finset.univ fun k _ => hint_term j k
  simp_rw [trace_resolvent_first_order_expand A Δ hBH]
  rw [integral_finset_sum' Finset.univ fun j _ => hint_inner j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum' Finset.univ fun k _ => hint_term j k]
  exact Finset.sum_congr rfl fun k _ => (intervalIntegral.integral_mul_const _ _).symm

set_option maxHeartbeats 1600000 in
/-- First-order directional derivative of `t ↦ qRelEnt A ((1 - t) B + t C)` at `t = 0+`
for `A ≥ 0`, `B > 0`, `C ≥ 0` (uniformly bounded second-order remainder on `t ∈ (0, 1/2)`!). -/
lemma qRelEnt_first_order_deriv {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A B C : Matrix I I ℂ} (hA : A.PosSemidef) (hB : IsStrictlyPos B) (hC : C.PosSemidef) :
    Tendsto (fun t : ℝ => (qRelEnt A (((1 - t : ℝ) : ℂ) • B + (t : ℂ) • C) - qRelEnt A B) / t)
      (𝓝[>] 0) (𝓝 ((A.trace.re - (logDerivOp A B * C).trace.re) / Real.log 2)) := by
  have hBH := hB.isHermitian
  let U : Matrix I I ℂ := hBH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hBH
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU'U
  let μ := hBH.eigenvalues
  have hne_I : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty
  let bMin : ℝ := Finset.univ.inf' hne_I μ
  have hbMin_pos : 0 < bMin := (Finset.lt_inf'_iff hne_I).mpr fun j _ => hB.2 j
  have hbMin_le : ∀ j, bMin ≤ μ j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
  let Δ : Matrix I I ℂ := B - C
  have hΔH : Δ.IsHermitian := hBH.sub hC.isHermitian
  -- For any `t ∈ (0, 1/2)`, `B_t := (1 - t) B + t C = B - t Δ ≥ (1/2) bMin • 1 > 0`!
  -- By the resolvent identity `log B - log B_t = (1 / ln 2) ∫_0^∞ ((B_t + u)⁻¹ - (B + u)⁻¹) du`
  -- and `trace_resolvent_split`:
  -- `qRelEnt A B_t - qRelEnt A B = (A * (matLog B - matLog B_t)).trace.re`
  -- `= (t / ln 2) * Tr(logDerivOp A B * Δ) + (t^2 / ln 2) * ∫_0^∞ Tr((B_t + u)⁻¹ Δ (B + u)⁻¹ A (B + u)⁻¹ Δ) du`.
  -- And the error term is `≥ 0` and `≤ (t^2 / ln 2) * Tr(A) * Tr(Δ^2) / (bMin/2)^2`!
  have hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t < 1 / 2 →
      let Bt := ((1 - t : ℝ) : ℂ) • B + (t : ℂ) • C
      0 ≤ (qRelEnt A Bt - qRelEnt A B) / t - (A.trace.re - (logDerivOp A B * C).trace.re) / Real.log 2 ∧
      (qRelEnt A Bt - qRelEnt A B) / t - (A.trace.re - (logDerivOp A B * C).trace.re) / Real.log 2 ≤ t * K := by
    let K : ℝ := (A.trace.re * (Δ * Δ).trace.re * (2 / bMin) * (1 / bMin)) / Real.log 2
    have hAtr_nn : 0 ≤ A.trace.re := by
      have hAH := hA.isHermitian
      have hc : A.trace = ∑ j, (hAH.eigenvalues j : ℂ) := by
        conv_lhs => rw [spectral_decomp_mat hAH]
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigenvectorUnitary_mul_left hAH, Matrix.one_mul]
        simp [Matrix.trace, Matrix.diag]
      have hr : A.trace.re = ∑ j, hAH.eigenvalues j := by simpa [Complex.re_sum] using congrArg Complex.re hc
      rw [hr]; exact Finset.sum_nonneg fun j _ => hA.eigenvalues_nonneg j
    have hΔ2_psd : (Δ * Δ).PosSemidef := by simpa [hΔH.eq] using Matrix.posSemidef_conjTranspose_mul_self Δ
    have hΔ2_nn : 0 ≤ (Δ * Δ).trace.re := by
      have hH := hΔ2_psd.isHermitian
      have hc : (Δ * Δ).trace = ∑ j, (hH.eigenvalues j : ℂ) := by
        conv_lhs => rw [spectral_decomp_mat hH]
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigenvectorUnitary_mul_left hH, Matrix.one_mul]
        simp [Matrix.trace, Matrix.diag]
      have hr : (Δ * Δ).trace.re = ∑ j, hH.eigenvalues j := by simpa [Complex.re_sum] using congrArg Complex.re hc
      rw [hr]; exact Finset.sum_nonneg fun j _ => hΔ2_psd.eigenvalues_nonneg j
    refine ⟨K, div_nonneg (by positivity) (Real.log_pos one_lt_two).le, fun t ht0 ht1 => ?_⟩
    let Bt : Matrix I I ℂ := ((1 - t : ℝ) : ℂ) • B + (t : ℂ) • C
    have hBt_ge : (Bt - (((bMin / 2 : ℝ) : ℂ) • 1)).PosSemidef := by
      have hB_ge : (B - (bMin : ℂ) • 1).PosSemidef := by
        have h1 : B - (bMin : ℂ) • 1 = U * Matrix.diagonal (fun j => ((μ j - bMin : ℝ) : ℂ)) * Uᴴ := by
          conv_lhs => rw [spectral_decomp_mat hBH]
          have h1_eq : (bMin : ℂ) • (1 : Matrix I I ℂ) = U * Matrix.diagonal (fun _ => (bMin : ℂ)) * Uᴴ := by
            rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
          rw [h1_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij, μ]
        rw [h1]
        exact (Matrix.PosSemidef.diagonal fun j => Complex.zero_le_real.mpr (by linarith [hbMin_le j])).mul_mul_conjTranspose_same U
      have hsplit : Bt - ((bMin / 2 : ℝ) : ℂ) • 1 =
          ((1 - t : ℝ) : ℂ) • (B - (bMin : ℂ) • 1) +
          ((bMin * (1 / 2 - t) : ℝ) : ℂ) • 1 + (t : ℂ) • C := by
        ext i j; simp only [Bt, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      rw [hsplit]
      exact ((hB_ge.smul (Complex.zero_le_real.mpr (by linarith))).add
        (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by nlinarith)))).add
        (hC.smul (Complex.zero_le_real.mpr ht0.le))
    have hBt_pos : IsStrictlyPos Bt := by
      have heq : Bt = (Bt - ((bMin / 2 : ℝ) : ℂ) • 1) + ((bMin / 2 : ℝ) : ℂ) • 1 := by abel
      rw [heq]; exact posSemidef_add_smul_one_strictlyPos hBt_ge (by positivity)
    have hBtH := hBt_pos.isHermitian
    -- `qRelEnt A Bt - qRelEnt A B = (A * matLog B).trace.re - (A * matLog Bt).trace.re`
    have hq_diff : qRelEnt A Bt - qRelEnt A B = (A * matLog B).trace.re - (A * matLog Bt).trace.re := by
      rw [qRelEnt_eq_trace_log hA hBt_pos.1 (suppIncluded_of_isStrictlyPos A hBt_pos),
          qRelEnt_eq_trace_log hA hB.1 (suppIncluded_of_isStrictlyPos A hB),
          Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re]
      ring
    -- Resolvent integral: for every `R ≥ 0`,
    -- `∫_0^R Tr(A * ((Bt + u)⁻¹ - (B + u)⁻¹)).re du → Real.log 2 * ((A * matLog B).trace.re - (A * matLog Bt).trace.re)`
    -- AND for each `u ≥ 0`, `Tr(A * ((Bt + u)⁻¹ - (B + u)⁻¹)).re = t * Tr(A * (B + u)⁻¹ Δ (B + u)⁻¹).re + t^2 * err(u)`!
    let Bu_inv : ℝ → Matrix I I ℂ := fun u => matFunc (fun x => (x + u)⁻¹) B
    let Btu_inv : ℝ → Matrix I I ℂ := fun u => matFunc (fun x => (x + u)⁻¹) Bt
    have hres_u : ∀ u : ℝ, 0 ≤ u →
        (A * (Btu_inv u - Bu_inv u)).trace.re =
        t * (A * Bu_inv u * Δ * Bu_inv u).trace.re +
        t ^ 2 * (Btu_inv u * (Δ * Bu_inv u * A * Bu_inv u * Δ)).trace.re := fun u hu => by
      have hBu_mul : Bu_inv u * (B + (u : ℂ) • 1) = 1 := by
        have h1 : B + (u : ℂ) • 1 = matFunc (fun x => x + u) B := by
          rw [matFunc_eq_of_isHermitian _ hBH]
          conv_lhs => rw [spectral_decomp_mat hBH]
          have hu1 : (u : ℂ) • (1 : Matrix I I ℂ) = U * Matrix.diagonal (fun _ => (u : ℂ)) * Uᴴ := by
            rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
          rw [hu1, ← Matrix.add_mul, ← Matrix.mul_add]
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
        rw [h1, matFunc_mul_matFunc _ _ hBH, matFunc_eq_of_isHermitian _ hBH]
        have hdiag : Matrix.diagonal (fun j => (((μ j + u)⁻¹ * (μ j + u) : ℝ) : ℂ)) = 1 := by
          ext i j; by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            exact_mod_cast inv_mul_cancel₀ (show μ i + u ≠ 0 by linarith [hB.2 i])
          · simp [hij]
        rw [hdiag, Matrix.mul_one, hUU']
      have hBtu_mul : (Bt + (u : ℂ) • 1) * Btu_inv u = 1 := by
        have h1 : Bt + (u : ℂ) • 1 = matFunc (fun x => x + u) Bt := by
          rw [matFunc_eq_of_isHermitian _ hBtH]
          conv_lhs => rw [spectral_decomp_mat hBtH]
          have hUU't := mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hBtH)
          have hu1 : (u : ℂ) • (1 : Matrix I I ℂ) =
              hBtH.eigenvectorUnitary.1 * Matrix.diagonal (fun _ => (u : ℂ)) *
              hBtH.eigenvectorUnitary.1ᴴ := by
            rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU't]
          rw [hu1, ← Matrix.add_mul, ← Matrix.mul_add]
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
        rw [h1, matFunc_mul_matFunc _ _ hBtH, matFunc_eq_of_isHermitian _ hBtH]
        have hdiag : Matrix.diagonal (fun j => (((hBtH.eigenvalues j + u) * (hBtH.eigenvalues j + u)⁻¹ : ℝ) : ℂ)) = 1 := by
          ext i j; by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            exact_mod_cast mul_inv_cancel₀ (show hBtH.eigenvalues i + u ≠ 0 by linarith [hBt_pos.2 i])
          · simp [hij]
        rw [hdiag, Matrix.mul_one, mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hBtH)]
      have hdiff_eq : (B + (u : ℂ) • 1) - (Bt + (u : ℂ) • 1) = (t : ℂ) • Δ := by
        ext i j; simp only [Bt, Δ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      exact trace_resolvent_second_order ht0.ne' hBu_mul hBtu_mul hdiff_eq
    -- Bounds on the second-order term `err(u) := (Btu_inv u * (Δ * Bu_inv u * A * Bu_inv u * Δ)).trace.re`:
    -- `0 ≤ err(u) ≤ A.trace.re * (Δ * Δ).trace.re * (bMin / 2 + u)⁻¹ * (bMin + u)⁻²`!
    have herr_bounds : ∀ u : ℝ, 0 ≤ u →
        0 ≤ (Btu_inv u * (Δ * Bu_inv u * A * Bu_inv u * Δ)).trace.re ∧
        (Btu_inv u * (Δ * Bu_inv u * A * Bu_inv u * Δ)).trace.re ≤
          A.trace.re * (Δ * Δ).trace.re * ((bMin / 2 + u)⁻¹ * (bMin + u)⁻¹ ^ 2) := fun u hu => by
      have hBuH : (Bu_inv u).IsHermitian := by
        dsimp only [Bu_inv]
        rw [matFunc_eq_of_isHermitian _ hBH]
        change (U * Matrix.diagonal (fun j => (((μ j + u)⁻¹ : ℝ) : ℂ)) * Uᴴ)ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.mul_assoc]; congr 2
      let M_u : Matrix I I ℂ := Δ * Bu_inv u * A * Bu_inv u * Δ
      have hMu_psd : M_u.PosSemidef := by
        have h1 : M_u = (Δ * Bu_inv u) * A * (Δ * Bu_inv u)ᴴ := by
          dsimp [M_u]; rw [Matrix.conjTranspose_mul, hBuH.eq, hΔH.eq]; simp only [Matrix.mul_assoc]
        rw [h1]; exact hA.mul_mul_conjTranspose_same _
      have hBtu_eig : ∀ j, 0 ≤ (hBtH.eigenvalues j + u)⁻¹ ∧ (hBtH.eigenvalues j + u)⁻¹ ≤ (bMin / 2 + u)⁻¹ := fun j => by
        have hge : bMin / 2 ≤ hBtH.eigenvalues j := by
          let v : I → ℂ := fun i => hBtH.eigenvectorUnitary.1 i j
          have hv_norm : (star v ⬝ᵥ v).re = 1 := by
            have hc := congrFun (congrFun (eigenvectorUnitary_mul_left hBtH) j) j
            have h2 : star v ⬝ᵥ v = 1 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dotProduct, v] using hc
            rw [h2, Complex.one_re]
          have hq : 0 ≤ (star v ⬝ᵥ (Bt - ((bMin / 2 : ℝ) : ℂ) • 1).mulVec v).re := by
            simpa [RCLike.re_to_complex] using hBt_ge.re_dotProduct_nonneg v
          rw [Matrix.sub_mulVec, eigenvec_mulVec hBtH j, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_sub, dotProduct_smul, dotProduct_smul, Complex.sub_re,
            smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hv_norm, mul_one, mul_one] at hq
          linarith
        exact ⟨inv_nonneg.mpr (by linarith [hBt_pos.2 j]), inv_anti₀ (by linarith) (by linarith)⟩
      -- `Tr(Btu_inv u * M_u) = ∑ j, (hBtH.eigenvalues j + u)⁻¹ * ⟨v_j | M_u | v_j⟩ ∈ [0, (bMin/2 + u)⁻¹ * Tr(M_u)]`
      have htr_Mu : (Btu_inv u * M_u).trace.re =
          ∑ j : I, (hBtH.eigenvalues j + u)⁻¹ *
            ((hBtH.eigenvectorUnitary.1ᴴ * M_u * hBtH.eigenvectorUnitary.1) j j).re := by
        rw [Matrix.trace_mul_comm, trace_mul_matFunc_re _ M_u hBtH]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hdiag_nn : ∀ j : I, 0 ≤ ((hBtH.eigenvectorUnitary.1ᴴ * M_u *
          hBtH.eigenvectorUnitary.1) j j).re := fun j => by
        have h1 : ((hBtH.eigenvectorUnitary.1ᴴ * M_u *
            hBtH.eigenvectorUnitary.1) j j).re =
            (star (fun i => hBtH.eigenvectorUnitary.1 i j) ⬝ᵥ
              M_u.mulVec (fun i => hBtH.eigenvectorUnitary.1 i j)).re := by
          congr 1; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
            Pi.star_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [h1]; exact hMu_psd.re_dotProduct_nonneg _
      have hsum_diag : ∑ j : I, ((hBtH.eigenvectorUnitary.1ᴴ * M_u *
          hBtH.eigenvectorUnitary.1) j j).re = M_u.trace.re := by
        have hc : (hBtH.eigenvectorUnitary.1ᴴ * M_u *
            hBtH.eigenvectorUnitary.1).trace = M_u.trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hBtH),
            Matrix.one_mul]
        simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using congrArg Complex.re hc
      constructor
      · rw [htr_Mu]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hBtu_eig j).1 (hdiag_nn j)
      · -- Bound `M_u.trace.re ≤ A.trace.re * (Δ * Δ).trace.re * (bMin + u)⁻¹ ^ 2`
        have hMu_tr_le : M_u.trace.re ≤ A.trace.re * (Δ * Δ).trace.re * (bMin + u)⁻¹ ^ 2 := by
          -- `M_u.trace = Tr(A * (Bu_inv u * Δ * Δ * Bu_inv u))`
          -- Since `A ≥ 0`, `A ≤ A.trace.re • 1`!
          have hA_le : ((A.trace.re : ℂ) • (1 : Matrix I I ℂ) - A).PosSemidef := by
            have hAH := hA.isHermitian
            have hsum : ∑ j, hAH.eigenvalues j = A.trace.re := by
              have hc : A.trace = ∑ j, (hAH.eigenvalues j : ℂ) := by
                conv_lhs => rw [spectral_decomp_mat hAH]
                rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigenvectorUnitary_mul_left hAH, Matrix.one_mul]
                simp [Matrix.trace, Matrix.diag]
              simpa [Complex.re_sum] using (congrArg Complex.re hc).symm
            have h1 : (A.trace.re : ℂ) • (1 : Matrix I I ℂ) - A =
                hAH.eigenvectorUnitary.1 *
                  Matrix.diagonal (fun j => ((A.trace.re - hAH.eigenvalues j : ℝ) : ℂ)) *
                  hAH.eigenvectorUnitary.1ᴴ := by
              have hUU'A := mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hAH)
              conv_lhs => arg 2; rw [spectral_decomp_mat hAH]
              have h1_eq : (A.trace.re : ℂ) • (1 : Matrix I I ℂ) =
                  hAH.eigenvectorUnitary.1 *
                    Matrix.diagonal (fun _ => (A.trace.re : ℂ)) *
                    hAH.eigenvectorUnitary.1ᴴ := by
                rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU'A]
              rw [h1_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
              congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
            rw [h1]
            refine (Matrix.PosSemidef.diagonal fun j => Complex.zero_le_real.mpr ?_).mul_mul_conjTranspose_same _
            have := Finset.single_le_sum (fun i _ => hA.eigenvalues_nonneg i) (Finset.mem_univ j)
            linarith
          have hN_psd : (Bu_inv u * (Δ * Δ) * Bu_inv u).PosSemidef := by
            have h1 : Bu_inv u * (Δ * Δ) * Bu_inv u = (Bu_inv u * Δ) * 1 * (Bu_inv u * Δ)ᴴ := by
              rw [Matrix.mul_one, Matrix.conjTranspose_mul, hBuH.eq, hΔH.eq]; simp only [Matrix.mul_assoc]
            rw [h1]; exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same _
          have hcyc1 : M_u.trace = (A * (Bu_inv u * (Δ * Δ) * Bu_inv u)).trace := by
            dsimp [M_u]
            calc (Δ * Bu_inv u * A * Bu_inv u * Δ).trace
                = (Δ * (Δ * Bu_inv u * A * Bu_inv u)).trace := Matrix.trace_mul_comm _ _
              _ = ((Δ * Δ * Bu_inv u) * (A * Bu_inv u)).trace := by simp only [Matrix.mul_assoc]
              _ = ((A * Bu_inv u) * (Δ * Δ * Bu_inv u)).trace := Matrix.trace_mul_comm _ _
              _ = (A * (Bu_inv u * (Δ * Δ) * Bu_inv u)).trace := by simp only [Matrix.mul_assoc]
          have hle1 : M_u.trace.re ≤ A.trace.re * (Bu_inv u * (Δ * Δ) * Bu_inv u).trace.re := by
            have hdiff_nn : 0 ≤ (((A.trace.re : ℂ) • (1 : Matrix I I ℂ) - A) * (Bu_inv u * (Δ * Δ) * Bu_inv u)).trace.re := by
              have hNH := hN_psd.isHermitian
              have h1 : (((A.trace.re : ℂ) • (1 : Matrix I I ℂ) - A) * (Bu_inv u * (Δ * Δ) * Bu_inv u)).trace.re =
                  ∑ j : I, hNH.eigenvalues j *
                    (star (fun i => hNH.eigenvectorUnitary.1 i j) ⬝ᵥ
                      ((A.trace.re : ℂ) • (1 : Matrix I I ℂ) - A).mulVec
                        (fun i => hNH.eigenvectorUnitary.1 i j)).re := by
                have hc : (((A.trace.re : ℂ) • (1 : Matrix I I ℂ) - A) * (Bu_inv u * (Δ * Δ) * Bu_inv u)).trace =
                    ∑ j : I, (hNH.eigenvectorUnitary.1ᴴ * ((A.trace.re : ℂ) • 1 - A) *
                      hNH.eigenvectorUnitary.1) j j * (hNH.eigenvalues j : ℂ) := by
                  conv_lhs => rw [spectral_decomp_mat hNH]
                  calc _ = (hNH.eigenvectorUnitary.1ᴴ * (((A.trace.re : ℂ) • 1 - A) *
                        (hNH.eigenvectorUnitary.1 * Matrix.diagonal (fun j => (hNH.eigenvalues j : ℂ))))).trace := by
                        rw [← Matrix.mul_assoc ((A.trace.re : ℂ) • 1 - A), Matrix.trace_mul_comm]
                    _ = ((hNH.eigenvectorUnitary.1ᴴ * ((A.trace.re : ℂ) • 1 - A) *
                        hNH.eigenvectorUnitary.1) * Matrix.diagonal (fun j => (hNH.eigenvalues j : ℂ))).trace := by
                        simp only [Matrix.mul_assoc]
                    _ = _ := by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
                rw [hc, Complex.re_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [mul_comm, Complex.re_ofReal_mul]
                congr 1; congr 1
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
                  Pi.star_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
              rw [h1]
              exact Finset.sum_nonneg fun j _ => mul_nonneg (hN_psd.eigenvalues_nonneg j) (hA_le.re_dotProduct_nonneg _)
            rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
              Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, ← hcyc1] at hdiff_nn
            linarith
          have hle2 : (Bu_inv u * (Δ * Δ) * Bu_inv u).trace.re ≤ (Δ * Δ).trace.re * (bMin + u)⁻¹ ^ 2 := by
            have hcyc2 : (Bu_inv u * (Δ * Δ) * Bu_inv u).trace = ((Δ * Δ) * (Bu_inv u * Bu_inv u)).trace := by
              rw [Matrix.trace_mul_comm (Bu_inv u * (Δ * Δ)) (Bu_inv u), ← Matrix.mul_assoc, Matrix.trace_mul_comm]
            rw [hcyc2, show Bu_inv u * Bu_inv u = matFunc (fun x => (x + u)⁻¹ ^ 2) B by
              rw [matFunc_mul_matFunc _ _ hBH]; congr 1; ext x; ring]
            rw [trace_mul_matFunc_re _ (Δ * Δ) hBH]
            have hdiag_nn' : ∀ j : I, 0 ≤ ((Uᴴ * (Δ * Δ) * U) j j).re := fun j => by
              have h1 : ((Uᴴ * (Δ * Δ) * U) j j).re = (star (fun i => U i j) ⬝ᵥ (Δ * Δ).mulVec (fun i => U i j)).re := by
                congr 1; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
                  Pi.star_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun i _ => by ring
              rw [h1]; exact hΔ2_psd.re_dotProduct_nonneg _
            have hsum_d : ∑ j : I, ((Uᴴ * (Δ * Δ) * U) j j).re = (Δ * Δ).trace.re := by
              have hc : (Uᴴ * (Δ * Δ) * U).trace = (Δ * Δ).trace := by
                rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
              simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using congrArg Complex.re hc
            calc ∑ j : I, ((Uᴴ * (Δ * Δ) * U) j j).re * (μ j + u)⁻¹ ^ 2
                ≤ ∑ j : I, ((Uᴴ * (Δ * Δ) * U) j j).re * (bMin + u)⁻¹ ^ 2 :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hB.2 j]))
                      (inv_anti₀ (by linarith) (by linarith [hbMin_le j])) 2) (hdiag_nn' j)
              _ = (Δ * Δ).trace.re * (bMin + u)⁻¹ ^ 2 := by rw [← Finset.sum_mul, hsum_d]
          calc M_u.trace.re ≤ A.trace.re * (Bu_inv u * (Δ * Δ) * Bu_inv u).trace.re := hle1
            _ ≤ A.trace.re * ((Δ * Δ).trace.re * (bMin + u)⁻¹ ^ 2) := mul_le_mul_of_nonneg_left hle2 hAtr_nn
            _ = A.trace.re * (Δ * Δ).trace.re * (bMin + u)⁻¹ ^ 2 := by ring
        calc (Btu_inv u * M_u).trace.re
            = ∑ j : I, (hBtH.eigenvalues j + u)⁻¹ *
                ((hBtH.eigenvectorUnitary.1ᴴ * M_u * hBtH.eigenvectorUnitary.1) j j).re := htr_Mu
          _ ≤ ∑ j : I, (bMin / 2 + u)⁻¹ *
                ((hBtH.eigenvectorUnitary.1ᴴ * M_u * hBtH.eigenvectorUnitary.1) j j).re :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hBtu_eig j).2 (hdiag_nn j)
          _ = (bMin / 2 + u)⁻¹ * M_u.trace.re := by rw [← Finset.mul_sum, hsum_diag]
          _ ≤ (bMin / 2 + u)⁻¹ * (A.trace.re * (Δ * Δ).trace.re * (bMin + u)⁻¹ ^ 2) :=
              mul_le_mul_of_nonneg_left hMu_tr_le (inv_nonneg.mpr (by linarith))
          _ = A.trace.re * (Δ * Δ).trace.re * ((bMin / 2 + u)⁻¹ * (bMin + u)⁻¹ ^ 2) := by ring
    -- Now integrate `hres_u` over `u ∈ [0, R]` and take `R → ∞`!
    -- LHS integral → `Real.log 2 * ((A * matLog B).trace.re - (A * matLog Bt).trace.re)`
    -- First RHS term integral → `t * (logDerivOp A B * Δ).trace.re = t * (A.trace.re - (logDerivOp A B * C).trace.re)`
    -- Second RHS term integral ∈ `[0, t^2 * A.trace.re * (Δ * Δ).trace.re * (2/bMin) * (1/bMin)]`!
    have hLHS_tend : Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..R, (A * (Btu_inv u - Bu_inv u)).trace.re)
        atTop (𝓝 (Real.log 2 * (qRelEnt A Bt - qRelEnt A B))) := by
      rw [hq_diff]
      -- Each `∫_0^R Tr(A * (Btu_inv u - Bu_inv u)).re du` = `∑_j a_j (log(λ_j+R) - log λ_j) - ∑_j b_j (log(μ_j+R) - log μ_j)`
      have hterm_eq : ∀ R : ℝ, 0 ≤ R →
          (∫ u in (0 : ℝ)..R, (A * (Btu_inv u - Bu_inv u)).trace.re) =
          (∑ j : I, ((hBtH.eigenvectorUnitary.1ᴴ * A * hBtH.eigenvectorUnitary.1) j j).re *
            (Real.log (hBtH.eigenvalues j + R) - Real.log (hBtH.eigenvalues j))) -
          (∑ j : I, ((Uᴴ * A * U) j j).re * (Real.log (μ j + R) - Real.log (μ j))) := fun R hR => by
        have hsplit : ∀ u : ℝ, (A * (Btu_inv u - Bu_inv u)).trace.re =
            (∑ j : I, ((hBtH.eigenvectorUnitary.1ᴴ * A * hBtH.eigenvectorUnitary.1) j j).re *
              (hBtH.eigenvalues j + u)⁻¹) -
            (∑ j : I, ((Uᴴ * A * U) j j).re * (μ j + u)⁻¹) := fun u => by
          rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
            trace_mul_matFunc_re _ A hBtH, trace_mul_matFunc_re _ A hBH]
        simp_rw [hsplit]
        have hint1 : ∀ j : I, IntervalIntegrable (fun u : ℝ =>
            ((hBtH.eigenvectorUnitary.1ᴴ * A * hBtH.eigenvectorUnitary.1) j j).re *
              (hBtH.eigenvalues j + u)⁻¹) volume 0 R := fun j =>
          (continuousOn_const.mul (ContinuousOn.inv₀ (f := fun u : ℝ => hBtH.eigenvalues j + u)
            (continuousOn_const.add continuousOn_id) fun u hu => by
            rw [Set.uIcc_of_le hR] at hu; have h0 : 0 ≤ u := hu.1; show hBtH.eigenvalues j + u ≠ 0; linarith [hBt_pos.2 j])).intervalIntegrable
        have hint2 : ∀ j : I, IntervalIntegrable (fun u : ℝ => ((Uᴴ * A * U) j j).re * (μ j + u)⁻¹) volume 0 R := fun j =>
          (continuousOn_const.mul (ContinuousOn.inv₀ (f := fun u : ℝ => μ j + u)
            (continuousOn_const.add continuousOn_id) fun u hu => by
            rw [Set.uIcc_of_le hR] at hu; have h0 : 0 ≤ u := hu.1; show μ j + u ≠ 0; linarith [hB.2 j])).intervalIntegrable
        have hint1_sum : IntervalIntegrable (fun u : ℝ => ∑ j : I,
            ((hBtH.eigenvectorUnitary.1ᴴ * A * hBtH.eigenvectorUnitary.1) j j).re *
              (hBtH.eigenvalues j + u)⁻¹) volume 0 R := by
          have h1 := IntervalIntegrable.sum Finset.univ fun j _ => hint1 j
          have h2 : (∑ j : I, fun u : ℝ => ((hBtH.eigenvectorUnitary.1ᴴ * A * hBtH.eigenvectorUnitary.1) j j).re * (hBtH.eigenvalues j + u)⁻¹) =
              fun u : ℝ => ∑ j : I, ((hBtH.eigenvectorUnitary.1ᴴ * A * hBtH.eigenvectorUnitary.1) j j).re * (hBtH.eigenvalues j + u)⁻¹ := by
            ext u; simp
          rwa [h2] at h1
        have hint2_sum : IntervalIntegrable (fun u : ℝ => ∑ j : I, ((Uᴴ * A * U) j j).re * (μ j + u)⁻¹) volume 0 R := by
          have h1 := IntervalIntegrable.sum Finset.univ fun j _ => hint2 j
          have h2 : (∑ j : I, fun u : ℝ => ((Uᴴ * A * U) j j).re * (μ j + u)⁻¹) =
              fun u : ℝ => ∑ j : I, ((Uᴴ * A * U) j j).re * (μ j + u)⁻¹ := by
            ext u; simp
          rwa [h2] at h1
        rw [intervalIntegral.integral_sub hint1_sum hint2_sum,
          integral_finset_sum' Finset.univ fun j _ => hint1 j,
          integral_finset_sum' Finset.univ fun j _ => hint2 j]
        congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
        · rw [intervalIntegral.integral_const_mul]
          congr 1
          have hd : ∀ u ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun x => Real.log (hBtH.eigenvalues j + x))
              ((hBtH.eigenvalues j + u)⁻¹) u := fun u hu => by
            rw [Set.uIcc_of_le hR] at hu; have h0 : 0 ≤ u := hu.1
            simpa using ((hasDerivAt_id u).const_add (hBtH.eigenvalues j)).log (show hBtH.eigenvalues j + u ≠ 0 by linarith [hBt_pos.2 j])
          have hc : ContinuousOn (fun u : ℝ => (hBtH.eigenvalues j + u)⁻¹) (Set.uIcc (0 : ℝ) R) :=
            ContinuousOn.inv₀ (f := fun u : ℝ => hBtH.eigenvalues j + u) (continuousOn_const.add continuousOn_id) fun u hu => by
              rw [Set.uIcc_of_le hR] at hu; have h0 : 0 ≤ u := hu.1; show hBtH.eigenvalues j + u ≠ 0; linarith [hBt_pos.2 j]
          simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
        · rw [intervalIntegral.integral_const_mul]
          congr 1
          have hd : ∀ u ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun x => Real.log (μ j + x))
              ((μ j + u)⁻¹) u := fun u hu => by
            rw [Set.uIcc_of_le hR] at hu; have h0 : 0 ≤ u := hu.1
            simpa using ((hasDerivAt_id u).const_add (μ j)).log (show μ j + u ≠ 0 by linarith [hB.2 j])
          have hc : ContinuousOn (fun u : ℝ => (μ j + u)⁻¹) (Set.uIcc (0 : ℝ) R) :=
            ContinuousOn.inv₀ (f := fun u : ℝ => μ j + u) (continuousOn_const.add continuousOn_id) fun u hu => by
              rw [Set.uIcc_of_le hR] at hu; have h0 : 0 ≤ u := hu.1; show μ j + u ≠ 0; linarith [hB.2 j]
          simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
      -- Rewrite `log(x + R) = log(1 + x/R) + log R` so the `log R` terms cancel (both sums equal `A.trace.re`)!
      have hsum_t : ∑ j : I, ((hBtH.eigenvectorUnitary.1ᴴ * A *
          hBtH.eigenvectorUnitary.1) j j).re = A.trace.re := by
        have hc : (hBtH.eigenvectorUnitary.1ᴴ * A *
            hBtH.eigenvectorUnitary.1).trace = A.trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hBtH), Matrix.one_mul]
        simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using congrArg Complex.re hc
      have hsum_0 : ∑ j : I, ((Uᴴ * A * U) j j).re = A.trace.re := by
        have hc : (Uᴴ * A * U).trace = A.trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
        simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using congrArg Complex.re hc
      have hlog_cancel : ∀ R : ℝ, 0 < R →
          (∑ j : I, ((hBtH.eigenvectorUnitary.1ᴴ * A * hBtH.eigenvectorUnitary.1) j j).re *
            (Real.log (hBtH.eigenvalues j + R) - Real.log (hBtH.eigenvalues j))) -
          (∑ j : I, ((Uᴴ * A * U) j j).re * (Real.log (μ j + R) - Real.log (μ j))) =
          (∑ j : I, ((hBtH.eigenvectorUnitary.1ᴴ * A * hBtH.eigenvectorUnitary.1) j j).re *
            Real.log (hBtH.eigenvalues j / R + 1)) -
          (∑ j : I, ((Uᴴ * A * U) j j).re * Real.log (μ j / R + 1)) +
          Real.log 2 * ((A * matLog B).trace.re - (A * matLog Bt).trace.re) := fun R hR => by
        have h1 : ∀ j : I, Real.log (hBtH.eigenvalues j + R) = Real.log (hBtH.eigenvalues j / R + 1) + Real.log R := fun j => by
          have hj := hBt_pos.2 j
          rw [← Real.log_mul (by positivity) hR.ne']
          congr 1; field_simp [hR.ne']
        have h2 : ∀ j : I, Real.log (μ j + R) = Real.log (μ j / R + 1) + Real.log R := fun j => by
          have hj := hB.2 j
          rw [← Real.log_mul (by positivity) hR.ne']
          congr 1; field_simp [hR.ne']
        simp_rw [h1, h2]
        have hlogB : Real.log 2 * (A * matLog B).trace.re = ∑ j : I, ((Uᴴ * A * U) j j).re * Real.log (μ j) := by
          unfold matLog; rw [trace_mul_matFunc_re _ A hBH, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : 0 < hBH.eigenvalues j := hB.2 j
          simp only [hj, ↓reduceIte, log2]
          change Real.log 2 * (((Uᴴ * A * U) j j).re * (Real.log (μ j) / Real.log 2)) = _
          field_simp [(Real.log_pos one_lt_two).ne']
        have hlogBt : Real.log 2 * (A * matLog Bt).trace.re =
            ∑ j : I, ((hBtH.eigenvectorUnitary.1ᴴ * A *
              hBtH.eigenvectorUnitary.1) j j).re * Real.log (hBtH.eigenvalues j) := by
          unfold matLog; rw [trace_mul_matFunc_re _ A hBtH, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : 0 < hBtH.eigenvalues j := hBt_pos.2 j
          simp only [hj, ↓reduceIte, log2]
          field_simp [(Real.log_pos one_lt_two).ne']
        have hA_t : (∑ j : I, ((hBtH.eigenvectorUnitary.1ᴴ * A *
            hBtH.eigenvectorUnitary.1) j j).re *
            (Real.log (hBtH.eigenvalues j / R + 1) + Real.log R - Real.log (hBtH.eigenvalues j))) =
            (∑ j : I, ((hBtH.eigenvectorUnitary.1ᴴ * A *
              hBtH.eigenvectorUnitary.1) j j).re * Real.log (hBtH.eigenvalues j / R + 1)) +
            A.trace.re * Real.log R - Real.log 2 * (A * matLog Bt).trace.re := by
          rw [hlogBt, ← hsum_t, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        have hA_0 : (∑ j : I, ((Uᴴ * A * U) j j).re *
            (Real.log (μ j / R + 1) + Real.log R - Real.log (μ j))) =
            (∑ j : I, ((Uᴴ * A * U) j j).re * Real.log (μ j / R + 1)) +
            A.trace.re * Real.log R - Real.log 2 * (A * matLog B).trace.re := by
          rw [hlogB, ← hsum_0, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hA_t, hA_0]; ring
      have htend_rhs : Tendsto (fun R : ℝ =>
          (∑ j : I, ((hBtH.eigenvectorUnitary.1ᴴ * A * hBtH.eigenvectorUnitary.1) j j).re *
            Real.log (hBtH.eigenvalues j / R + 1)) -
          (∑ j : I, ((Uᴴ * A * U) j j).re * Real.log (μ j / R + 1)) +
          Real.log 2 * ((A * matLog B).trace.re - (A * matLog Bt).trace.re))
          atTop (𝓝 (Real.log 2 * ((A * matLog B).trace.re - (A * matLog Bt).trace.re))) := by
        have ht1 : Tendsto (fun R : ℝ => ∑ j : I,
            ((hBtH.eigenvectorUnitary.1ᴴ * A * hBtH.eigenvectorUnitary.1) j j).re *
              Real.log (hBtH.eigenvalues j / R + 1)) atTop (𝓝 0) := by
          simpa using tendsto_finset_sum' (Finset.univ : Finset I) fun j _ =>
            (tendsto_const_nhds.mul (show Tendsto (fun R : ℝ => Real.log (hBtH.eigenvalues j / R + 1)) atTop (𝓝 0) from by
              have h1 : Tendsto (fun R : ℝ => hBtH.eigenvalues j / R + 1) atTop (𝓝 1) := by
                simpa using (tendsto_const_nhds.div_atTop tendsto_id).add (tendsto_const_nhds (x := (1 : ℝ)))
              simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1))
        have ht2 : Tendsto (fun R : ℝ => ∑ j : I, ((Uᴴ * A * U) j j).re * Real.log (μ j / R + 1)) atTop (𝓝 0) := by
          simpa using tendsto_finset_sum' (Finset.univ : Finset I) fun j _ =>
            (tendsto_const_nhds.mul (show Tendsto (fun R : ℝ => Real.log (μ j / R + 1)) atTop (𝓝 0) from by
              have h1 : Tendsto (fun R : ℝ => μ j / R + 1) atTop (𝓝 1) := by
                simpa using (tendsto_const_nhds.div_atTop tendsto_id).add (tendsto_const_nhds (x := (1 : ℝ)))
              simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1))
        simpa using (ht1.sub ht2).add (tendsto_const_nhds (x := Real.log 2 * ((A * matLog B).trace.re - (A * matLog Bt).trace.re)))
      exact htend_rhs.congr' (eventually_atTop.mpr ⟨1, fun R hR => by
        dsimp only; rw [hterm_eq R (by linarith), hlog_cancel R (by linarith)]⟩)
    -- First-order RHS integral → `t * (A.trace.re - (logDerivOp A B * C).trace.re)`
    have hRHS1_tend : Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..R, (A * Bu_inv u * Δ * Bu_inv u).trace.re)
        atTop (𝓝 (A.trace.re - (logDerivOp A B * C).trace.re)) := by
      have htr_Δ : (logDerivOp A B * Δ).trace.re = A.trace.re - (logDerivOp A B * C).trace.re := by
        dsimp [Δ]; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, trace_logDerivOp_mul_self hA.isHermitian hB]
      rw [← htr_Δ]
      exact resolvent_first_order_tendsto hB
    -- Compare the integrals on `[0, R]` for all `R ≥ 0`!
    have hR_le : ∀ R : ℝ, 0 ≤ R →
        t * (∫ u in (0 : ℝ)..R, (A * Bu_inv u * Δ * Bu_inv u).trace.re) ≤
          (∫ u in (0 : ℝ)..R, (A * (Btu_inv u - Bu_inv u)).trace.re) ∧
        (∫ u in (0 : ℝ)..R, (A * (Btu_inv u - Bu_inv u)).trace.re) ≤
          t * (∫ u in (0 : ℝ)..R, (A * Bu_inv u * Δ * Bu_inv u).trace.re) +
          t ^ 2 * (A.trace.re * (Δ * Δ).trace.re * (2 / bMin) * (1 / bMin)) := fun R hR => by
      have hint_L : IntervalIntegrable (fun u : ℝ => (A * (Btu_inv u - Bu_inv u)).trace.re) volume 0 R := by
        have hsplit : (fun u : ℝ => (A * (Btu_inv u - Bu_inv u)).trace.re) = fun u : ℝ =>
            (∑ j : I, ((hBtH.eigenvectorUnitary.1ᴴ * A * hBtH.eigenvectorUnitary.1) j j).re *
              (hBtH.eigenvalues j + u)⁻¹) -
            (∑ j : I, ((Uᴴ * A * U) j j).re * (μ j + u)⁻¹) := funext fun u => by
          rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
            trace_mul_matFunc_re _ A hBtH, trace_mul_matFunc_re _ A hBH]
        rw [hsplit]
        have h1 : IntervalIntegrable (fun u : ℝ => ∑ j : I,
            ((hBtH.eigenvectorUnitary.1ᴴ * A * hBtH.eigenvectorUnitary.1) j j).re *
              (hBtH.eigenvalues j + u)⁻¹) volume 0 R :=
          intervalIntegrable_finset_sum' Finset.univ fun j _ =>
            (continuousOn_const.mul (ContinuousOn.inv₀ (f := fun u : ℝ => hBtH.eigenvalues j + u)
              (continuousOn_const.add continuousOn_id) fun u hu => by
              rw [Set.uIcc_of_le hR] at hu; have h0 : 0 ≤ u := hu.1; show hBtH.eigenvalues j + u ≠ 0; linarith [hBt_pos.2 j])).intervalIntegrable
        have h2 : IntervalIntegrable (fun u : ℝ => ∑ j : I, ((Uᴴ * A * U) j j).re * (μ j + u)⁻¹) volume 0 R :=
          intervalIntegrable_finset_sum' Finset.univ fun j _ =>
            (continuousOn_const.mul (ContinuousOn.inv₀ (f := fun u : ℝ => μ j + u)
              (continuousOn_const.add continuousOn_id) fun u hu => by
              rw [Set.uIcc_of_le hR] at hu; have h0 : 0 ≤ u := hu.1; show μ j + u ≠ 0; linarith [hB.2 j])).intervalIntegrable
        exact h1.sub h2
      have hint_R1 : IntervalIntegrable (fun u : ℝ => t * (A * Bu_inv u * Δ * Bu_inv u).trace.re) volume 0 R := by
        have h1 : (fun u : ℝ => (A * Bu_inv u * Δ * Bu_inv u).trace.re) = fun u : ℝ =>
            ∑ j : I, ∑ k : I, ((hBH.eigenvalues j + u) * (hBH.eigenvalues k + u))⁻¹ *
              ((hBH.eigenvectorUnitary.1ᴴ * A * hBH.eigenvectorUnitary.1) j k *
               (hBH.eigenvectorUnitary.1ᴴ * Δ * hBH.eigenvectorUnitary.1) k j).re :=
          funext fun u => trace_resolvent_first_order_expand A Δ hBH u
        refine IntervalIntegrable.const_mul ?_ t
        rw [h1]
        exact intervalIntegrable_finset_sum' Finset.univ fun j _ =>
          intervalIntegrable_finset_sum' Finset.univ fun k _ =>
            ((ContinuousOn.inv₀ (f := fun u : ℝ => (hBH.eigenvalues j + u) * (hBH.eigenvalues k + u))
              ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id)) fun u hu => by
              rw [Set.uIcc_of_le hR] at hu; have h0 : 0 ≤ u := hu.1
              show (hBH.eigenvalues j + u) * (hBH.eigenvalues k + u) ≠ 0
              exact mul_ne_zero (by linarith [hB.2 j]) (by linarith [hB.2 k])).mul continuousOn_const).intervalIntegrable
      have hint_cap : IntervalIntegrable (fun u : ℝ => t ^ 2 * (A.trace.re * (Δ * Δ).trace.re *
          ((2 / bMin) * (bMin + u)⁻¹ ^ 2))) volume 0 R :=
        (ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const
          (ContinuousOn.mul continuousOn_const (ContinuousOn.pow
            (ContinuousOn.inv₀ (f := fun u : ℝ => bMin + u) (continuousOn_const.add continuousOn_id) fun u hu => by
              rw [Set.uIcc_of_le hR] at hu; have h0 : 0 ≤ u := hu.1; show bMin + u ≠ 0; linarith) 2)))).intervalIntegrable
      constructor
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hR hint_R1 hint_L fun u hu => ?_
        rw [hres_u u hu.1]
        linarith [mul_nonneg (sq_nonneg t) (herr_bounds u hu.1).1]
      · have hcap_int : (∫ u in (0 : ℝ)..R, (bMin + u)⁻¹ ^ 2) ≤ 1 / bMin := by
          have hd : ∀ u ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun x => -(bMin + x)⁻¹) ((bMin + u)⁻¹ ^ 2) u := fun u hu => by
            rw [Set.uIcc_of_le hR] at hu; have h0 : 0 ≤ u := hu.1
            have h1 := ((hasDerivAt_id u).const_add bMin).inv (show bMin + u ≠ 0 by linarith)
            exact h1.neg.congr_deriv (by rw [show bMin + id u = bMin + u from rfl, neg_div, neg_neg, one_div, inv_pow])
          have hc : ContinuousOn (fun u : ℝ => (bMin + u)⁻¹ ^ 2) (Set.uIcc (0 : ℝ) R) :=
            ContinuousOn.pow (ContinuousOn.inv₀ (f := fun u : ℝ => bMin + u) (continuousOn_const.add continuousOn_id) fun u hu => by
              rw [Set.uIcc_of_le hR] at hu; have h0 : 0 ≤ u := hu.1; show bMin + u ≠ 0; linarith) 2
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, add_zero]
          have hnn : 0 ≤ (bMin + R)⁻¹ := inv_nonneg.mpr (by linarith)
          rw [one_div]; linarith
        have hup_mono : (∫ u in (0 : ℝ)..R, (A * (Btu_inv u - Bu_inv u)).trace.re) ≤
            ∫ u in (0 : ℝ)..R, (t * (A * Bu_inv u * Δ * Bu_inv u).trace.re +
              t ^ 2 * (A.trace.re * (Δ * Δ).trace.re * ((2 / bMin) * (bMin + u)⁻¹ ^ 2))) := by
          refine intervalIntegral.integral_mono_on hR hint_L (hint_R1.add hint_cap) fun u hu => ?_
          rw [hres_u u hu.1]
          have hinv_le : (bMin / 2 + u)⁻¹ ≤ 2 / bMin := by
            rw [show 2 / bMin = (bMin / 2)⁻¹ by field_simp [hbMin_pos.ne']]
            exact inv_anti₀ (by linarith) (by linarith [hu.1])
          have herr_le := (herr_bounds u hu.1).2
          have h1 : (bMin / 2 + u)⁻¹ * (bMin + u)⁻¹ ^ 2 ≤ (2 / bMin) * (bMin + u)⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
          have h2 : A.trace.re * (Δ * Δ).trace.re * ((bMin / 2 + u)⁻¹ * (bMin + u)⁻¹ ^ 2) ≤
              A.trace.re * (Δ * Δ).trace.re * ((2 / bMin) * (bMin + u)⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hAtr_nn hΔ2_nn)
          linarith [mul_le_mul_of_nonneg_left (le_trans herr_le h2) (sq_nonneg t)]
        rw [intervalIntegral.integral_add hint_R1 hint_cap, intervalIntegral.integral_const_mul] at hup_mono
        have hcap_eval : (∫ u in (0 : ℝ)..R, t ^ 2 * (A.trace.re * (Δ * Δ).trace.re *
            ((2 / bMin) * (bMin + u)⁻¹ ^ 2))) =
            t ^ 2 * (A.trace.re * (Δ * Δ).trace.re * (2 / bMin)) * (∫ u in (0 : ℝ)..R, (bMin + u)⁻¹ ^ 2) := by
          have hrew : (fun u => t ^ 2 * (A.trace.re * (Δ * Δ).trace.re * ((2 / bMin) * (bMin + u)⁻¹ ^ 2))) =
              fun u => (t ^ 2 * (A.trace.re * (Δ * Δ).trace.re * (2 / bMin))) * (bMin + u)⁻¹ ^ 2 := by
            ext u; ring
          rw [hrew, intervalIntegral.integral_const_mul]
        rw [hcap_eval] at hup_mono
        have hmul := mul_le_mul_of_nonneg_left hcap_int (show 0 ≤ t ^ 2 * (A.trace.re * (Δ * Δ).trace.re * (2 / bMin)) by positivity)
        linarith
    have hlim_low : t * (A.trace.re - (logDerivOp A B * C).trace.re) ≤ Real.log 2 * (qRelEnt A Bt - qRelEnt A B) :=
      le_of_tendsto_of_tendsto (hRHS1_tend.const_mul t) hLHS_tend
        (eventually_atTop.mpr ⟨0, fun R hR => (hR_le R hR).1⟩)
    have hlim_high : Real.log 2 * (qRelEnt A Bt - qRelEnt A B) ≤
        t * (A.trace.re - (logDerivOp A B * C).trace.re) +
        t ^ 2 * (A.trace.re * (Δ * Δ).trace.re * (2 / bMin) * (1 / bMin)) :=
      le_of_tendsto_of_tendsto hLHS_tend ((hRHS1_tend.const_mul t).add tendsto_const_nhds)
        (eventually_atTop.mpr ⟨0, fun R hR => (hR_le R hR).2⟩)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    constructor
    · rw [sub_nonneg, div_le_div_iff₀ hlog2_pos ht0]; linarith
    · dsimp [K]
      rw [sub_le_iff_le_add, div_le_iff₀ ht0]
      have h1 : t * (t * (A.trace.re * (Δ * Δ).trace.re * (2 / bMin) * (1 / bMin) / Real.log 2) +
          (A.trace.re - (logDerivOp A B * C).trace.re) / Real.log 2) =
          (t * (A.trace.re - (logDerivOp A B * C).trace.re) +
           t ^ 2 * (A.trace.re * (Δ * Δ).trace.re * (2 / bMin) * (1 / bMin))) / Real.log 2 := by ring
      rw [mul_comm, h1, le_div_iff₀ hlog2_pos, mul_comm _ (Real.log 2)]
      exact hlim_high
  obtain ⟨K, hK_nn, hK⟩ := hbound
  have hzero : Tendsto (fun t : ℝ =>
      (qRelEnt A (((1 - t : ℝ) : ℂ) • B + (t : ℂ) • C) - qRelEnt A B) / t -
      (A.trace.re - (logDerivOp A B * C).trace.re) / Real.log 2) (𝓝[>] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ => t * K) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const K
      simpa using h
    refine squeeze_zero' (f := fun t => (qRelEnt A (((1 - t : ℝ) : ℂ) • B + (t : ℂ) • C) - qRelEnt A B) / t -
        (A.trace.re - (logDerivOp A B * C).trace.re) / Real.log 2)
      (g := fun t => t * K) ?_ ?_ ht0
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      exact (hK t ht.1 ht.2).1
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      exact (hK t ht.1 ht.2).2
  simpa using hzero.add_const ((A.trace.re - (logDerivOp A B * C).trace.re) / Real.log 2)

/-- First-order KKT optimality for a strictly positive separable minimizer `σ₂`:
`h_SEP(logDerivOp ω σ₂) ≤ 1`. -/
lemma hSEP_logDerivOp_le_one_of_minimizer {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty A] [Nonempty B]
    {ω σ₂ : Matrix (A × B) (A × B) ℂ} (hω : IsDensityMatrix ω)
    (hσ₂_SEP : σ₂ ∈ SEP A B) (hσ₂_pos : IsStrictlyPos σ₂)
    (hopt : qRelEnt ω σ₂ = relEntEntang ω) :
    hSEP (logDerivOp ω σ₂) ≤ 1 := by
  suffices htr_le : ∀ σ ∈ SEP A B, (logDerivOp ω σ₂ * σ).trace.re ≤ 1 by
    unfold hSEP
    refine csSup_le ?_ ?_
    · obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›
      let u : A → ℂ := Pi.single a₀ 1; let v : B → ℂ := Pi.single b₀ 1
      have hu : vecNormSq u = 1 := by
        simp only [vecNormSq, u]; rw [Finset.sum_eq_single a₀] <;> simp +contextual [Pi.single_eq_of_ne]
      have hv : vecNormSq v = 1 := by
        simp only [vecNormSq, v]; rw [Finset.sum_eq_single b₀] <;> simp +contextual [Pi.single_eq_of_ne]
      exact ⟨_, u, v, hu, hv, rfl⟩
    · rintro x ⟨u, v, hu, hv, rfl⟩
      have hprod_SEP : kron (outerProd u) (outerProd v) ∈ SEP A B :=
        ⟨outerProd_prodVec_mem_coneSEP u v, by rw [kron_trace, outerProd_trace, outerProd_trace, hu, hv]; simp⟩
      have h1 := htr_le _ hprod_SEP
      rwa [← outerProd_prodVec, trace_mul_outerProd] at h1
  intro σ hσ
  have hσ_psd := posSemidef_of_mem_coneSEP hσ.1
  have htend := qRelEnt_first_order_deriv hω.1 hσ₂_pos hσ_psd
  rw [hω.2, Complex.one_re] at htend
  have hnn : 0 ≤ (1 - (logDerivOp ω σ₂ * σ).trace.re) / Real.log 2 := by
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hσt_SEP : ((1 - t : ℝ) : ℂ) • σ₂ + (t : ℂ) • σ ∈ SEP A B := by
      refine ⟨add_mem_coneSEP (smul_mem_coneSEP hσ₂_SEP.1 (by linarith [ht.2]))
        (smul_mem_coneSEP hσ.1 ht.1.le), ?_⟩
      simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hσ₂_SEP.2, hσ.2, mul_one]
      push_cast; ring
    have hσt_pos : IsStrictlyPos (((1 - t : ℝ) : ℂ) • σ₂ + (t : ℂ) • σ) := by
      have h1 : IsStrictlyPos (((1 - t : ℝ) : ℂ) • σ₂) := by
        have h1mt : 0 < 1 - t := by linarith [ht.2]
        refine ⟨hσ₂_pos.1.smul (Complex.zero_le_real.mpr h1mt.le), fun j => ?_⟩
        have hH := (hσ₂_pos.1.smul (Complex.zero_le_real.mpr h1mt.le)).isHermitian
        let v : A × B → ℂ := fun i => hH.eigenvectorUnitary.1 i j
        have hv_norm : (star v ⬝ᵥ v).re = 1 := by
          have hc := congrFun (congrFun (eigenvectorUnitary_mul_left hH) j) j
          have h2 : star v ⬝ᵥ v = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dotProduct, v] using hc
          rw [h2, Complex.one_re]
        have hquad : hH.eigenvalues j = (1 - t) * (star v ⬝ᵥ σ₂.mulVec v).re := by
          have h1' : (((1 - t : ℝ) : ℂ) • σ₂).mulVec v = ((hH.eigenvalues j : ℝ) : ℂ) • v := eigenvec_mulVec hH j
          have h2 := congrArg (fun w => (star v ⬝ᵥ w).re) h1'
          simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hv_norm, mul_one] at h2
          exact h2.symm
        rw [hquad]
        have hσ₂H := hσ₂_pos.isHermitian
        let lmin := Finset.univ.inf' Finset.univ_nonempty hσ₂H.eigenvalues
        have hlmin : 0 < lmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ => hσ₂_pos.2 k
        have hge : lmin ≤ (star v ⬝ᵥ σ₂.mulVec v).re := by
          have hsub : (σ₂ - (lmin : ℂ) • 1).PosSemidef := by
            have h1' : σ₂ - (lmin : ℂ) • 1 =
                hσ₂H.eigenvectorUnitary.1 *
                  Matrix.diagonal (fun k => ((hσ₂H.eigenvalues k - lmin : ℝ) : ℂ)) *
                  hσ₂H.eigenvectorUnitary.1ᴴ := by
              have hUU' := mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hσ₂H)
              conv_lhs => rw [spectral_decomp_mat hσ₂H]
              have h1_eq : (lmin : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) =
                  hσ₂H.eigenvectorUnitary.1 * Matrix.diagonal (fun _ => (lmin : ℂ)) *
                  hσ₂H.eigenvectorUnitary.1ᴴ := by
                rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
              rw [h1_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
              congr 2; ext i' j'; by_cases hij : i' = j' <;> simp [hij]
            rw [h1']
            exact (Matrix.PosSemidef.diagonal fun k => Complex.zero_le_real.mpr
              (by linarith [Finset.inf'_le hσ₂H.eigenvalues (Finset.mem_univ k)])).mul_mul_conjTranspose_same _
          have h0 : 0 ≤ (star v ⬝ᵥ (σ₂ - (lmin : ℂ) • 1).mulVec v).re := by
            simpa [RCLike.re_to_complex] using hsub.re_dotProduct_nonneg v
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
            Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, hv_norm, mul_one] at h0
          linarith
        exact mul_pos h1mt (lt_of_lt_of_le hlmin hge)
      exact isStrictlyPos_add_posSemidef h1 (hσ_psd.smul (Complex.zero_le_real.mpr ht.1.le))
    have hle := relEntEntang_le_qRelEnt hω hσt_SEP (suppIncluded_of_isStrictlyPos ω hσt_pos)
    rw [← hopt] at hle
    exact div_nonneg (by linarith) ht.1.le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_nonneg_iff] at hnn
  rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩
  · linarith
  · linarith

/-- First-order convexity lower bound: for `A ≥ 0`, `B > 0`, `C ≥ 0` with `supp A ⊆ supp C`,
`(A.trace.re - (logDerivOp A B * C).trace.re) / Real.log 2 ≤ qRelEnt A C - qRelEnt A B`. -/
lemma qRelEnt_sub_ge_logDerivOp {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A B C : Matrix I I ℂ} (hA : A.PosSemidef) (hB : IsStrictlyPos B)
    (hC : C.PosSemidef) (hsupp : suppIncluded A C) :
    (A.trace.re - (logDerivOp A B * C).trace.re) / Real.log 2 ≤ qRelEnt A C - qRelEnt A B := by
  have htend := qRelEnt_first_order_deriv hA hB hC
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  -- By convexity of `qRelEnt`, `qRelEnt A ((1-t) B + t C) ≤ (1-t) qRelEnt A B + t qRelEnt A C`!
  have hA_split : A = ((1 - t : ℝ) : ℂ) • A + (t : ℂ) • A := by
    rw [← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
  have h1mt : 0 < 1 - t := by linarith [ht.2]
  have hadd := qRelEnt_add_le
    (hA.smul (show (0 : ℂ) ≤ ((1 - t : ℝ) : ℂ) from Complex.zero_le_real.mpr h1mt.le))
    (hA.smul (show (0 : ℂ) ≤ (t : ℂ) from Complex.zero_le_real.mpr ht.1.le))
    (hB.1.smul (show (0 : ℂ) ≤ ((1 - t : ℝ) : ℂ) from Complex.zero_le_real.mpr h1mt.le))
    (hC.smul (show (0 : ℂ) ≤ (t : ℂ) from Complex.zero_le_real.mpr ht.1.le))
    (fun v hv => by
      rw [Matrix.smul_mulVec] at hv ⊢
      rw [suppIncluded_of_isStrictlyPos A hB v ((smul_eq_zero.mp hv).resolve_left
        (Complex.ofReal_ne_zero.mpr h1mt.ne')), smul_zero])
    (fun v hv => by
      rw [Matrix.smul_mulVec] at hv ⊢
      rw [hsupp v ((smul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr ht.1.ne')), smul_zero])
  rw [← hA_split, qRelEnt_smul_both hA hB.1 (suppIncluded_of_isStrictlyPos A hB) h1mt,
      qRelEnt_smul_both hA hC hsupp ht.1] at hadd
  rw [div_le_iff₀ ht.1]
  linarith

/-! ### Part 5: Basis-independence of `logDerivOp` and Corollary 3 (`cor:private-add`) -/

set_option maxHeartbeats 400000 in
/-- Basis-independence of `logDerivOp`: for ANY unitary `W` diagonalizing `B = W diag(d) Wᴴ`,
`logDerivOp A B = W * (invLogMean(d_j, d_k) * (Wᴴ A W)_{j,k}) * Wᴴ`. -/
lemma logDerivOp_eq_of_unitary_diag {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) {B W : Matrix I I ℂ} {d : I → ℝ}
    (hB : B.IsHermitian) (hW : Wᴴ * W = 1)
    (hdiag : B = W * Matrix.diagonal (fun i => (d i : ℂ)) * Wᴴ) :
    logDerivOp A B =
      W * (Matrix.of fun j k => (invLogMean (d j) (d k) : ℂ) * (Wᴴ * A * W) j k) * Wᴴ := by
  let U : Matrix I I ℂ := hB.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hB
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU'U
  have hWW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  let μ := hB.eigenvalues
  let V : Matrix I I ℂ := Uᴴ * W
  have hV'V : Vᴴ * V = 1 := by
    dsimp [V]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Wᴴ * U * (Uᴴ * W) = Wᴴ * (U * Uᴴ) * W := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU', Matrix.mul_one, hW]
  have hVV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV'V
  -- `diag(μ) * V = V * diag(d)`, so `V i j = 0` whenever `μ i ≠ d j`!
  have hV_zero : ∀ i j : I, μ i ≠ d j → V i j = 0 := fun i j hne => by
    have hinter : Matrix.diagonal (fun k => (μ k : ℂ)) * V = V * Matrix.diagonal (fun k => (d k : ℂ)) := by
      have hsp := spectral_decomp_mat hB
      calc Matrix.diagonal (fun k => (μ k : ℂ)) * V
          = Uᴴ * (U * Matrix.diagonal (fun k => (μ k : ℂ)) * Uᴴ) * W := by
            dsimp [V]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
        _ = Uᴴ * B * W := by rw [← hsp]
        _ = Uᴴ * (W * Matrix.diagonal (fun k => (d k : ℂ)) * Wᴴ) * W := by rw [hdiag]
        _ = V * Matrix.diagonal (fun k => (d k : ℂ)) := by
            dsimp [V]; simp only [Matrix.mul_assoc, hW, Matrix.mul_one]
    have hij := congrFun (congrFun hinter i) j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hij
    have hsub : ((μ i - d j : ℝ) : ℂ) * V i j = 0 := by
      push_cast; linear_combination hij
    exact (mul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
  -- Conjugate both sides by `Uᴴ · U`!
  unfold logDerivOp; rw [dif_pos hB]
  suffices hinner : (Matrix.of fun i l => (invLogMean (μ i) (μ l) : ℂ) * (Uᴴ * A * U) i l) =
      V * (Matrix.of fun j k => (invLogMean (d j) (d k) : ℂ) * (Wᴴ * A * W) j k) * Vᴴ by
    calc U * (Matrix.of fun i l => (invLogMean (μ i) (μ l) : ℂ) * (Uᴴ * A * U) i l) * Uᴴ
        = U * (V * (Matrix.of fun j k => (invLogMean (d j) (d k) : ℂ) * (Wᴴ * A * W) j k) * Vᴴ) * Uᴴ := by
          rw [hinner]
      _ = (U * V) * (Matrix.of fun j k => (invLogMean (d j) (d k) : ℂ) * (Wᴴ * A * W) j k) * (U * V)ᴴ := by
          rw [Matrix.conjTranspose_mul U V]
          simp only [Matrix.mul_assoc]
      _ = W * (Matrix.of fun j k => (invLogMean (d j) (d k) : ℂ) * (Wᴴ * A * W) j k) * Wᴴ := by
          have hUV : U * V = W := by dsimp [V]; rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
          rw [hUV]
  let M : Matrix I I ℂ := Wᴴ * A * W
  let M' : Matrix I I ℂ := Uᴴ * A * U
  change (Matrix.of fun i l => (invLogMean (μ i) (μ l) : ℂ) * M' i l) =
      V * (Matrix.of fun j k => (invLogMean (d j) (d k) : ℂ) * M j k) * Vᴴ
  ext i l
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
  have hterm : ∀ k : I,
      (∑ j : I, V i j * ((invLogMean (d j) (d k) : ℂ) * M j k)) * star (V l k) =
      (invLogMean (μ i) (μ l) : ℂ) * ((∑ j : I, V i j * M j k) * star (V l k)) := fun k => by
    by_cases hlk : μ l = d k
    · rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : μ i = d j
      · rw [hij, hlk]; ring
      · rw [hV_zero i j hij]; ring
    · rw [hV_zero l k hlk, star_zero, mul_zero, mul_zero, mul_zero]
  symm
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum]
  congr 1
  have hY : V * M * Vᴴ = M' := by
    have hUV : U * V = W := by dsimp [V]; rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
    have hVW' : V * Wᴴ = Uᴴ := by dsimp [V]; rw [Matrix.mul_assoc, hWW', Matrix.mul_one]
    have hWV' : W * Vᴴ = U := by
      dsimp [V]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, hWW', Matrix.one_mul]
    calc V * M * Vᴴ = (V * Wᴴ) * A * (W * Vᴴ) := by dsimp [M]; simp only [Matrix.mul_assoc]
      _ = M' := by rw [hVW', hWV']
  have hil := congrFun (congrFun hY i) l
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hil

/-- Helper: `tensorBipartite` of two unitary matrices is unitary. -/
private lemma tensorBipartite_unitary {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    {U₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {U₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    (tensorBipartite U₁ U₂)ᴴ * tensorBipartite U₁ U₂ = 1 := by
  have hconj : (tensorBipartite U₁ U₂)ᴴ = tensorBipartite U₁ᴴ U₂ᴴ := by
    ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
    simp [Matrix.conjTranspose_apply, tensorBipartite, star_mul']
  rw [hconj]
  have hmul : tensorBipartite U₁ᴴ U₂ᴴ * tensorBipartite U₁ U₂ = tensorBipartite (U₁ᴴ * U₁) (U₂ᴴ * U₂) := by
    ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
    simp only [Matrix.mul_apply, tensorBipartite, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ => by ring
  rw [hmul, hU₁, hU₂]
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
  simp only [tensorBipartite, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a₁ = c₁ <;> by_cases h2 : a₂ = c₂ <;> by_cases h3 : b₁ = e₁ <;> by_cases h4 : b₂ = e₂ <;>
    simp [h1, h2, h3, h4]

private lemma tensorBipartite_mul_pa {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    (X₁ Y₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (X₂ Y₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    tensorBipartite X₁ X₂ * tensorBipartite Y₁ Y₂ = tensorBipartite (X₁ * Y₁) (X₂ * Y₂) := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
  simp only [Matrix.mul_apply, tensorBipartite, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ => by ring

private lemma tensorBipartite_isHermitian {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    {M₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {M₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) :
    (tensorBipartite M₁ M₂).IsHermitian := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
  simp only [Matrix.conjTranspose_apply, tensorBipartite, Matrix.of_apply, star_mul']
  have h1' := congrFun (congrFun h₁.eq (a₁, b₁)) (c₁, e₁)
  have h2' := congrFun (congrFun h₂.eq (a₂, b₂)) (c₂, e₂)
  simp only [Matrix.conjTranspose_apply] at h1' h2'
  rw [h1', h2']

private lemma PrivateState.privTest_eq_twist {K : ℕ} {A₁ B₁ : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    (γ : PrivateState K A₁ B₁) :
    γ.privTest = stdTwistUnitary γ.U_shield * tensorBipartite (maxEntProj K) 1 *
      (stdTwistUnitary γ.U_shield)ᴴ := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr γ.hK
  unfold PrivateState.privTest stdPrivacyTest
  dsimp only
  have houter : outerProd (fun p : Fin K × Fin K =>
      ∑ i : Fin K, if p = (id i, id i) then (Real.sqrt (1 / (K : ℝ)) : ℂ) else 0) = maxEntProj K := by
    ext ⟨a₁, b₁⟩ ⟨c₁, e₁⟩
    simp only [outerProd, maxEntProj, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Prod.mk.injEq, id_eq]
    by_cases h : a₁ = b₁ ∧ c₁ = e₁
    · rcases h with ⟨rfl, rfl⟩
      have h1 : (∑ i : Fin K, if a₁ = i ∧ a₁ = i then (Real.sqrt (1 / (K : ℝ)) : ℂ) else 0) =
          (Real.sqrt (1 / (K : ℝ)) : ℂ) := by
        rw [Finset.sum_eq_single a₁] <;> simp +contextual [Ne.symm]
      have h2 : (∑ i : Fin K, if c₁ = i ∧ c₁ = i then (Real.sqrt (1 / (K : ℝ)) : ℂ) else 0) =
          (Real.sqrt (1 / (K : ℝ)) : ℂ) := by
        rw [Finset.sum_eq_single c₁] <;> simp +contextual [Ne.symm]
      rw [h1, h2]
      have hsq : (Real.sqrt (1 / (K : ℝ)) : ℂ) * star (Real.sqrt (1 / (K : ℝ)) : ℂ) =
          ((1 / (K : ℝ) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (div_pos one_pos hK_pos).le]
      rw [hsq]; simp
    · have h0 : (∑ i : Fin K, if a₁ = i ∧ b₁ = i then (Real.sqrt (1 / (K : ℝ)) : ℂ) else 0) *
          star (∑ i : Fin K, if c₁ = i ∧ e₁ = i then (Real.sqrt (1 / (K : ℝ)) : ℂ) else 0) = 0 := by
        by_cases hab : a₁ = b₁
        · have hce : c₁ ≠ e₁ := fun hce => h ⟨hab, hce⟩
          have h2 : (∑ i : Fin K, if c₁ = i ∧ e₁ = i then (Real.sqrt (1 / (K : ℝ)) : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              by_cases hc : c₁ = i
              · subst hc; simp [hce.symm]
              · simp [hc]
          rw [h2, star_zero, mul_zero]
        · have h1 : (∑ i : Fin K, if a₁ = i ∧ b₁ = i then (Real.sqrt (1 / (K : ℝ)) : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              by_cases ha : a₁ = i
              · subst ha; simp [Ne.symm hab]
              · simp [ha]
          rw [h1, zero_mul]
      rw [h0]; simp [h]
  rw [houter]

set_option maxHeartbeats 400000 in
private lemma matLog_mul_proj_of_comm {I : Type*} [Fintype I] [DecidableEq I]
    {M P : Matrix I I ℂ} (hM : M.PosSemidef) (hPH : P.IsHermitian) (hP2 : P * P = P)
    (hcomm : M * P = P * M) :
    matLog M * P = matLog (M * P) := by
  have hMP_psd : (M * P).PosSemidef := by
    have h1 : M * P = P * M * Pᴴ := by rw [hPH.eq, ← hcomm, Matrix.mul_assoc, hP2]
    rw [h1]; exact hM.mul_mul_conjTranspose_same _
  have hMH := hM.isHermitian
  have hMPH := hMP_psd.isHermitian
  have hspecM := spectral_decomp_mat hMH
  have hspecMP := spectral_decomp_mat hMPH
  have hU'U := eigenvectorUnitary_mul_left hMH
  have hV'V := eigenvectorUnitary_mul_left hMPH
  rw [matLog_eq_of_isHermitian hMH, matLog_eq_of_isHermitian hMPH]
  generalize (hMH.eigenvectorUnitary : Matrix I I ℂ) = U at hspecM hU'U ⊢
  generalize (hMPH.eigenvectorUnitary : Matrix I I ℂ) = V at hspecMP hV'V ⊢
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU'U
  have hVV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV'V
  have hinter1 : Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * (Vᴴ * P * U) =
      (Vᴴ * P * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) := by
    calc Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * (Vᴴ * P * U)
        = Vᴴ * (V * Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * Vᴴ) * P * U := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hV'V, Matrix.one_mul]
      _ = Vᴴ * (M * P) * P * U := by rw [← hspecMP]
      _ = Vᴴ * P * M * U := by
          calc Vᴴ * (M * P) * P * U = Vᴴ * M * (P * P) * U := by simp only [Matrix.mul_assoc]
            _ = Vᴴ * (M * P) * U := by rw [hP2]; simp only [Matrix.mul_assoc]
            _ = Vᴴ * P * M * U := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * P * (U * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * Uᴴ) * U := by
          rw [← hspecM]
      _ = (Vᴴ * P * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) := by
          calc _ = (Vᴴ * P * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU'U, Matrix.mul_one]
  have hf1 := diagonal_intertwine_map (fun y => if 0 < y then log2 y else 0)
    hMPH.eigenvalues hMH.eigenvalues (Vᴴ * P * U) hinter1
  have hinter2 : Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * (Vᴴ * (1 - P)) =
      (Vᴴ * (1 - P)) * Matrix.diagonal (fun _ : I => ((0 : ℝ) : ℂ)) := by
    have h0 : (M * P) * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, hP2, sub_self]
    calc Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * (Vᴴ * (1 - P))
        = Vᴴ * (V * Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * Vᴴ) * (1 - P) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hV'V, Matrix.one_mul]
      _ = Vᴴ * ((M * P) * (1 - P)) := by rw [← hspecMP, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero]
      _ = _ := by simp
  have hf2 := diagonal_intertwine_map (fun y => if 0 < y then log2 y else 0)
    hMPH.eigenvalues (fun _ => 0) (Vᴴ * (1 - P)) hinter2
  have hlog_Q : V * Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) *
      Vᴴ * P = V * Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) * Vᴴ := by
    have hkill : V * Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) *
        Vᴴ * (1 - P) = 0 := by
      calc _ = V * (Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) *
            (Vᴴ * (1 - P))) := by simp only [Matrix.mul_assoc]
        _ = V * ((Vᴴ * (1 - P)) * Matrix.diagonal (fun _ => ((if 0 < (0 : ℝ) then log2 0 else 0 : ℝ) : ℂ))) := by rw [hf2]
        _ = 0 := by simp
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hkill; exact hkill.symm
  have hinter_c : Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * (Uᴴ * P * U) =
      (Uᴴ * P * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) := by
    calc Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * (Uᴴ * P * U)
        = Uᴴ * (U * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * Uᴴ) * P * U := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
      _ = Uᴴ * (M * P) * U := by rw [← hspecM]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (P * M) * U := by rw [hcomm]
      _ = Uᴴ * P * (U * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * Uᴴ) * U := by
          rw [← hspecM]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * P * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) := by
          calc _ = (Uᴴ * P * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU'U, Matrix.mul_one]
  have hfc := diagonal_intertwine_map (fun y => if 0 < y then log2 y else 0)
    hMH.eigenvalues hMH.eigenvalues (Uᴴ * P * U) hinter_c
  have hcomm_log : U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ * P =
      P * (U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ) := by
    symm
    calc P * (U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ)
        = U * ((Uᴴ * P * U) * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hUU', Matrix.one_mul]
      _ = U * (Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * (Uᴴ * P * U)) * Uᴴ := by
          rw [← hfc]
      _ = _ := by
          calc _ = U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ * P * (U * Uᴴ) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hUU', Matrix.mul_one]
  rw [← hlog_Q, hcomm_log]
  calc P * (U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ)
      = V * (Vᴴ * P * U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V Vᴴ, hVV', Matrix.one_mul]
    _ = V * (Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) * (Vᴴ * P * U)) * Uᴴ := by
        rw [← hf1]
    _ = V * Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) * Vᴴ * P := by
        calc _ = V * Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) * Vᴴ * P * (U * Uᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU', Matrix.mul_one]

set_option maxHeartbeats 3000000 in
/-- Full-rank core of Corollary 3: when `γ.τ_s > 0`, `γ.keyDephase ∈ SEP`, and `ω > 0`,
`E_R(γ.state ⊗ ω) = log₂ K + E_R(ω)`. -/
theorem private_state_additivity_full_rank {K : ℕ} {A₁ B₁ A₂ B₂ : Type}
    [Fintype A₁] [DecidableEq A₁] [Nonempty A₁]
    [Fintype B₁] [DecidableEq B₁] [Nonempty B₁]
    [Fintype A₂] [DecidableEq A₂] [Nonempty A₂]
    [Fintype B₂] [DecidableEq B₂] [Nonempty B₂]
    (γ : PrivateState K A₁ B₁) (hτ_pos : IsStrictlyPos γ.τ_s)
    (hZ_SEP : γ.keyDephase ∈ SEP (Fin K × A₁) (Fin K × B₁))
    {ω : Matrix (A₂ × B₂) (A₂ × B₂) ℂ} (hω : IsDensityMatrix ω) (hω_pos : IsStrictlyPos ω) :
    relEntEntang (tensorBipartite γ.state ω) = log2 (K : ℝ) + relEntEntang ω := by
  haveI : Nonempty (Fin K) := ⟨⟨0, γ.hK⟩⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr γ.hK
  have hγ_dm := γ.state_isDensityMatrix
  have hγ_ω_dm : IsDensityMatrix (tensorBipartite γ.state ω) :=
    ⟨tensorBipartite_posSemidef hγ_dm.1 hω.1, by rw [tensorBipartite_trace, hγ_dm.2, hω.2, mul_one]⟩
  -- Key-diagonal projector `Pi₀ = ∑_i |ii⟩⟨ii| ⊗ I_{A₁B₁}`
  let P₀ : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ :=
    Matrix.of fun p q => if p = q ∧ p.1 = p.2 then 1 else 0
  let Pi₀ : Matrix ((Fin K × A₁) × (Fin K × B₁)) ((Fin K × A₁) × (Fin K × B₁)) ℂ :=
    tensorBipartite P₀ 1
  let Q : Matrix (((Fin K × A₁) × A₂) × ((Fin K × B₁) × B₂)) (((Fin K × A₁) × A₂) × ((Fin K × B₁) × B₂)) ℂ :=
    tensorBipartite Pi₀ 1
  let Qperp : Matrix (((Fin K × A₁) × A₂) × ((Fin K × B₁) × B₂)) (((Fin K × A₁) × A₂) × ((Fin K × B₁) × B₂)) ℂ :=
    1 - Q
  -- Step 1: `D(γ.state ‖ γ.keyDephase) = log₂ K` (hence `E_R(γ.state) ≤ log₂ K`, giving the upper bound!)
  have hZ_psd : γ.keyDephase.PosSemidef := posSemidef_of_mem_coneSEP hZ_SEP.1
  have hΔ_eq : (((1 / (K : ℝ) : ℝ) : ℂ) • ∑ i : Fin K, outerProd (prodVec (Pi.single i 1) (Pi.single i 1))) =
      ((1 / (K : ℝ) : ℝ) : ℂ) • P₀ := by
    congr 1; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sum_apply, outerProd, prodVec, P₀, Matrix.of_apply]
    by_cases h : (a₁, b₁) = (a₂, b₂) ∧ a₁ = b₁
    · rcases h with ⟨heq, hab⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; subst hab
      rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single a₁]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : a₁ = i
      · subst h1
        by_cases h2 : b₁ = a₁
        · by_cases h3 : a₂ = a₁
          · have h4 : b₂ ≠ a₁ := fun hb => h ⟨Prod.ext h3.symm (h2.trans hb.symm), h2.symm⟩
            simp [Pi.single_eq_of_ne h4]
          · simp [Pi.single_eq_of_ne h3]
        · simp [Pi.single_eq_of_ne h2]
      · simp [Pi.single_eq_of_ne h1]
  have hsupp_γZ : suppIncluded γ.state γ.keyDephase := by
    rw [γ.keyDephase_eq_twist, hΔ_eq]
    unfold PrivateState.state
    have hU := stdTwistUnitary_unitary γ.U_shield γ.hU
    intro v hv
    -- `U_twist† v` is in the kernel of `((1/K) • P₀) ⊗ τ_s`
    let w := (stdTwistUnitary γ.U_shield)ᴴ.mulVec v
    have hw : (tensorBipartite (((1 / (K : ℝ) : ℝ) : ℂ) • P₀) γ.τ_s).mulVec w = 0 := by
      have h1 := congrArg (fun x => (stdTwistUnitary γ.U_shield)ᴴ.mulVec x) hv
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
        ← Matrix.mulVec_mulVec] at h1
      exact h1
    -- For every `(i, a', i, b')`, `w ((i, a'), (i, b')) = 0` because `τ_s > 0`!
    have hw_diag : ∀ (i : Fin K) (a' : A₁) (b' : B₁), w ((i, a'), (i, b')) = 0 := by
      intro i
      let wi : A₁ × B₁ → ℂ := fun p => w ((i, p.1), (i, p.2))
      have hτwi : γ.τ_s.mulVec wi = 0 := by
        ext ⟨a', b'⟩
        have h0 := congrFun hw ((i, a'), (i, b'))
        simp only [Matrix.mulVec, dotProduct, tensorBipartite, Matrix.of_apply, Matrix.smul_apply,
          P₀, smul_eq_mul, Pi.zero_apply, Fintype.sum_prod_type] at h0
        rw [Finset.sum_eq_single i] at h0
        · rw [Finset.sum_comm] at h0
          rw [Finset.sum_eq_single i] at h0
          · simp only [and_self, ↓reduceIte, mul_one] at h0
            have hfac : (∑ x : A₁, ∑ y : B₁, ((1 / (K : ℝ) : ℝ) : ℂ) * γ.τ_s (a', b') (x, y) * w ((i, x), (i, y))) =
                ((1 / (K : ℝ) : ℝ) : ℂ) * (∑ x : A₁, ∑ y : B₁, γ.τ_s (a', b') (x, y) * w ((i, x), (i, y))) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
            rw [hfac, mul_eq_zero] at h0
            have hsum0 := h0.resolve_left (Complex.ofReal_ne_zero.mpr (div_pos one_pos hK_pos).ne')
            simpa [Matrix.mulVec, dotProduct, wi, Fintype.sum_prod_type] using hsum0
          · intro b _ hb; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro a _ ha; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hwi0 : wi = 0 := by
        have hq0 : (star wi ⬝ᵥ γ.τ_s.mulVec wi).re = 0 := by rw [hτwi, dotProduct_zero, Complex.zero_re]
        exact posSemidef_mulVec_eq_zero_of_quad_eq_zero hτ_pos.1 hq0 |> fun h => by
          -- Actually `τ_s > 0` implies `ker τ_s = 0`!
          have hτH := hτ_pos.isHermitian
          have hker : ∀ u, γ.τ_s.mulVec u = 0 → u = 0 := fun u hu => by
            have h1 := suppIncluded_of_isStrictlyPos (1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) hτ_pos u hu
            rwa [Matrix.one_mulVec] at h1
          exact hker wi hτwi
      intro a' b'; exact congrFun hwi0 (a', b')
    have hmw : (tensorBipartite (maxEntProj K) γ.τ_s).mulVec w = 0 := by
      ext ⟨⟨a₁, a'⟩, ⟨b₁, b'⟩⟩
      simp only [Matrix.mulVec, dotProduct, tensorBipartite, maxEntProj, Matrix.of_apply,
        Pi.zero_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' _ =>
        Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => ?_
      by_cases hxy : x = y
      · subst hxy; rw [hw_diag x x' y', mul_zero]
      · simp [hxy]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (stdTwistUnitary γ.U_shield).mulVec ((tensorBipartite (maxEntProj K) γ.τ_s).mulVec w) = 0
    rw [hmw, Matrix.mulVec_zero]
  have hD_γZ : qRelEnt γ.state γ.keyDephase = log2 (K : ℝ) := by
    rw [γ.keyDephase_eq_twist, hΔ_eq]
    unfold PrivateState.state
    have hU := stdTwistUnitary_unitary γ.U_shield γ.hU
    have hcore1 : (tensorBipartite (maxEntProj K) γ.τ_s).PosSemidef :=
      tensorBipartite_posSemidef (maxEntProj_posSemidef K γ.hK) γ.hτ.1
    have hP₀_psd : P₀.PosSemidef := by
      have h1 : P₀ = Matrix.diagonal (fun p : Fin K × Fin K => if p.1 = p.2 then (1 : ℂ) else 0) := by
        ext p q; by_cases h : p = q <;> simp [P₀, h]
      rw [h1]; exact Matrix.PosSemidef.diagonal fun p => by split_ifs <;> norm_num
    have hcore2 : (tensorBipartite (((1 / (K : ℝ) : ℝ) : ℂ) • P₀) γ.τ_s).PosSemidef :=
      tensorBipartite_posSemidef (hP₀_psd.smul (Complex.zero_le_real.mpr (div_pos one_pos hK_pos).le)) γ.hτ.1
    have hsupp_core : suppIncluded (maxEntProj K) (((1 / (K : ℝ) : ℝ) : ℂ) • P₀) := by
      intro v hv
      ext ⟨a, b⟩
      simp only [Matrix.mulVec, dotProduct, maxEntProj, Matrix.of_apply, Pi.zero_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hxy : x = y
      · subst hxy
        have hx0 := congrFun hv (x, x)
        simp only [Matrix.smul_mulVec, Matrix.mulVec, dotProduct, P₀, Matrix.of_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Fintype.sum_prod_type] at hx0
        rw [Finset.sum_eq_single x] at hx0
        · rw [Finset.sum_eq_single x] at hx0
          · simp only [Matrix.smul_apply, P₀, Matrix.of_apply, and_self, ↓reduceIte, smul_eq_mul, mul_one, mul_eq_zero] at hx0
            rw [hx0.resolve_left (Complex.ofReal_ne_zero.mpr (div_pos one_pos hK_pos).ne'), mul_zero]
          · intro y _ hy; simp [Ne.symm hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x' _ hx'; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hxy]
    rw [qRelEnt_unitary_conj hU hcore1 hcore2
      (tensorBipartite_suppIncluded (maxEntProj_posSemidef K γ.hK)
        (hP₀_psd.smul (Complex.zero_le_real.mpr (div_pos one_pos hK_pos).le)) hsupp_core
        γ.hτ.1 γ.hτ.1 (fun _ h => h))]
    rw [qRelEnt_tensorBipartite ⟨maxEntProj_posSemidef K γ.hK, maxEntProj_trace K γ.hK⟩
      (hP₀_psd.smul (Complex.zero_le_real.mpr (div_pos one_pos hK_pos).le)) hsupp_core
      γ.hτ γ.hτ.1 (fun _ h => h)]
    have hDτ : qRelEnt γ.τ_s γ.τ_s = 0 := by
      rw [qRelEnt_eq_trace_log γ.hτ.1 γ.hτ.1 (fun _ h => h), sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    rw [hDτ, add_zero]
    -- `qRelEnt (maxEntProj K) ((1/K) • P₀) = log₂ K`!
    rw [qRelEnt_smul_right (maxEntProj_posSemidef K γ.hK) hP₀_psd
      (fun v hv => hsupp_core v (by rw [Matrix.smul_mulVec, hv, smul_zero])) (div_pos one_pos hK_pos),
      maxEntProj_trace K γ.hK, Complex.one_re, one_mul]
    have hD_P₀ : qRelEnt (maxEntProj K) P₀ = 0 := by
      rw [qRelEnt_eq_trace_log (maxEntProj_posSemidef K γ.hK) hP₀_psd
        (fun v hv => hsupp_core v (by rw [Matrix.smul_mulVec, hv, smul_zero]))]
      have hlogP₀ : matLog P₀ = 0 := by
        have hH := hP₀_psd.isHermitian
        have h1 : P₀ = Matrix.diagonal (fun p : Fin K × Fin K => if p.1 = p.2 then (1 : ℂ) else 0) := by
          ext p q; by_cases h : p = q <;> simp [P₀, h]
        have hsq : P₀ * P₀ = P₀ := by
          rw [h1, Matrix.diagonal_mul_diagonal]; congr 1; ext p; split_ifs <;> simp
        -- Every eigenvalue of `P₀` is `0` or `1`, so `if 0 < λ then log2 λ else 0 = 0`!
        rw [matLog_eq_of_isHermitian hH]
        have hdiag0 : Matrix.diagonal (fun j => ((if 0 < hH.eigenvalues j then log2 (hH.eigenvalues j) else 0 : ℝ) : ℂ)) = 0 := by
          ext i j; by_cases hij : i = j
          · subst hij
            have heig : hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
              have hv := eigenvec_mulVec hH i
              have h2 := congrArg (fun M => M.mulVec (fun k => hH.eigenvectorUnitary.1 k i)) hsq
              rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul] at h2
              have hnorm := eigenvec_norm_one hH i
              have hnz : (fun k => hH.eigenvectorUnitary.1 k i) ≠ 0 := by
                intro h0; rw [h0] at hnorm; simp at hnorm
              obtain ⟨k, hk⟩ := Function.ne_iff.mp hnz
              have hk' := congrFun h2 k
              simp only [Pi.smul_apply, smul_eq_mul] at hk'
              have hc : ((hH.eigenvalues i : ℝ) : ℂ) * ((hH.eigenvalues i : ℝ) : ℂ) = ((hH.eigenvalues i : ℝ) : ℂ) := by
                have := mul_right_cancel₀ hk hk'; exact this
              have hr : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by exact_mod_cast hc
              rcases mul_eq_zero.mp (show hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 by linarith) with h0 | h1'
              · left; exact h0
              · right; linarith
            rcases heig with he | he <;> simp [he, log2]
          · simp [hij]
        rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
      have hlogPhi : matLog (maxEntProj K) = 0 := by
        have hH := (maxEntProj_posSemidef K γ.hK).isHermitian
        have hsq : maxEntProj K * maxEntProj K = maxEntProj K := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          simp only [Matrix.mul_apply, maxEntProj, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
          by_cases h : a₁ = b₁ ∧ a₂ = b₂
          · rcases h with ⟨rfl, rfl⟩
            have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr γ.hK.ne'
            have hinner : ∀ x : Fin K, (∑ y : Fin K, (((1 / (K : ℝ) : ℝ) : ℂ) * if a₁ = a₁ ∧ x = y then 1 else 0) *
                (((1 / (K : ℝ) : ℝ) : ℂ) * if x = y ∧ a₂ = a₂ then 1 else 0)) =
                ((1 / (K : ℝ) : ℝ) : ℂ) * ((1 / (K : ℝ) : ℝ) : ℂ) := fun x => by
              rw [Finset.sum_eq_single x] <;> simp +contextual [eq_comm]
            rw [Finset.sum_congr rfl fun x _ => hinner x]
            simp only [and_self, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
            field_simp [hK_ne]
          · rw [if_neg h, mul_zero]
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
            by_cases h1 : a₁ = b₁
            · have h2 : a₂ ≠ b₂ := fun h2 => h ⟨h1, h2⟩
              simp [h2]
            · simp [h1]
        rw [matLog_eq_of_isHermitian hH]
        have hdiag0 : Matrix.diagonal (fun j => ((if 0 < hH.eigenvalues j then log2 (hH.eigenvalues j) else 0 : ℝ) : ℂ)) = 0 := by
          ext i j; by_cases hij : i = j
          · subst hij
            have heig : hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
              have hv := eigenvec_mulVec hH i
              have h2 := congrArg (fun M => M.mulVec (fun k => hH.eigenvectorUnitary.1 k i)) hsq
              rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul] at h2
              have hnorm := eigenvec_norm_one hH i
              have hnz : (fun k => hH.eigenvectorUnitary.1 k i) ≠ 0 := by
                intro h0; rw [h0] at hnorm; simp at hnorm
              obtain ⟨k, hk⟩ := Function.ne_iff.mp hnz
              have hk' := congrFun h2 k
              simp only [Pi.smul_apply, smul_eq_mul] at hk'
              have hc : ((hH.eigenvalues i : ℝ) : ℂ) * ((hH.eigenvalues i : ℝ) : ℂ) = ((hH.eigenvalues i : ℝ) : ℂ) :=
                mul_right_cancel₀ hk hk'
              have hr : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by exact_mod_cast hc
              rcases mul_eq_zero.mp (show hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 by linarith) with h0 | h1'
              · left; exact h0
              · right; linarith
            rcases heig with he | he <;> simp [he, log2]
          · simp [hij]
        rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
      rw [hlogP₀, hlogPhi, sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    rw [hD_P₀, zero_sub]
    unfold log2; rw [one_div, Real.log_inv]; ring
  -- Upper bound: `E_R(γ ⊗ ω) ≤ E_R(γ) + E_R(ω) ≤ log₂ K + E_R(ω)`!
  have hup : relEntEntang (tensorBipartite γ.state ω) ≤ log2 (K : ℝ) + relEntEntang ω := by
    have hEγ : relEntEntang γ.state ≤ log2 (K : ℝ) := by
      rw [← hD_γZ]; exact relEntEntang_le_qRelEnt hγ_dm hZ_SEP hsupp_γZ
    linarith [relEntEntang_subadd hγ_dm hω]
  apply le_antisymm hup
  -- Step 2: Lower bound via strictly positive minimizer `σ₂ ∈ SEP A₂ B₂` of `ω`!
  obtain ⟨σ₂, hσ₂_SEP, hσ₂_pos, hσ₂_opt⟩ := exists_sep_minimizer_of_strictlyPos hω hω_pos
  have hG₂_psd : (logDerivOp ω σ₂).PosSemidef := logDerivOp_posSemidef hω.1 hσ₂_pos
  have hG₂_hSEP : hSEP (logDerivOp ω σ₂) ≤ 1 := hSEP_logDerivOp_le_one_of_minimizer hω hσ₂_SEP hσ₂_pos hσ₂_opt
  -- Define `Ξ₀ := γ.keyDephase ⊗ σ₂` and `Ξ₀' := Ξ₀ + Qperp > 0`!
  let Ξ₀ := tensorBipartite γ.keyDephase σ₂
  let Ξ₀' := Ξ₀ + Qperp
  -- Properties of `Q` and `Qperp`: Hermitian orthogonal projectors fixing `γ.state ⊗ ω` and `Ξ₀`!
  have hQ_herm : Q.IsHermitian := by
    have hP₀H : P₀.IsHermitian := by
      ext p q; simp only [Matrix.conjTranspose_apply, P₀, Matrix.of_apply]
      by_cases h : p = q ∧ p.1 = p.2
      · rcases h with ⟨rfl, hp⟩; simp [hp]
      · have h' : ¬(q = p ∧ q.1 = q.2) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h1 ▸ h2⟩
        simp [h, h']
    exact tensorBipartite_isHermitian (tensorBipartite_isHermitian hP₀H Matrix.isHermitian_one) Matrix.isHermitian_one
  have hQ_idem : Q * Q = Q := by
    dsimp [Q, Pi₀]
    rw [tensorBipartite_mul_pa, tensorBipartite_mul_pa, Matrix.one_mul, Matrix.one_mul]
    congr 2; ext p q
    simp only [Matrix.mul_apply, P₀, Matrix.of_apply]
    by_cases h : p = q ∧ p.1 = p.2
    · rcases h with ⟨rfl, hp⟩; rw [if_pos ⟨rfl, hp⟩, Finset.sum_eq_single p]
      · simp [hp]
      · intro r _ hr; simp [Ne.symm hr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg h]; refine Finset.sum_eq_zero fun r _ => ?_
      by_cases h1 : p = r
      · subst h1; by_cases h2 : p.1 = p.2
        · have h3 : p ≠ q := fun hpq => h ⟨hpq, h2⟩
          simp [h3]
        · simp [h2]
      · simp [h1]
  have hQp_herm : Qperp.IsHermitian := Matrix.isHermitian_one.sub hQ_herm
  have hQp_idem : Qperp * Qperp = Qperp := by
    dsimp [Qperp]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hQ_idem]; abel
  have hQQp : Q * Qperp = 0 := by dsimp [Qperp]; rw [Matrix.mul_sub, Matrix.mul_one, hQ_idem, sub_self]
  have hQpQ : Qperp * Q = 0 := by dsimp [Qperp]; rw [Matrix.sub_mul, Matrix.one_mul, hQ_idem, sub_self]
  have hQ_fix_ρ : Q * tensorBipartite γ.state ω * Q = tensorBipartite γ.state ω := by
    have hleft : Q * tensorBipartite γ.state ω = tensorBipartite γ.state ω := by
      dsimp [Q]; rw [tensorBipartite_mul_pa, Matrix.one_mul]
      congr 1; unfold PrivateState.state
      -- `Pi₀` commutes with `stdTwistUnitary` and `Pi₀ * (maxEntProj K ⊗ τ_s) = maxEntProj K ⊗ τ_s`!
      have hcomm : Pi₀ * stdTwistUnitary γ.U_shield = stdTwistUnitary γ.U_shield * Pi₀ := by
        ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨c₁, c₁'⟩, ⟨e₁, e₁'⟩⟩
        simp only [Matrix.mul_apply, Pi₀, P₀, tensorBipartite, stdTwistUnitary, Matrix.of_apply,
          Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single a₁']
          · rw [Finset.sum_eq_single b₁]
            · rw [Finset.sum_eq_single b₁']
              · rw [Finset.sum_eq_single c₁]
                · rw [Finset.sum_eq_single c₁']
                  · rw [Finset.sum_eq_single e₁]
                    · rw [Finset.sum_eq_single e₁']
                      · by_cases h1 : a₁ = c₁ ∧ b₁ = e₁
                        · rcases h1 with ⟨rfl, rfl⟩; simp
                        · simp [h1]
                      · intro y' _ hy'; simp [hy']
                      · intro hm; exact absurd (Finset.mem_univ _) hm
                    · intro y _ hy; refine Finset.sum_eq_zero fun _ _ => by simp [hy]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · intro x' _ hx'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx']
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                    Finset.sum_eq_zero fun _ _ => by simp [hx]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro y' _ hy'; simp [Ne.symm hy']
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro y _ hy; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x' _ hx'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc (stdTwistUnitary γ.U_shield)]
      congr 2; dsimp [Pi₀]; rw [tensorBipartite_mul_pa, Matrix.one_mul]
      congr 1; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.mul_apply, P₀, maxEntProj, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · by_cases h : a₁ = b₁ <;> simp [h]
        · intro y _ hy; simp [Ne.symm hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hright : tensorBipartite γ.state ω * Q = tensorBipartite γ.state ω := by
      have h1 := congrArg Matrix.conjTranspose hleft
      simpa [Matrix.conjTranspose_mul, hQ_herm.eq, hγ_ω_dm.1.isHermitian.eq] using h1
    rw [hleft, hright]
  have hQp_kill_ρ : Qperp * tensorBipartite γ.state ω * Qperp = 0 := by
    have h1 : Qperp * tensorBipartite γ.state ω = 0 := by
      calc Qperp * tensorBipartite γ.state ω
          = Qperp * (Q * tensorBipartite γ.state ω * Q) := by rw [hQ_fix_ρ]
        _ = (Qperp * Q) * tensorBipartite γ.state ω * Q := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQpQ, Matrix.zero_mul, Matrix.zero_mul]
    rw [h1, Matrix.zero_mul]
  -- Explicit unitary diagonalization `W` of `Ξ₀' = Ξ₀ + Qperp`!
  -- `W := tensorBipartite (stdTwistUnitary γ.U_shield * tensorBipartite 1 Vs) U₂`
  have hτH := hτ_pos.isHermitian
  have hσ₂H := hσ₂_pos.isHermitian
  let Vs : Matrix (A₁ × B₁) (A₁ × B₁) ℂ := hτH.eigenvectorUnitary
  let U₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ := hσ₂H.eigenvectorUnitary
  let W₁ : Matrix ((Fin K × A₁) × (Fin K × B₁)) ((Fin K × A₁) × (Fin K × B₁)) ℂ :=
    stdTwistUnitary γ.U_shield * tensorBipartite 1 Vs
  let W : Matrix (((Fin K × A₁) × A₂) × ((Fin K × B₁) × B₂)) (((Fin K × A₁) × A₂) × ((Fin K × B₁) × B₂)) ℂ :=
    tensorBipartite W₁ U₂
  have hW₁_unit : W₁ᴴ * W₁ = 1 := by
    dsimp [W₁]; rw [Matrix.conjTranspose_mul]
    calc (tensorBipartite 1 Vs)ᴴ * (stdTwistUnitary γ.U_shield)ᴴ * (stdTwistUnitary γ.U_shield * tensorBipartite 1 Vs)
        = (tensorBipartite 1 Vs)ᴴ * ((stdTwistUnitary γ.U_shield)ᴴ * stdTwistUnitary γ.U_shield) * tensorBipartite 1 Vs := by
          simp only [Matrix.mul_assoc]
      _ = (tensorBipartite 1 Vs)ᴴ * tensorBipartite 1 Vs := by
          rw [stdTwistUnitary_unitary γ.U_shield γ.hU, Matrix.mul_one]
      _ = 1 := tensorBipartite_unitary (by simp) (eigenvectorUnitary_mul_left hτH)
  have hW_unit : Wᴴ * W = 1 := tensorBipartite_unitary hW₁_unit (eigenvectorUnitary_mul_left hσ₂H)
  -- Eigenvalues of `Ξ₀'` in basis `W`:
  -- `(hτH.eigenvalues (a', b') / K) * hσ₂H.eigenvalues (a₂, b₂)` when `i = j`, and `1` when `i ≠ j`!
  let dEig : (((Fin K × A₁) × A₂) × ((Fin K × B₁) × B₂)) → ℝ := fun p =>
    if p.1.1.1 = p.2.1.1 then
      (hτH.eigenvalues (p.1.1.2, p.2.1.2) / (K : ℝ)) * hσ₂H.eigenvalues (p.1.2, p.2.2)
    else 1
  have hdEig_pos : ∀ p, 0 < dEig p := fun p => by
    dsimp [dEig]; split_ifs
    · exact mul_pos (div_pos (hτ_pos.2 _) hK_pos) (hσ₂_pos.2 _)
    · exact one_pos
  have hΞ₀'_diag : Ξ₀' = W * Matrix.diagonal (fun p => (dEig p : ℂ)) * Wᴴ := by
    have hWW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW_unit
    -- Show `Wᴴ * Ξ₀' * W = Matrix.diagonal (fun p => (dEig p : ℂ))`!
    suffices h : Wᴴ * Ξ₀' * W = Matrix.diagonal (fun p => (dEig p : ℂ)) by
      calc Ξ₀' = (W * Wᴴ) * Ξ₀' * (W * Wᴴ) := by rw [hWW', Matrix.one_mul, Matrix.mul_one]
        _ = W * (Wᴴ * Ξ₀' * W) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun p => (dEig p : ℂ)) * Wᴴ := by rw [h]
    have hW_conj : Wᴴ = tensorBipartite W₁ᴴ U₂ᴴ := by
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
      simp [W, Matrix.conjTranspose_apply, tensorBipartite, star_mul']
    have hW₁_Z : W₁ᴴ * γ.keyDephase * W₁ =
        tensorBipartite (((1 / (K : ℝ) : ℝ) : ℂ) • P₀)
          (Matrix.diagonal (fun q => (hτH.eigenvalues q : ℂ))) := by
      rw [γ.keyDephase_eq_twist, hΔ_eq]
      dsimp only [W₁]; rw [Matrix.conjTranspose_mul]
      have hU := stdTwistUnitary_unitary γ.U_shield γ.hU
      have hmid : (tensorBipartite (1 : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) Vs)ᴴ *
          (stdTwistUnitary γ.U_shield)ᴴ *
          (stdTwistUnitary γ.U_shield * tensorBipartite (((1 / (K : ℝ) : ℝ) : ℂ) • P₀) γ.τ_s *
            (stdTwistUnitary γ.U_shield)ᴴ) * (stdTwistUnitary γ.U_shield * tensorBipartite 1 Vs) =
          (tensorBipartite 1 Vs)ᴴ * tensorBipartite (((1 / (K : ℝ) : ℝ) : ℂ) • P₀) γ.τ_s * tensorBipartite 1 Vs := by
        calc _ = (tensorBipartite 1 Vs)ᴴ * ((stdTwistUnitary γ.U_shield)ᴴ * stdTwistUnitary γ.U_shield) *
              tensorBipartite (((1 / (K : ℝ) : ℝ) : ℂ) • P₀) γ.τ_s *
              ((stdTwistUnitary γ.U_shield)ᴴ * stdTwistUnitary γ.U_shield) * tensorBipartite 1 Vs := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_one]
      rw [hmid]
      have hc : (tensorBipartite (1 : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) Vs)ᴴ = tensorBipartite 1 Vsᴴ := by
        ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨c₁, c₁'⟩, ⟨e₁, e₁'⟩⟩
        by_cases h1 : a₁ = c₁ <;> by_cases h2 : b₁ = e₁ <;>
          simp [Matrix.conjTranspose_apply, tensorBipartite, Matrix.one_apply, star_mul', h1, h2, eq_comm]
      rw [hc, tensorBipartite_mul_pa, tensorBipartite_mul_pa, Matrix.one_mul, Matrix.mul_one]
      congr 1
      calc Vsᴴ * γ.τ_s * Vs
          = Vsᴴ * (Vs * Matrix.diagonal (fun q => (hτH.eigenvalues q : ℂ)) * Vsᴴ) * Vs := by
            rw [← spectral_decomp_mat hτH]
        _ = (Vsᴴ * Vs) * Matrix.diagonal (fun q => (hτH.eigenvalues q : ℂ)) * (Vsᴴ * Vs) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun q => (hτH.eigenvalues q : ℂ)) := by
            rw [eigenvectorUnitary_mul_left hτH, Matrix.one_mul, Matrix.mul_one]
    have hU₂_σ₂ : U₂ᴴ * σ₂ * U₂ = Matrix.diagonal (fun q => (hσ₂H.eigenvalues q : ℂ)) := by
      calc U₂ᴴ * σ₂ * U₂
          = U₂ᴴ * (U₂ * Matrix.diagonal (fun q => (hσ₂H.eigenvalues q : ℂ)) * U₂ᴴ) * U₂ := by
            rw [← spectral_decomp_mat hσ₂H]
        _ = (U₂ᴴ * U₂) * Matrix.diagonal (fun q => (hσ₂H.eigenvalues q : ℂ)) * (U₂ᴴ * U₂) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun q => (hσ₂H.eigenvalues q : ℂ)) := by
            rw [eigenvectorUnitary_mul_left hσ₂H, Matrix.one_mul, Matrix.mul_one]
    have hW₁_Pi₀ : W₁ᴴ * Pi₀ * W₁ = Pi₀ := by
      dsimp [W₁]; rw [Matrix.conjTranspose_mul]
      have hcomm : Pi₀ * stdTwistUnitary γ.U_shield = stdTwistUnitary γ.U_shield * Pi₀ := by
        ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨c₁, c₁'⟩, ⟨e₁, e₁'⟩⟩
        simp only [Matrix.mul_apply, Pi₀, P₀, tensorBipartite, stdTwistUnitary, Matrix.of_apply,
          Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single a₁']
          · rw [Finset.sum_eq_single b₁]
            · rw [Finset.sum_eq_single b₁']
              · rw [Finset.sum_eq_single c₁]
                · rw [Finset.sum_eq_single c₁']
                  · rw [Finset.sum_eq_single e₁]
                    · rw [Finset.sum_eq_single e₁']
                      · by_cases h1 : a₁ = c₁ ∧ b₁ = e₁
                        · rcases h1 with ⟨rfl, rfl⟩; simp
                        · simp [h1]
                      · intro y' _ hy'; simp [hy']
                      · intro hm; exact absurd (Finset.mem_univ _) hm
                    · intro y _ hy; refine Finset.sum_eq_zero fun _ _ => by simp [hy]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · intro x' _ hx'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx']
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                    Finset.sum_eq_zero fun _ _ => by simp [hx]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro y' _ hy'; simp [Ne.symm hy']
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro y _ hy; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x' _ hx'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      calc (tensorBipartite 1 Vs)ᴴ * (stdTwistUnitary γ.U_shield)ᴴ * Pi₀ * (stdTwistUnitary γ.U_shield * tensorBipartite 1 Vs)
          = (tensorBipartite 1 Vs)ᴴ * ((stdTwistUnitary γ.U_shield)ᴴ * stdTwistUnitary γ.U_shield) * Pi₀ * tensorBipartite 1 Vs := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Pi₀, hcomm]; simp only [Matrix.mul_assoc]
        _ = (tensorBipartite 1 Vs)ᴴ * Pi₀ * tensorBipartite 1 Vs := by
            rw [stdTwistUnitary_unitary γ.U_shield γ.hU, Matrix.mul_one]
        _ = Pi₀ := by
            have hc : (tensorBipartite (1 : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) Vs)ᴴ = tensorBipartite 1 Vsᴴ := by
              ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨c₁, c₁'⟩, ⟨e₁, e₁'⟩⟩
              by_cases h1 : a₁ = c₁ <;> by_cases h2 : b₁ = e₁ <;>
                simp [Matrix.conjTranspose_apply, tensorBipartite, Matrix.one_apply, star_mul', h1, h2, eq_comm]
            dsimp [Pi₀]; rw [hc, tensorBipartite_mul_pa, tensorBipartite_mul_pa, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_one, eigenvectorUnitary_mul_left hτH]
    dsimp [Ξ₀', Ξ₀, Qperp]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hW_unit]
    rw [hW_conj, tensorBipartite_mul_pa, tensorBipartite_mul_pa, hW₁_Z, hU₂_σ₂]
    have hWQ : tensorBipartite W₁ᴴ U₂ᴴ * Q * tensorBipartite W₁ U₂ = Q := by
      dsimp [Q]; rw [tensorBipartite_mul_pa, tensorBipartite_mul_pa, hW₁_Pi₀, Matrix.mul_one,
        eigenvectorUnitary_mul_left hσ₂H]
    rw [hWQ]
    ext ⟨⟨⟨a₁, a₁'⟩, a₂⟩, ⟨⟨b₁, b₁'⟩, b₂⟩⟩ ⟨⟨⟨c₁, c₁'⟩, c₂⟩, ⟨⟨e₁, e₁'⟩, e₂⟩⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
      tensorBipartite, Q, Pi₀, P₀, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, dEig, Prod.mk.injEq]
    by_cases heq : ((a₁ = c₁ ∧ a₁' = c₁') ∧ a₂ = c₂) ∧ (b₁ = e₁ ∧ b₁' = e₁') ∧ b₂ = e₂
    · rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩
      by_cases hab : a₁ = b₁
      · subst hab; simp only [and_self, ↓reduceIte, mul_one, sub_self, add_zero, one_div]
        push_cast; ring
      · simp [hab]
    · simp only [heq, ↓reduceIte]
      have hnot : ¬(((a₁ = c₁ ∧ b₁ = e₁) ∧ a₁ = b₁) ∧ (a₁' = c₁' ∧ b₁' = e₁') ∧ (a₂ = c₂ ∧ b₂ = e₂)) := by tauto
      by_cases h1 : (a₁ = c₁ ∧ b₁ = e₁) ∧ a₁ = b₁
      · by_cases h2 : a₁' = c₁' ∧ b₁' = e₁'
        · have h3 : ¬(a₂ = c₂ ∧ b₂ = e₂) := fun h3 => hnot ⟨h1, h2, h3⟩
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
  have hΞ₀'_pos : IsStrictlyPos Ξ₀' := by
    have hpsd : Ξ₀'.PosSemidef := by
      rw [hΞ₀'_diag]
      exact (Matrix.PosSemidef.diagonal fun p => Complex.zero_le_real.mpr (hdEig_pos p).le).mul_mul_conjTranspose_same W
    refine ⟨hpsd, fun j => ?_⟩
    have hH := hpsd.isHermitian
    let v := fun i => hH.eigenvectorUnitary.1 i j
    have hv_norm : (star v ⬝ᵥ v).re = 1 := by
      have hc := congrFun (congrFun (eigenvectorUnitary_mul_left hH) j) j
      have h2 : star v ⬝ᵥ v = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dotProduct, v] using hc
      rw [h2, Complex.one_re]
    have hquad : hH.eigenvalues j = (star v ⬝ᵥ Ξ₀'.mulVec v).re := by
      have h1' : Ξ₀'.mulVec v = ((hH.eigenvalues j : ℝ) : ℂ) • v := eigenvec_mulVec hH j
      have h2 := congrArg (fun w => (star v ⬝ᵥ w).re) h1'
      simp only [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hv_norm, mul_one] at h2
      exact h2.symm
    rw [hquad, hΞ₀'_diag]
    let lmin := Finset.univ.inf' Finset.univ_nonempty dEig
    have hlmin_pos : 0 < lmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ => hdEig_pos p
    have hge : (W * Matrix.diagonal (fun p => (dEig p : ℂ)) * Wᴴ - (lmin : ℂ) • 1).PosSemidef := by
      have h1 : W * Matrix.diagonal (fun p => (dEig p : ℂ)) * Wᴴ - (lmin : ℂ) • 1 =
          W * Matrix.diagonal (fun p => ((dEig p - lmin : ℝ) : ℂ)) * Wᴴ := by
        have h1_eq : (lmin : ℂ) • (1 : Matrix _ _ ℂ) = W * Matrix.diagonal (fun _ => (lmin : ℂ)) * Wᴴ := by
          rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
            mul_eq_one_comm.mp hW_unit]
        rw [h1_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext p q; by_cases hpq : p = q <;> simp [hpq]
      rw [h1]
      exact (Matrix.PosSemidef.diagonal fun p => Complex.zero_le_real.mpr
        (by linarith [Finset.inf'_le dEig (Finset.mem_univ p)])).mul_mul_conjTranspose_same W
    have h0 : 0 ≤ (star v ⬝ᵥ (W * Matrix.diagonal (fun p => (dEig p : ℂ)) * Wᴴ - (lmin : ℂ) • 1).mulVec v).re := by
      simpa [RCLike.re_to_complex] using hge.re_dotProduct_nonneg v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, hv_norm, mul_one] at h0
    linarith
  -- Step 3: Exact algebraic product formula:
  -- `logDerivOp (γ.state ⊗ ω) Ξ₀' = tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂)`!
  have hlogDeriv_prod : logDerivOp (tensorBipartite γ.state ω) Ξ₀' =
      tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) := by
    rw [logDerivOp_eq_of_unitary_diag _ hΞ₀'_pos.isHermitian hW_unit hΞ₀'_diag]
    -- Compute `Wᴴ * (γ.state ⊗ ω) * W = tensorBipartite (tensorBipartite (maxEntProj K) diag(r_ℓ)) (U₂ᴴ ω U₂)`
    have hW_conj : Wᴴ = tensorBipartite W₁ᴴ U₂ᴴ := by
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
      simp [W, Matrix.conjTranspose_apply, tensorBipartite, star_mul']
    have hW₁_γ : W₁ᴴ * γ.state * W₁ =
        tensorBipartite (maxEntProj K) (Matrix.diagonal (fun q => (hτH.eigenvalues q : ℂ))) := by
      unfold PrivateState.state; dsimp [W₁]; rw [Matrix.conjTranspose_mul]
      have hU := stdTwistUnitary_unitary γ.U_shield γ.hU
      have hmid : (tensorBipartite 1 Vs)ᴴ * (stdTwistUnitary γ.U_shield)ᴴ *
          (stdTwistUnitary γ.U_shield * tensorBipartite (maxEntProj K) γ.τ_s *
            (stdTwistUnitary γ.U_shield)ᴴ) * (stdTwistUnitary γ.U_shield * tensorBipartite 1 Vs) =
          (tensorBipartite 1 Vs)ᴴ * tensorBipartite (maxEntProj K) γ.τ_s * tensorBipartite 1 Vs := by
        calc _ = (tensorBipartite 1 Vs)ᴴ * ((stdTwistUnitary γ.U_shield)ᴴ * stdTwistUnitary γ.U_shield) *
              tensorBipartite (maxEntProj K) γ.τ_s *
              ((stdTwistUnitary γ.U_shield)ᴴ * stdTwistUnitary γ.U_shield) * tensorBipartite 1 Vs := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_one]
      rw [hmid]
      have hc : (tensorBipartite (1 : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) Vs)ᴴ = tensorBipartite 1 Vsᴴ := by
        ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨c₁, c₁'⟩, ⟨e₁, e₁'⟩⟩
        by_cases h1 : a₁ = c₁ <;> by_cases h2 : b₁ = e₁ <;>
          simp [Matrix.conjTranspose_apply, tensorBipartite, Matrix.one_apply, star_mul', h1, h2, eq_comm]
      rw [hc, tensorBipartite_mul_pa, tensorBipartite_mul_pa, Matrix.one_mul, Matrix.mul_one]
      congr 1
      calc Vsᴴ * γ.τ_s * Vs
          = Vsᴴ * (Vs * Matrix.diagonal (fun q => (hτH.eigenvalues q : ℂ)) * Vsᴴ) * Vs := by
            rw [← spectral_decomp_mat hτH]
        _ = (Vsᴴ * Vs) * Matrix.diagonal (fun q => (hτH.eigenvalues q : ℂ)) * (Vsᴴ * Vs) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun q => (hτH.eigenvalues q : ℂ)) := by
            rw [eigenvectorUnitary_mul_left hτH, Matrix.one_mul, Matrix.mul_one]
    have hW_ρω : Wᴴ * tensorBipartite γ.state ω * W =
        tensorBipartite (tensorBipartite (maxEntProj K) (Matrix.diagonal (fun q => (hτH.eigenvalues q : ℂ))))
          (U₂ᴴ * ω * U₂) := by
      rw [hW_conj, tensorBipartite_mul_pa, tensorBipartite_mul_pa, hW₁_γ]
    rw [hW_ρω]
    -- Show the inner matrix equals `tensorBipartite (tensorBipartite ((K : ℂ) • maxEntProj K) 1) (invLogMean ⊙ (U₂ᴴ ω U₂))`!
    have hinner : (Matrix.of fun j k => (invLogMean (dEig j) (dEig k) : ℂ) *
        tensorBipartite (tensorBipartite (maxEntProj K) (Matrix.diagonal (fun q => (hτH.eigenvalues q : ℂ))))
          (U₂ᴴ * ω * U₂) j k) =
        tensorBipartite (tensorBipartite ((K : ℂ) • maxEntProj K) (1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ))
          (Matrix.of fun j k => (invLogMean (hσ₂H.eigenvalues j) (hσ₂H.eigenvalues k) : ℂ) * (U₂ᴴ * ω * U₂) j k) := by
      ext ⟨⟨⟨a₁, a₁'⟩, a₂⟩, ⟨⟨b₁, b₁'⟩, b₂⟩⟩ ⟨⟨⟨c₁, c₁'⟩, c₂⟩, ⟨⟨e₁, e₁'⟩, e₂⟩⟩
      simp only [Matrix.of_apply, tensorBipartite, maxEntProj, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, dEig, Prod.mk.injEq]
      by_cases h1 : a₁ = b₁ ∧ c₁ = e₁
      · rcases h1 with ⟨rfl, rfl⟩
        by_cases h2 : a₁' = c₁' ∧ b₁' = e₁'
        · rcases h2 with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, mul_one]
          have hsc := invLogMean_pos_scale (div_pos (hτ_pos.2 (a₁', b₁')) hK_pos)
            (hσ₂_pos.2 (a₂, b₂)) (hσ₂_pos.2 (c₂, e₂))
          rw [hsc]
          have hr_ne : (hτH.eigenvalues (a₁', b₁') : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hτ_pos.2 _).ne'
          have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr γ.hK.ne'
          push_cast; field_simp [hr_ne, hK_ne]
        · simp [h2]
      · have hnot : ¬(a₁ = b₁ ∧ c₁ = e₁) := h1
        simp [hnot]
    rw [hinner, hW_conj, tensorBipartite_mul_pa, tensorBipartite_mul_pa]
    refine congrArg₂ tensorBipartite ?_ ?_
    · -- `W₁ * ((K • maxEntProj K) ⊗ 1) * W₁ᴴ = K • γ.privTest`!
      dsimp [W₁]; rw [Matrix.conjTranspose_mul]
      have hVs_id : tensorBipartite 1 Vs * tensorBipartite ((K : ℂ) • maxEntProj K) (1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) *
          (tensorBipartite 1 Vs)ᴴ = tensorBipartite ((K : ℂ) • maxEntProj K) 1 := by
        have hc : (tensorBipartite (1 : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) Vs)ᴴ = tensorBipartite 1 Vsᴴ := by
          ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨c₁, c₁'⟩, ⟨e₁, e₁'⟩⟩
          by_cases h1 : a₁ = c₁ <;> by_cases h2 : b₁ = e₁ <;>
            simp [Matrix.conjTranspose_apply, tensorBipartite, Matrix.one_apply, star_mul', h1, h2, eq_comm]
        rw [hc, tensorBipartite_mul_pa, tensorBipartite_mul_pa, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_one, mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hτH)]
      calc stdTwistUnitary γ.U_shield * tensorBipartite 1 Vs *
            tensorBipartite ((K : ℂ) • maxEntProj K) 1 *
            ((tensorBipartite 1 Vs)ᴴ * (stdTwistUnitary γ.U_shield)ᴴ)
          = stdTwistUnitary γ.U_shield *
              (tensorBipartite 1 Vs * tensorBipartite ((K : ℂ) • maxEntProj K) 1 * (tensorBipartite 1 Vs)ᴴ) *
              (stdTwistUnitary γ.U_shield)ᴴ := by simp only [Matrix.mul_assoc]
        _ = stdTwistUnitary γ.U_shield * tensorBipartite ((K : ℂ) • maxEntProj K) 1 * (stdTwistUnitary γ.U_shield)ᴴ := by
            rw [hVs_id]
        _ = (K : ℂ) • γ.privTest := by
            rw [γ.privTest_eq_twist, show tensorBipartite ((K : ℂ) • maxEntProj K) (1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) =
              (K : ℂ) • tensorBipartite (maxEntProj K) 1 by
              ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨c₁, c₁'⟩, ⟨e₁, e₁'⟩⟩; simp [tensorBipartite]; ring,
              Matrix.mul_smul, Matrix.smul_mul]
    · unfold logDerivOp; rw [dif_pos hσ₂H]
  -- Step 4: Now for ANY `Ξ ∈ SEP`, pinch with `{Q, Qperp}`, add `Qperp`, and apply `qRelEnt_sub_ge_logDerivOp` + Theorem 4!
  refine le_relEntEntang_of_forall fun Ξ hΞ hsupp_Ξ => ?_
  have hΞ_psd : Ξ.PosSemidef := posSemidef_of_mem_coneSEP hΞ.1
  let Ξ_pinch := Q * Ξ * Q + Qperp * Ξ * Qperp
  let Ξ₁' := Q * Ξ * Q + Qperp
  -- Pinching DPI: `D(γ ⊗ ω ‖ Ξ) ≥ D(γ ⊗ ω ‖ Ξ_pinch)`
  have hpinch_le : qRelEnt (tensorBipartite γ.state ω) Ξ_pinch ≤ qRelEnt (tensorBipartite γ.state ω) Ξ := by
    have h := qRelEnt_pinching_le (m := 2) (by norm_num)
      (fun i : Fin 2 => if i = 0 then Q else Qperp)
      (fun i => by fin_cases i <;> simp [hQ_herm, hQp_herm])
      (fun i => by fin_cases i <;> simp [hQ_idem, hQp_idem])
      (by rw [Fin.sum_univ_two]; simp [Qperp])
      hγ_ω_dm.1 hΞ_psd hsupp_Ξ
    simp only [Fin.sum_univ_two, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      hQ_fix_ρ, hQp_kill_ρ, add_zero] at h
    exact h
  -- On the `Qperp` block, `γ ⊗ ω` vanishes, so `D(γ ⊗ ω ‖ Ξ_pinch) = D(γ ⊗ ω ‖ Ξ₁')`!
  -- And similarly `D(γ ⊗ ω ‖ Ξ₀') = D(γ ⊗ ω ‖ Ξ₀) = log₂ K + E_R(ω)`!
  have hblk_eq : ∀ (Y : Matrix _ _ ℂ), Y.PosSemidef → Q * Y = Y → Y * Q = Y →
      suppIncluded (tensorBipartite γ.state ω) Y →
      ∀ (Z : Matrix _ _ ℂ), Z.PosSemidef → Qperp * Z = Z → Z * Qperp = Z →
      qRelEnt (tensorBipartite γ.state ω) (Y + Z) = qRelEnt (tensorBipartite γ.state ω) Y := by
    intro Y hY hQY hYQ hsuppY Z hZ hQpZ hZQp
    -- `Y` and `Z` have orthogonal ranges (`Y * Z = 0`, `Z * Y = 0`), so `matLog (Y + Z) = matLog Y + matLog Z`
    -- and `(γ ⊗ ω) * matLog Z = 0`!
    have hYZ0 : Y * Z = 0 := by
      calc Y * Z = (Y * Q) * (Qperp * Z) := by rw [hYQ, hQpZ]
        _ = Y * (Q * Qperp) * Z := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQQp, Matrix.mul_zero, Matrix.zero_mul]
    have hZY0 : Z * Y = 0 := by
      calc Z * Y = (Z * Qperp) * (Q * Y) := by rw [hZQp, hQY]
        _ = Z * (Qperp * Q) * Y := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQpQ, Matrix.mul_zero, Matrix.zero_mul]
    have hsupp_YZ : suppIncluded (tensorBipartite γ.state ω) (Y + Z) := fun v hv => by
      have hq0 : (star v ⬝ᵥ (Y + Z).mulVec v).re = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re] at hq0
      have hY0 : 0 ≤ (star v ⬝ᵥ Y.mulVec v).re := by simpa [RCLike.re_to_complex] using hY.re_dotProduct_nonneg v
      have hZ0 : 0 ≤ (star v ⬝ᵥ Z.mulVec v).re := by simpa [RCLike.re_to_complex] using hZ.re_dotProduct_nonneg v
      have hYv : Y.mulVec v = 0 := posSemidef_mulVec_eq_zero_of_quad_eq_zero hY (by linarith)
      exact hsuppY v hYv
    have hlog_add : matLog (Y + Z) = matLog Y + matLog Z := by
      -- Since `Q` commutes with `Y + Z`, `(Y + Z) * Q = Y` and `(Y + Z) * Qperp = Z`!
      have hcommQ : (Y + Z) * Q = Q * (Y + Z) := by
        rw [Matrix.add_mul, Matrix.mul_add, hYQ, hQY]
        have hZQ : Z * Q = 0 := by calc Z * Q = Z * Qperp * Q := by rw [hZQp]
          _ = Z * (Qperp * Q) := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [hQpQ, Matrix.mul_zero]
        have hQZ : Q * Z = 0 := by calc Q * Z = Q * (Qperp * Z) := by rw [hQpZ]
          _ = (Q * Qperp) * Z := by rw [← Matrix.mul_assoc]
          _ = 0 := by rw [hQQp, Matrix.zero_mul]
        rw [hZQ, hQZ]
      have hcommQp : (Y + Z) * Qperp = Qperp * (Y + Z) := by
        dsimp [Qperp]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hcommQ]
      have h1 : matLog (Y + Z) * Q = matLog Y := by
        have hZQ : Z * Q = 0 := by calc Z * Q = Z * Qperp * Q := by rw [hZQp]
          _ = Z * (Qperp * Q) := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [hQpQ, Matrix.mul_zero]
        have h := matLog_mul_proj_of_comm (hY.add hZ) hQ_herm hQ_idem hcommQ
        rwa [Matrix.add_mul, hYQ, hZQ, add_zero] at h
      have h2 : matLog (Y + Z) * Qperp = matLog Z := by
        have hYQp : Y * Qperp = 0 := by calc Y * Qperp = Y * Q * Qperp := by rw [hYQ]
          _ = Y * (Q * Qperp) := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [hQQp, Matrix.mul_zero]
        have h := matLog_mul_proj_of_comm (hY.add hZ) hQp_herm hQp_idem hcommQp
        rwa [Matrix.add_mul, hYQp, hZQp, zero_add] at h
      calc matLog (Y + Z) = matLog (Y + Z) * (Q + Qperp) := by dsimp [Qperp]; rw [add_sub_cancel, Matrix.mul_one]
        _ = matLog (Y + Z) * Q + matLog (Y + Z) * Qperp := Matrix.mul_add _ _ _
        _ = matLog Y + matLog Z := by rw [h1, h2]
    have hkillZ : tensorBipartite γ.state ω * matLog Z = 0 := by
      have hcommQ : Z * Q = Q * Z := by
        have h1 : Z * Q = 0 := by calc Z * Q = Z * Qperp * Q := by rw [hZQp]
          _ = Z * (Qperp * Q) := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [hQpQ, Matrix.mul_zero]
        have h2 : Q * Z = 0 := by calc Q * Z = Q * (Qperp * Z) := by rw [hQpZ]
          _ = (Q * Qperp) * Z := by rw [← Matrix.mul_assoc]
          _ = 0 := by rw [hQQp, Matrix.zero_mul]
        rw [h1, h2]
      have h1 : matLog Z * Q = 0 := by
        have hZQ : Z * Q = 0 := by calc Z * Q = Z * Qperp * Q := by rw [hZQp]
          _ = Z * (Qperp * Q) := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [hQpQ, Matrix.mul_zero]
        have h := matLog_mul_proj_of_comm hZ hQ_herm hQ_idem hcommQ
        rw [hZQ] at h
        have hlog0 : matLog (0 : Matrix (((Fin K × A₁) × A₂) × ((Fin K × B₁) × B₂))
            (((Fin K × A₁) × A₂) × ((Fin K × B₁) × B₂)) ℂ) = 0 := by
          have hZ0 := Matrix.isHermitian_zero (n := ((Fin K × A₁) × A₂) × ((Fin K × B₁) × B₂)) (α := ℂ)
          rw [matLog_eq_of_isHermitian hZ0]
          have hd0 : Matrix.diagonal (fun j => ((if 0 < hZ0.eigenvalues j then
              log2 (hZ0.eigenvalues j) else 0 : ℝ) : ℂ)) = 0 := by
            ext i j; by_cases hij : i = j
            · subst hij
              have he0 : hZ0.eigenvalues i = 0 := by
                have hv := eigenvec_mulVec hZ0 i
                rw [Matrix.zero_mulVec] at hv
                have hnorm := eigenvec_norm_one hZ0 i
                have hnz : (fun k => hZ0.eigenvectorUnitary.1 k i) ≠ 0 := by
                  intro h0; rw [h0] at hnorm; simp at hnorm
                obtain ⟨k, hk⟩ := Function.ne_iff.mp hnz
                have hk' := congrFun hv.symm k
                simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero] at hk'
                exact_mod_cast hk'.resolve_right hk
              simp [he0]
            · simp [hij]
          rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
        rw [h, hlog0]
      have hQ_logZ : Q * matLog Z = 0 := by
        have h2 := congrArg Matrix.conjTranspose h1
        have hlogZ_H : (matLog Z).IsHermitian := matFunc_isHermitian _ hZ.isHermitian
        simpa [Matrix.conjTranspose_mul, hQ_herm.eq, hlogZ_H.eq] using h2
      calc tensorBipartite γ.state ω * matLog Z
          = (Q * tensorBipartite γ.state ω * Q) * matLog Z := by rw [hQ_fix_ρ]
        _ = Q * tensorBipartite γ.state ω * (Q * matLog Z) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQ_logZ, Matrix.mul_zero]
    rw [qRelEnt_eq_trace_log hγ_ω_dm.1 (hY.add hZ) hsupp_YZ,
        qRelEnt_eq_trace_log hγ_ω_dm.1 hY hsuppY, hlog_add,
        Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, hkillZ, add_zero]
  have hQΞQ_psd : (Q * Ξ * Q).PosSemidef := by
    have h1 : Q * Ξ * Q = Q * Ξ * Qᴴ := by rw [hQ_herm.eq]
    rw [h1]; exact hΞ_psd.mul_mul_conjTranspose_same Q
  have hQpΞQp_psd : (Qperp * Ξ * Qperp).PosSemidef := by
    have h1 : Qperp * Ξ * Qperp = Qperp * Ξ * Qperpᴴ := by rw [hQp_herm.eq]
    rw [h1]; exact hΞ_psd.mul_mul_conjTranspose_same Qperp
  have hQp_psd : Qperp.PosSemidef := by
    have h1 : Qperp = Qperpᴴ * Qperp := by rw [hQp_herm.eq, hQp_idem]
    rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self Qperp
  have hsupp_QΞQ : suppIncluded (tensorBipartite γ.state ω) (Q * Ξ * Q) := fun v hv => by
    have hq0 : (star (Q.mulVec v) ⬝ᵥ Ξ.mulVec (Q.mulVec v)).re = 0 := by
      have h1 : star (Q.mulVec v) ⬝ᵥ Ξ.mulVec (Q.mulVec v) = star v ⬝ᵥ (Q * Ξ * Q).mulVec v := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        let w := Ξ.mulVec (Q.mulVec v)
        change star (Q.mulVec v) ⬝ᵥ w = star v ⬝ᵥ Q.mulVec w
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have h := congrFun (congrFun hQ_herm.eq i) j
        simp only [Matrix.conjTranspose_apply] at h
        rw [← h, star_star]; ring
      rw [h1, hv, dotProduct_zero, Complex.zero_re]
    have hΞQv : Ξ.mulVec (Q.mulVec v) = 0 := posSemidef_mulVec_eq_zero_of_quad_eq_zero hΞ_psd hq0
    have hρQv : (tensorBipartite γ.state ω).mulVec (Q.mulVec v) = 0 := hsupp_Ξ _ hΞQv
    calc (tensorBipartite γ.state ω).mulVec v
        = (Q * tensorBipartite γ.state ω * Q).mulVec v := by rw [hQ_fix_ρ]
      _ = Q.mulVec ((tensorBipartite γ.state ω).mulVec (Q.mulVec v)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hρQv, Matrix.mulVec_zero]
  have hD_pinch_eq : qRelEnt (tensorBipartite γ.state ω) Ξ_pinch =
      qRelEnt (tensorBipartite γ.state ω) Ξ₁' := by
    have h1 := hblk_eq (Q * Ξ * Q) hQΞQ_psd (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ_idem])
      (by rw [Matrix.mul_assoc, hQ_idem]) hsupp_QΞQ (Qperp * Ξ * Qperp) hQpΞQp_psd
      (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQp_idem]) (by rw [Matrix.mul_assoc, hQp_idem])
    have h2 := hblk_eq (Q * Ξ * Q) hQΞQ_psd (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ_idem])
      (by rw [Matrix.mul_assoc, hQ_idem]) hsupp_QΞQ Qperp hQp_psd hQp_idem hQp_idem
    exact h1.trans h2.symm
  have hΞ₀_psd : Ξ₀.PosSemidef := tensorBipartite_posSemidef hZ_psd hσ₂_pos.1
  have hQ_fix_Ξ₀ : Q * Ξ₀ = Ξ₀ ∧ Ξ₀ * Q = Ξ₀ := by
    have hleft : Q * Ξ₀ = Ξ₀ := by
      dsimp [Q, Ξ₀]; rw [tensorBipartite_mul_pa, Matrix.one_mul]
      congr 1; rw [γ.keyDephase_eq_twist, hΔ_eq]
      have hcomm : Pi₀ * stdTwistUnitary γ.U_shield = stdTwistUnitary γ.U_shield * Pi₀ := by
        ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨c₁, c₁'⟩, ⟨e₁, e₁'⟩⟩
        simp only [Matrix.mul_apply, Pi₀, P₀, tensorBipartite, stdTwistUnitary, Matrix.of_apply,
          Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single a₁']
          · rw [Finset.sum_eq_single b₁]
            · rw [Finset.sum_eq_single b₁']
              · rw [Finset.sum_eq_single c₁]
                · rw [Finset.sum_eq_single c₁']
                  · rw [Finset.sum_eq_single e₁]
                    · rw [Finset.sum_eq_single e₁']
                      · by_cases h1 : a₁ = c₁ ∧ b₁ = e₁
                        · rcases h1 with ⟨rfl, rfl⟩; simp
                        · simp [h1]
                      · intro y' _ hy'; simp [hy']
                      · intro hm; exact absurd (Finset.mem_univ _) hm
                    · intro y _ hy; refine Finset.sum_eq_zero fun _ _ => by simp [hy]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · intro x' _ hx'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx']
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                    Finset.sum_eq_zero fun _ _ => by simp [hx]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro y' _ hy'; simp [Ne.symm hy']
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro y _ hy; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x' _ hx'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc (stdTwistUnitary γ.U_shield)]
      congr 2; dsimp [Pi₀]; rw [tensorBipartite_mul_pa, Matrix.one_mul]
      congr 1; rw [Matrix.mul_smul]; congr 1
      ext p q; simp only [Matrix.mul_apply, P₀, Matrix.of_apply]
      by_cases h : p = q ∧ p.1 = p.2
      · rcases h with ⟨rfl, hp⟩; rw [if_pos ⟨rfl, hp⟩, Finset.sum_eq_single p]
        · simp [hp]
        · intro r _ hr; simp [Ne.symm hr]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg h]; refine Finset.sum_eq_zero fun r _ => ?_
        by_cases h1 : p = r
        · subst h1; by_cases h2 : p.1 = p.2
          · have h3 : p ≠ q := fun hpq => h ⟨hpq, h2⟩
            simp [h3]
          · simp [h2]
        · simp [h1]
    have hright : Ξ₀ * Q = Ξ₀ := by
      have h1 := congrArg Matrix.conjTranspose hleft
      simpa [Matrix.conjTranspose_mul, hQ_herm.eq, hΞ₀_psd.isHermitian.eq] using h1
    exact ⟨hleft, hright⟩
  have hsupp_Ξ₀ : suppIncluded (tensorBipartite γ.state ω) Ξ₀ :=
    tensorBipartite_suppIncluded hγ_dm.1 hZ_psd hsupp_γZ hω.1 hσ₂_pos.1 (suppIncluded_of_isStrictlyPos ω hσ₂_pos)
  have hD_Ξ₀'_eq : qRelEnt (tensorBipartite γ.state ω) Ξ₀' = log2 (K : ℝ) + relEntEntang ω := by
    rw [hblk_eq Ξ₀ hΞ₀_psd hQ_fix_Ξ₀.1 hQ_fix_Ξ₀.2 hsupp_Ξ₀ Qperp hQp_psd hQp_idem hQp_idem]
    rw [qRelEnt_tensorBipartite hγ_dm hZ_psd hsupp_γZ hω hσ₂_pos.1
      (suppIncluded_of_isStrictlyPos ω hσ₂_pos), hD_γZ, hσ₂_opt]
  have hsupp_Ξ₁' : suppIncluded (tensorBipartite γ.state ω) Ξ₁' := fun v hv => by
    have hq0 : (star v ⬝ᵥ Ξ₁'.mulVec v).re = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re] at hq0
    have h10 : 0 ≤ (star v ⬝ᵥ (Q * Ξ * Q).mulVec v).re := by simpa [RCLike.re_to_complex] using hQΞQ_psd.re_dotProduct_nonneg v
    have h20 : 0 ≤ (star v ⬝ᵥ Qperp.mulVec v).re := by simpa [RCLike.re_to_complex] using hQp_psd.re_dotProduct_nonneg v
    exact hsupp_QΞQ v (posSemidef_mulVec_eq_zero_of_quad_eq_zero hQΞQ_psd (by linarith))
  -- Apply `qRelEnt_sub_ge_logDerivOp` at `(γ ⊗ ω, Ξ₀', Ξ₁')`!
  have hconv_low := qRelEnt_sub_ge_logDerivOp hγ_ω_dm.1 hΞ₀'_pos (hQΞQ_psd.add hQp_psd) hsupp_Ξ₁'
  rw [hγ_ω_dm.2, Complex.one_re, hlogDeriv_prod, hD_Ξ₀'_eq] at hconv_low
  -- Evaluate `Tr((K • P_priv ⊗ G₂) * Ξ₁') = K * Tr((P_priv ⊗ G₂) * Ξ) ≤ K * (1/K) * hSEP G₂ ≤ 1`!
  have htr_le1 : (tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) * Ξ₁').trace.re ≤ 1 := by
    have hQ_Ppriv : Q * tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) * Q =
        tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) := by
      have hleft : Q * tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) =
          tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) := by
        dsimp [Q]; rw [tensorBipartite_mul_pa, Matrix.one_mul]
        congr 1; rw [Matrix.mul_smul]; congr 1
        -- `Pi₀ * γ.privTest = γ.privTest`
        rw [γ.privTest_eq_twist]
        have hcomm : Pi₀ * stdTwistUnitary γ.U_shield = stdTwistUnitary γ.U_shield * Pi₀ := by
          ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨c₁, c₁'⟩, ⟨e₁, e₁'⟩⟩
          simp only [Matrix.mul_apply, Pi₀, P₀, tensorBipartite, stdTwistUnitary, Matrix.of_apply,
            Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a₁]
          · rw [Finset.sum_eq_single a₁']
            · rw [Finset.sum_eq_single b₁]
              · rw [Finset.sum_eq_single b₁']
                · rw [Finset.sum_eq_single c₁]
                  · rw [Finset.sum_eq_single c₁']
                    · rw [Finset.sum_eq_single e₁]
                      · rw [Finset.sum_eq_single e₁']
                        · by_cases h1 : a₁ = c₁ ∧ b₁ = e₁
                          · rcases h1 with ⟨rfl, rfl⟩; simp
                          · simp [h1]
                        · intro y' _ hy'; simp [hy']
                        · intro hm; exact absurd (Finset.mem_univ _) hm
                      · intro y _ hy; refine Finset.sum_eq_zero fun _ _ => by simp [hy]
                      · intro hm; exact absurd (Finset.mem_univ _) hm
                    · intro x' _ hx'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx']
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                      Finset.sum_eq_zero fun _ _ => by simp [hx]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro y' _ hy'; simp [Ne.symm hy']
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro y _ hy; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro x' _ hx'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc (stdTwistUnitary γ.U_shield)]
        congr 2; dsimp [Pi₀]; rw [tensorBipartite_mul_pa, Matrix.one_mul]
        congr 1; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [Matrix.mul_apply, P₀, maxEntProj, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₁]
          · by_cases h : a₁ = b₁ <;> simp [h]
          · intro y _ hy; simp [Ne.symm hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hH_prod : (tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂)).IsHermitian := by
        rw [← hlogDeriv_prod]; exact (logDerivOp_posSemidef hγ_ω_dm.1 hΞ₀'_pos).isHermitian
      have hright : tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) * Q =
          tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) := by
        have h1 := congrArg Matrix.conjTranspose hleft
        simpa [Matrix.conjTranspose_mul, hQ_herm.eq, hH_prod.eq] using h1
      rw [hleft, hright]
    have htr_eq : (tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) * Ξ₁').trace.re =
        (K : ℝ) * (tensorBipartite γ.privTest (logDerivOp ω σ₂) * Ξ).trace.re := by
      have h1 : (tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) * Ξ₁').trace =
          (tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) * Ξ).trace := by
        dsimp [Ξ₁']; rw [Matrix.mul_add, Matrix.trace_add]
        have hQp0 : tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) * Qperp = 0 := by
          calc _ = (Q * tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) * Q) * Qperp := by rw [hQ_Ppriv]
            _ = Q * tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) * (Q * Qperp) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hQQp, Matrix.mul_zero]
        rw [hQp0, Matrix.trace_zero, add_zero]
        calc (tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) * (Q * Ξ * Q)).trace
            = (Q * (tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) * (Q * Ξ))).trace := by
              rw [← Matrix.mul_assoc (tensorBipartite _ _), Matrix.trace_mul_comm]
          _ = ((Q * tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) * Q) * Ξ).trace := by
              simp only [Matrix.mul_assoc]
          _ = (tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) * Ξ).trace := by rw [hQ_Ppriv]
      have hsc : tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) =
          (K : ℂ) • tensorBipartite γ.privTest (logDerivOp ω σ₂) := by
        ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩; simp [tensorBipartite]; ring
      rw [h1, hsc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [htr_eq]
    -- Apply Theorem 4 (`privacy_test_multiplicativity_std`)!
    have hmult : hSEP (tensorBipartite γ.privTest (logDerivOp ω σ₂)) = (1 / (K : ℝ)) * hSEP (logDerivOp ω σ₂) :=
      privacy_test_multiplicativity_std id id Function.injective_id Function.injective_id
        (fun _ : Fin K => (1 : ℝ) / (K : ℝ)) (fun _ => by positivity)
        (1 / (K : ℝ)) (fun _ => le_rfl) ⟨⟨0, γ.hK⟩, rfl⟩
        γ.U_shield γ.hU (logDerivOp ω σ₂) hG₂_psd
    have htr_hSEP := trace_mul_le_hSEP (tensorBipartite γ.privTest (logDerivOp ω σ₂)) hΞ
    rw [hmult] at htr_hSEP
    have h1 : (K : ℝ) * (tensorBipartite γ.privTest (logDerivOp ω σ₂) * Ξ).trace.re ≤
        (K : ℝ) * ((1 / (K : ℝ)) * hSEP (logDerivOp ω σ₂)) :=
      mul_le_mul_of_nonneg_left htr_hSEP hK_pos.le
    have h2 : (K : ℝ) * ((1 / (K : ℝ)) * hSEP (logDerivOp ω σ₂)) = hSEP (logDerivOp ω σ₂) := by
      field_simp [hK_pos.ne']
    linarith
  have h0_le : 0 ≤ (1 - (tensorBipartite ((K : ℂ) • γ.privTest) (logDerivOp ω σ₂) * Ξ₁').trace.re) / Real.log 2 :=
    div_nonneg (by linarith) (Real.log_pos one_lt_two).le
  linarith

set_option maxHeartbeats 800000 in
/-- **Corollary 3 (`cor:private-add`)**: For every `K`-dimensional twisted private state `γ_K`
whose key-dephased state `Z(γ_K)` is separable:
1. `E_R(γ_K ⊗ ω) = log₂ K + E_R(ω)` for every finite-dimensional bipartite state `ω`,
2. `E_R^∞(γ_K ⊗ ω) = log₂ K + E_R^∞(ω)` for every finite-dimensional bipartite state `ω`,
3. `E_R(γ_K) = E_R^∞(γ_K) = log₂ K`. -/
theorem private_state_additivity {K : ℕ} {A₁ B₁ A₂ B₂ : Type}
    [Fintype A₁] [DecidableEq A₁] [Nonempty A₁]
    [Fintype B₁] [DecidableEq B₁] [Nonempty B₁]
    [Fintype A₂] [DecidableEq A₂] [Nonempty A₂]
    [Fintype B₂] [DecidableEq B₂] [Nonempty B₂]
    (γ : PrivateState K A₁ B₁)
    (hZ_SEP : γ.keyDephase ∈ SEP (Fin K × A₁) (Fin K × B₁))
    {ω : Matrix (A₂ × B₂) (A₂ × B₂) ℂ} (hω : IsDensityMatrix ω) :
    relEntEntang (tensorBipartite γ.state ω) = log2 (K : ℝ) + relEntEntang ω ∧
    regRelEntEntang (tensorBipartite γ.state ω) = log2 (K : ℝ) + regRelEntEntang ω ∧
    relEntEntang γ.state = log2 (K : ℝ) ∧
    regRelEntEntang γ.state = log2 (K : ℝ) := by
  haveI : Nonempty (Fin K) := ⟨⟨0, γ.hK⟩⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr γ.hK
  -- First prove single-copy additivity for EVERY `ω` (without requiring `τ_s > 0` or `ω > 0`) by letting `ε = 1/(n+2) → 0+`!
  have hsingle : ∀ {A' B' : Type} [Fintype A'] [DecidableEq A'] [Nonempty A']
      [Fintype B'] [DecidableEq B'] [Nonempty B']
      {ω' : Matrix (A' × B') (A' × B') ℂ}, IsDensityMatrix ω' →
      relEntEntang (tensorBipartite γ.state ω') = log2 (K : ℝ) + relEntEntang ω' := by
    intro A' B' _ _ _ _ _ _ ω' hω'
    let D₁ : ℕ := Fintype.card A₁ * Fintype.card B₁
    have hD₁_pos : (0 : ℝ) < D₁ := Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
    let τ_mix : Matrix (A₁ × B₁) (A₁ × B₁) ℂ := ((1 / (D₁ : ℝ) : ℝ) : ℂ) • 1
    have hτ_mix_SEP : τ_mix ∈ SEP A₁ B₁ := maxMixed_mem_SEP
    have hτ_mix_dm : IsDensityMatrix τ_mix := ⟨posSemidef_of_mem_coneSEP hτ_mix_SEP.1, hτ_mix_SEP.2⟩
    let D₂ : ℕ := Fintype.card A' * Fintype.card B'
    have hD₂_pos : (0 : ℝ) < D₂ := Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
    let ω_mix : Matrix (A' × B') (A' × B') ℂ := ((1 / (D₂ : ℝ) : ℝ) : ℂ) • 1
    have hω_mix_SEP : ω_mix ∈ SEP A' B' := maxMixed_mem_SEP
    have hω_mix_dm : IsDensityMatrix ω_mix := ⟨posSemidef_of_mem_coneSEP hω_mix_SEP.1, hω_mix_SEP.2⟩
    -- Perturb `γ` with `τ_{s,δ} = (1-δ) τ_s + δ τ_mix` and `ω'` with `ω'_ε = (1-ε) ω' + ε ω_mix` at `δ = ε = 1/(n+2)`!
    let γ_mix : PrivateState K A₁ B₁ := ⟨γ.hK, γ.U_shield, γ.hU, τ_mix, hτ_mix_dm⟩
    -- Note `(1-δ) γ.state + δ γ_mix.state` IS `γ_δ.state`!
    -- Even better: first keep `γ` fixed at `δ = 1/(n+2)` and let `ε = 1/(m+2) → 0+` using `relEntEntang_mix_tendsto`!
    have hfor_δ : ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1),
        let τδ := ((1 - δ : ℝ) : ℂ) • γ.τ_s + (δ : ℂ) • τ_mix
        let hτδ_dm : IsDensityMatrix τδ :=
          ⟨(γ.hτ.1.smul (Complex.zero_le_real.mpr (by linarith))).add
            (hτ_mix_dm.1.smul (Complex.zero_le_real.mpr (by linarith))), by
            simp only [τδ, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, γ.hτ.2, hτ_mix_dm.2, mul_one]
            push_cast; ring⟩
        let γδ : PrivateState K A₁ B₁ := ⟨γ.hK, γ.U_shield, γ.hU, τδ, hτδ_dm⟩
        relEntEntang (tensorBipartite γδ.state ω') = log2 (K : ℝ) + relEntEntang ω' := by
      intro δ hδ0 hδ1 τδ hτδ_dm γδ
      have hτδ_pos : IsStrictlyPos τδ := by
        have heq : τδ = ((1 - δ : ℝ) : ℂ) • γ.τ_s + ((δ / (D₁ : ℝ) : ℝ) : ℂ) • 1 := by
          dsimp [τδ, τ_mix]; rw [smul_smul]; congr 2; push_cast; ring
        rw [heq]
        exact posSemidef_add_smul_one_strictlyPos (γ.hτ.1.smul (Complex.zero_le_real.mpr (by linarith)))
          (div_pos hδ0 hD₁_pos)
      have hZδ_SEP : γδ.keyDephase ∈ SEP (Fin K × A₁) (Fin K × B₁) := by
        have hZ_mix_SEP : γ_mix.keyDephase ∈ SEP (Fin K × A₁) (Fin K × B₁) := by
          have heq : γ_mix.keyDephase =
              ((1 / (K : ℝ) : ℝ) : ℂ) • ∑ i : Fin K,
                tensorBipartite (outerProd (prodVec (Pi.single i 1) (Pi.single i 1))) τ_mix := by
            unfold PrivateState.keyDephase; congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; dsimp [γ_mix, τ_mix]
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, mul_eq_one_comm.mp (γ.hU i i)]
          rw [heq]
          have hcone : (((1 / (K : ℝ) : ℝ) : ℂ) • ∑ i : Fin K,
              tensorBipartite (outerProd (prodVec (Pi.single i (1 : ℂ) : Fin K → ℂ) (Pi.single i (1 : ℂ) : Fin K → ℂ))) τ_mix) ∈
              ConeSEP (Fin K × A₁) (Fin K × B₁) := by
            refine smul_mem_coneSEP (sum_mem_coneSEP Finset.univ _ fun i _ => ?_) (div_pos one_pos hK_pos).le
            have h1 : outerProd (prodVec (Pi.single i (1 : ℂ) : Fin K → ℂ) (Pi.single i (1 : ℂ) : Fin K → ℂ)) ∈ ConeSEP (Fin K) (Fin K) := by
              rw [outerProd_prodVec]; exact outerProd_prodVec_mem_coneSEP _ _
            have htr1 : (outerProd (prodVec (Pi.single i (1 : ℂ) : Fin K → ℂ) (Pi.single i (1 : ℂ) : Fin K → ℂ))).trace = 1 := by
              rw [outerProd_prodVec, kron_trace, outerProd_trace]
              have hv : vecNormSq (Pi.single i (1 : ℂ) : Fin K → ℂ) = 1 := by
                simp only [vecNormSq]; rw [Finset.sum_eq_single i] <;> simp +contextual [Pi.single_eq_of_ne]
              rw [hv]; simp
            exact (tensorBipartite_mem_SEP ⟨h1, htr1⟩ maxMixed_mem_SEP).1
          refine ⟨hcone, ?_⟩
          rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
          have hterm : ∀ i : Fin K, (tensorBipartite (outerProd (prodVec (Pi.single i (1 : ℂ) : Fin K → ℂ) (Pi.single i (1 : ℂ) : Fin K → ℂ))) τ_mix).trace = 1 := fun i => by
            rw [tensorBipartite_trace, outerProd_prodVec, kron_trace, outerProd_trace, hτ_mix_dm.2]
            have hv : vecNormSq (Pi.single i (1 : ℂ) : Fin K → ℂ) = 1 := by
              simp only [vecNormSq]; rw [Finset.sum_eq_single i] <;> simp +contextual [Pi.single_eq_of_ne]
            rw [hv]; simp
          rw [Finset.sum_congr rfl fun i _ => hterm i]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
          exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr γ.hK.ne')
        have hZδ_eq : γδ.keyDephase = ((1 - δ : ℝ) : ℂ) • γ.keyDephase + (δ : ℂ) • γ_mix.keyDephase := by
          unfold PrivateState.keyDephase; dsimp only [γδ, γ_mix, τδ]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨c₁, c₁'⟩, ⟨e₁, e₁'⟩⟩
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, tensorBipartite, Matrix.of_apply,
            smul_eq_mul]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hZδ_eq]
        refine ⟨add_mem_coneSEP (smul_mem_coneSEP hZ_SEP.1 (by linarith)) (smul_mem_coneSEP hZ_mix_SEP.1 hδ0.le), ?_⟩
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hZ_SEP.2, hZ_mix_SEP.2, smul_eq_mul, smul_eq_mul,
          mul_one, mul_one]; push_cast; ring
      -- Now let `ε = 1 / (m + 2) → 0+` in `E_R(γδ ⊗ ω'_ε) = log₂ K + E_R(ω'_ε)`!
      have hLHS : Tendsto (fun m : ℕ =>
          let ε : ℝ := 1 / ((m : ℝ) + 2)
          relEntEntang (tensorBipartite γδ.state (((1 - ε : ℝ) : ℂ) • ω' + (ε : ℂ) • ω_mix)))
          atTop (𝓝 (relEntEntang (tensorBipartite γδ.state ω'))) := by
        have h := relEntEntang_mix_tendsto
          (⟨tensorBipartite_posSemidef γδ.state_isDensityMatrix.1 hω'.1,
            by rw [tensorBipartite_trace, γδ.state_isDensityMatrix.2, hω'.2, mul_one]⟩ :
            IsDensityMatrix (tensorBipartite γδ.state ω'))
          (⟨tensorBipartite_posSemidef γδ.state_isDensityMatrix.1 hω_mix_dm.1,
            by rw [tensorBipartite_trace, γδ.state_isDensityMatrix.2, hω_mix_dm.2, mul_one]⟩ :
            IsDensityMatrix (tensorBipartite γδ.state ω_mix))
        refine h.congr fun m => ?_
        dsimp only; congr 1; ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
        simp [tensorBipartite]; ring
      have hRHS : Tendsto (fun m : ℕ =>
          let ε : ℝ := 1 / ((m : ℝ) + 2)
          log2 (K : ℝ) + relEntEntang (((1 - ε : ℝ) : ℂ) • ω' + (ε : ℂ) • ω_mix))
          atTop (𝓝 (log2 (K : ℝ) + relEntEntang ω')) :=
        (relEntEntang_mix_tendsto hω' hω_mix_dm).const_add (log2 (K : ℝ))
      have heq_m : ∀ m : ℕ,
          let ε : ℝ := 1 / ((m : ℝ) + 2)
          relEntEntang (tensorBipartite γδ.state (((1 - ε : ℝ) : ℂ) • ω' + (ε : ℂ) • ω_mix)) =
          log2 (K : ℝ) + relEntEntang (((1 - ε : ℝ) : ℂ) • ω' + (ε : ℂ) • ω_mix) := fun m => by
        let ε : ℝ := 1 / ((m : ℝ) + 2)
        have hε0 : 0 < ε := by positivity
        have hε1 : ε < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
        have hωε_dm : IsDensityMatrix (((1 - ε : ℝ) : ℂ) • ω' + (ε : ℂ) • ω_mix) :=
          ⟨(hω'.1.smul (Complex.zero_le_real.mpr (by linarith))).add (hω_mix_dm.1.smul (Complex.zero_le_real.mpr hε0.le)),
           by simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hω'.2, hω_mix_dm.2, mul_one]; push_cast; ring⟩
        have hωε_pos : IsStrictlyPos (((1 - ε : ℝ) : ℂ) • ω' + (ε : ℂ) • ω_mix) := by
          have heq : ((1 - ε : ℝ) : ℂ) • ω' + (ε : ℂ) • ω_mix =
              ((1 - ε : ℝ) : ℂ) • ω' + ((ε / (D₂ : ℝ) : ℝ) : ℂ) • 1 := by
            dsimp [ω_mix]; rw [smul_smul]; congr 2; push_cast; ring
          rw [heq]
          exact posSemidef_add_smul_one_strictlyPos (hω'.1.smul (Complex.zero_le_real.mpr (by linarith)))
            (div_pos hε0 hD₂_pos)
        exact private_state_additivity_full_rank γδ hτδ_pos hZδ_SEP hωε_dm hωε_pos
      exact tendsto_nhds_unique hLHS (hRHS.congr fun m => (heq_m m).symm)
    -- Now let `δ = 1 / (n + 2) → 0+` in `hfor_δ`!
    have hLHS_δ : Tendsto (fun n : ℕ =>
        let δ : ℝ := 1 / ((n : ℝ) + 2)
        relEntEntang (tensorBipartite (((1 - δ : ℝ) : ℂ) • γ.state + (δ : ℂ) • γ_mix.state) ω'))
        atTop (𝓝 (relEntEntang (tensorBipartite γ.state ω'))) := by
      have h := relEntEntang_mix_tendsto
        (⟨tensorBipartite_posSemidef γ.state_isDensityMatrix.1 hω'.1,
          by rw [tensorBipartite_trace, γ.state_isDensityMatrix.2, hω'.2, mul_one]⟩ :
          IsDensityMatrix (tensorBipartite γ.state ω'))
        (⟨tensorBipartite_posSemidef γ_mix.state_isDensityMatrix.1 hω'.1,
          by rw [tensorBipartite_trace, γ_mix.state_isDensityMatrix.2, hω'.2, mul_one]⟩ :
          IsDensityMatrix (tensorBipartite γ_mix.state ω'))
      refine h.congr fun n => ?_
      dsimp only; congr 1; ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
      simp [tensorBipartite]; ring
    have heq_n : ∀ n : ℕ,
        let δ : ℝ := 1 / ((n : ℝ) + 2)
        relEntEntang (tensorBipartite (((1 - δ : ℝ) : ℂ) • γ.state + (δ : ℂ) • γ_mix.state) ω') =
        log2 (K : ℝ) + relEntEntang ω' := fun n => by
      let δ : ℝ := 1 / ((n : ℝ) + 2)
      have hδ0 : 0 < δ := by positivity
      have hδ1 : δ < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      let τδ := ((1 - δ : ℝ) : ℂ) • γ.τ_s + (δ : ℂ) • τ_mix
      have hτδ_dm : IsDensityMatrix τδ :=
        ⟨(γ.hτ.1.smul (Complex.zero_le_real.mpr (by linarith))).add
          (hτ_mix_dm.1.smul (Complex.zero_le_real.mpr (by linarith))), by
          simp only [τδ, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, γ.hτ.2, hτ_mix_dm.2, mul_one]
          push_cast; ring⟩
      have h := hfor_δ δ hδ0 hδ1
      have hstate_eq : (PrivateState.mk γ.hK γ.U_shield γ.hU τδ hτδ_dm).state =
          ((1 - δ : ℝ) : ℂ) • γ.state + (δ : ℂ) • γ_mix.state := by
        unfold PrivateState.state; dsimp only [γ_mix, τδ]
        have htb : tensorBipartite (maxEntProj K) (((1 - δ : ℝ) : ℂ) • γ.τ_s + (δ : ℂ) • τ_mix) =
            ((1 - δ : ℝ) : ℂ) • tensorBipartite (maxEntProj K) γ.τ_s +
            (δ : ℂ) • tensorBipartite (maxEntProj K) τ_mix := by
          ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨c₁, c₁'⟩, ⟨e₁, e₁'⟩⟩; simp [tensorBipartite]; ring
        rw [htb]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have h' : relEntEntang (tensorBipartite (PrivateState.mk γ.hK γ.U_shield γ.hU τδ hτδ_dm).state ω') =
          log2 (K : ℝ) + relEntEntang ω' := h
      rw [hstate_eq] at h'
      exact h'
    exact tendsto_nhds_unique hLHS_δ (tendsto_const_nhds.congr fun n => (heq_n n).symm)
  -- Derive all 4 parts of Corollary 3 from `hsingle`!
  -- Part 3a: `E_R(γ) = log₂ K` (take `ω = 1` on `PUnit × PUnit`!)
  have hEγ : relEntEntang γ.state = log2 (K : ℝ) := by
    have h1dm : IsDensityMatrix (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) :=
      ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩
    have hE1 : relEntEntang (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) = 0 := by
      apply le_antisymm _ (relEntEntang_nonneg h1dm)
      refine le_trans (relEntEntang_le_qRelEnt h1dm (σ := 1) ⟨?_, h1dm.2⟩ (fun _ h => h)) ?_
      · rw [show (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) = kron 1 1 by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [kron, Matrix.one_apply]]
        exact kron_mem_coneSEP Matrix.PosSemidef.one Matrix.PosSemidef.one
      · rw [qRelEnt_eq_trace_log Matrix.PosSemidef.one Matrix.PosSemidef.one (fun _ h => h),
          sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    have hsub : relEntEntang (tensorBipartite γ.state (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ)) =
        relEntEntang γ.state := by
      have heq : tensorBipartite γ.state (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) =
          γ.state.submatrix (Prod.map (Equiv.prodPUnit _) (Equiv.prodPUnit _))
            (Prod.map (Equiv.prodPUnit _) (Equiv.prodPUnit _)) := by
        ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
        simp [tensorBipartite, Matrix.one_apply]
      rw [heq]
      exact relEntEntang_submatrix_bipartite (Equiv.prodPUnit _) (Equiv.prodPUnit _) γ.state_isDensityMatrix
    have h := hsingle h1dm
    rw [hsub, hE1, add_zero] at h
    exact h
  -- Iterated single-copy additivity: `E_R(γ^{⊗n} ⊗ ω') = n * log₂ K + E_R(ω')`!
  have hiter : ∀ (n : ℕ) {A' B' : Type} [Fintype A'] [DecidableEq A'] [Nonempty A']
      [Fintype B'] [DecidableEq B'] [Nonempty B']
      {ω' : Matrix (A' × B') (A' × B') ℂ}, IsDensityMatrix ω' →
      relEntEntang (tensorBipartite (bipartitePower n γ.state) ω') =
        (n : ℝ) * log2 (K : ℝ) + relEntEntang ω' := by
    intro n
    induction n with
    | zero =>
      intro A' B' _ _ _ _ _ _ ω' hω'
      rw [bipartitePower_zero_eq_one, Nat.cast_zero, zero_mul, zero_add]
      have heq : tensorBipartite (1 : Matrix ((Fin 0 → Fin K × A₁) × (Fin 0 → Fin K × B₁))
          ((Fin 0 → Fin K × A₁) × (Fin 0 → Fin K × B₁)) ℂ) ω' =
          ω'.submatrix (Prod.map (Equiv.uniqueProd _ _) (Equiv.uniqueProd _ _))
            (Prod.map (Equiv.uniqueProd _ _) (Equiv.uniqueProd _ _)) := by
        ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
        simp [tensorBipartite, Matrix.one_apply, Subsingleton.elim a₁ c₁, Subsingleton.elim b₁ e₁]
      rw [heq]
      exact relEntEntang_submatrix_bipartite (Equiv.uniqueProd _ _) (Equiv.uniqueProd _ _) hω'
    | succ k ih =>
      intro A' B' _ _ _ _ _ _ ω' hω'
      -- Regroup `(γ^{⊗(k+1)} ⊗ ω') ≃ (γ ⊗ (γ^{⊗k} ⊗ ω'))`!
      have hγk := bipartitePower_isDensityMatrix k γ.state_isDensityMatrix
      have hγkω : IsDensityMatrix (tensorBipartite (bipartitePower k γ.state) ω') :=
        ⟨tensorBipartite_posSemidef hγk.1 hω'.1, by rw [tensorBipartite_trace, hγk.2, hω'.2, mul_one]⟩
      let eA : (Fin (k + 1) → Fin K × A₁) × A' ≃ (Fin K × A₁) × ((Fin k → Fin K × A₁) × A') :=
        (Equiv.prodCongr (finAddFunEquiv (Fin K × A₁) k 1) (Equiv.refl A')).trans
          ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl A')).trans
            ((Equiv.prodCongr (Equiv.prodCongr (Equiv.funUnique (Fin 1) _) (Equiv.refl _)) (Equiv.refl A')).trans
              (Equiv.prodAssoc _ _ _)))
      let eB : (Fin (k + 1) → Fin K × B₁) × B' ≃ (Fin K × B₁) × ((Fin k → Fin K × B₁) × B') :=
        (Equiv.prodCongr (finAddFunEquiv (Fin K × B₁) k 1) (Equiv.refl B')).trans
          ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl B')).trans
            ((Equiv.prodCongr (Equiv.prodCongr (Equiv.funUnique (Fin 1) _) (Equiv.refl _)) (Equiv.refl B')).trans
              (Equiv.prodAssoc _ _ _)))
      have heq : tensorBipartite (bipartitePower (k + 1) γ.state) ω' =
          (tensorBipartite γ.state (tensorBipartite (bipartitePower k γ.state) ω')).submatrix
            (Prod.map eA eB) (Prod.map eA eB) := by
        ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
        simp only [tensorBipartite, bipartitePower, Matrix.submatrix_apply, Matrix.of_apply, Prod.map_apply,
          eA, eB, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodComm_apply, Equiv.prodAssoc_apply,
          Equiv.refl_apply, Equiv.funUnique_apply, finAddFunEquiv, Equiv.coe_fn_mk, Prod.swap_prod_mk]
        rw [Fin.prod_univ_castSucc]
        have hlast : (Fin.natAdd k (default : Fin 1) : Fin (k + 1)) = Fin.last k := by ext; simp
        have hcast : ∀ i : Fin k, (Fin.castAdd 1 i : Fin (k + 1)) = i.castSucc := fun i => rfl
        rw [hlast]
        simp_rw [hcast]
        ring
      rw [heq, relEntEntang_submatrix_bipartite eA eB
        ⟨tensorBipartite_posSemidef γ.state_isDensityMatrix.1 hγkω.1,
          by rw [tensorBipartite_trace, γ.state_isDensityMatrix.2, hγkω.2, mul_one]⟩,
        hsingle hγkω, ih hω']
      push_cast; ring
  -- Part 2: `E_R^∞(γ ⊗ ω) = log₂ K + E_R^∞(ω)`
  have hreg : regRelEntEntang (tensorBipartite γ.state ω) = log2 (K : ℝ) + regRelEntEntang ω := by
    have hγ_ω_dm : IsDensityMatrix (tensorBipartite γ.state ω) :=
      ⟨tensorBipartite_posSemidef γ.state_isDensityMatrix.1 hω.1,
        by rw [tensorBipartite_trace, γ.state_isDensityMatrix.2, hω.2, mul_one]⟩
    have ht1 := regRelEntEntang_tendsto hγ_ω_dm
    have ht2 := (regRelEntEntang_tendsto hω).const_add (log2 (K : ℝ))
    have hseq : ∀ n : ℕ, 0 < n →
        relEntEntang (bipartitePower n (tensorBipartite γ.state ω)) / (n : ℝ) =
        log2 (K : ℝ) + relEntEntang (bipartitePower n ω) / (n : ℝ) := fun n hn => by
      classical
      let eA : (Fin n → (Fin K × A₁) × A₂) ≃ (Fin n → Fin K × A₁) × (Fin n → A₂) :=
        { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
          invFun := fun p i => (p.1 i, p.2 i)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let eB : (Fin n → (Fin K × B₁) × B₂) ≃ (Fin n → Fin K × B₁) × (Fin n → B₂) :=
        { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
          invFun := fun p i => (p.1 i, p.2 i)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have heq : bipartitePower n (tensorBipartite γ.state ω) =
          (tensorBipartite (bipartitePower n γ.state) (bipartitePower n ω)).submatrix
            (Prod.map eA eB) (Prod.map eA eB) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [bipartitePower, tensorBipartite, Matrix.submatrix_apply, Matrix.of_apply,
          Prod.map_apply, eA, eB, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
      have hdm : IsDensityMatrix (tensorBipartite (bipartitePower n γ.state) (bipartitePower n ω)) :=
        ⟨tensorBipartite_posSemidef (bipartitePower_posSemidef n γ.state_isDensityMatrix.1)
          (bipartitePower_posSemidef n hω.1),
         by rw [tensorBipartite_trace, (bipartitePower_isDensityMatrix n γ.state_isDensityMatrix).2,
           (bipartitePower_isDensityMatrix n hω).2, mul_one]⟩
      rw [heq, relEntEntang_submatrix_bipartite eA eB hdm, hiter n (bipartitePower_isDensityMatrix n hω),
        add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    exact tendsto_nhds_unique ht1 (ht2.congr' (eventually_atTop.mpr ⟨1, fun n hn => (hseq n (by omega)).symm⟩))
  -- Part 3b: `E_R^∞(γ) = log₂ K`
  have hEγ_reg : regRelEntEntang γ.state = log2 (K : ℝ) := by
    have h1dm : IsDensityMatrix (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) :=
      ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩
    have hE1_reg : regRelEntEntang (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) = 0 := by
      apply le_antisymm _ (regRelEntEntang_nonneg h1dm)
      refine le_trans (regRelEntEntang_le_relEntEntang h1dm) ?_
      refine le_trans (relEntEntang_le_qRelEnt h1dm (σ := 1) ⟨?_, h1dm.2⟩ (fun _ h => h)) ?_
      · rw [show (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) = kron 1 1 by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [kron, Matrix.one_apply]]
        exact kron_mem_coneSEP Matrix.PosSemidef.one Matrix.PosSemidef.one
      · rw [qRelEnt_eq_trace_log Matrix.PosSemidef.one Matrix.PosSemidef.one (fun _ h => h),
          sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    have ht := regRelEntEntang_tendsto γ.state_isDensityMatrix
    have hseq : ∀ n : ℕ, 0 < n →
        relEntEntang (bipartitePower n γ.state) / (n : ℝ) = log2 (K : ℝ) := fun n hn => by
      have h1 := hiter n h1dm
      have hE1 : relEntEntang (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) = 0 := by
        apply le_antisymm _ (relEntEntang_nonneg h1dm)
        refine le_trans (relEntEntang_le_qRelEnt h1dm (σ := 1) ⟨?_, h1dm.2⟩ (fun _ h => h)) ?_
        · rw [show (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) = kron 1 1 by
            ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [kron, Matrix.one_apply]]
          exact kron_mem_coneSEP Matrix.PosSemidef.one Matrix.PosSemidef.one
        · rw [qRelEnt_eq_trace_log Matrix.PosSemidef.one Matrix.PosSemidef.one (fun _ h => h),
            sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
      have hsub : relEntEntang (tensorBipartite (bipartitePower n γ.state) (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ)) =
          relEntEntang (bipartitePower n γ.state) := by
        have heq : tensorBipartite (bipartitePower n γ.state) (1 : Matrix (PUnit × PUnit) (PUnit × PUnit) ℂ) =
            (bipartitePower n γ.state).submatrix (Prod.map (Equiv.prodPUnit _) (Equiv.prodPUnit _))
              (Prod.map (Equiv.prodPUnit _) (Equiv.prodPUnit _)) := by
          ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
          simp [tensorBipartite, Matrix.one_apply]
        rw [heq]
        exact relEntEntang_submatrix_bipartite (Equiv.prodPUnit _) (Equiv.prodPUnit _)
          (bipartitePower_isDensityMatrix n γ.state_isDensityMatrix)
      rw [hsub, hE1, add_zero] at h1
      rw [h1, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn => (hseq n (by omega)).symm⟩))
  exact ⟨hsingle hω, hreg, hEγ, hEγ_reg⟩

end PrivateStateAdditivity

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
