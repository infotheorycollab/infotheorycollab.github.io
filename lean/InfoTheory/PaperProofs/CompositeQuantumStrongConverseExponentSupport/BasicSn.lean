import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.MatrixFoundations
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.BasicSnCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-! ### 1. Core Definitions for Composite Quantum Hypothesis Testing -/

/-- Set of density matrices `𝒮(ℂ^d) = {ρ ≥ 0 : Tr(ρ) = 1}`. -/
def DensitySet (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {ρ | ρ.PosSemidef ∧ ρ.trace = 1}

/-- Set of sub-normalized PSD operators `{σ ≥ 0 : Tr(σ) ≤ 1}`. -/
def SubNormSet (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {σ | σ.PosSemidef ∧ σ.trace.re ≤ 1}

/-- Effect set `{T : 0 ≤ T ≤ I_d}`. -/
def EffectSet (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {T | T.PosSemidef ∧ T ≤ 1}

/-- Support functional `μ_B(X) = sup_{σ ∈ B} Re Tr(X σ)`. -/
def supportFunc {d : ℕ} (B : Set (Matrix (Fin d) (Fin d) ℂ))
    (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup (trReal X '' B)

/-- Positive polar `B° = {X ≥ 0 : μ_B(X) ≤ 1}`. -/
def posPolar {d : ℕ} (B : Set (Matrix (Fin d) (Fin d) ℂ)) :
    Set (Matrix (Fin d) (Fin d) ℂ) :=
  {X | X.PosSemidef ∧ supportFunc B X ≤ 1}

/-- Worst-case type-I acceptance probability `min_{ρ ∈ A} Re Tr(T ρ)`. -/
def minAccept {d : ℕ} (A : Set (Matrix (Fin d) (Fin d) ℂ))
    (T : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sInf (trReal T '' A)

/-- Optimal worst-case detection probability at block length `n` and rate `r`:
`p_n(r) = sup { min_{ρ ∈ A} Tr(T ρ) | 0 ≤ T ≤ I, μ_B(T) ≤ exp(-n r) }`. -/
def optDetectProb {d : ℕ} (A B : Set (Matrix (Fin d) (Fin d) ℂ)) (n : ℕ) (r : ℝ) : ℝ :=
  sSup {p : ℝ | ∃ T ∈ EffectSet d, supportFunc B T ≤ Real.exp (-(n : ℝ) * r) ∧ p = minAccept A T}

/-- Finite-block strong converse exponent `s_n(r) = -n⁻¹ log p_n(r)`. -/
def finiteExp {d : ℕ} (A B : Set (Matrix (Fin d) (Fin d) ℂ)) (n : ℕ) (r : ℝ) : ℝ :=
  -(Real.log (optDetectProb A B n r)) / (n : ℝ)

/-- Fenchel conjugate `f*(t) = sup_{r ∈ ℝ} (t r - f(r))`. -/
def fenchelConj (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (Set.range fun r : ℝ => t * r - f r)

/-- Fenchel biconjugate `f**(r) = sup_{t ∈ [0, 1]} (t r - f*(t))` (for 1-Lipschitz nondecreasing `f`
with `f(r) = 0` for `r ≤ 0`, the domain of `f*` is `[0, 1]`). -/
def fenchelBiconj (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup ((fun t : ℝ => t * r - fenchelConj f t) '' Set.Icc (0 : ℝ) 1)

/-- Finite-block admissibility hypotheses for a single block length `n ≥ 1` on dimension `D = d^n`:
`A ⊆ 𝒮(ℂ^D)` nonempty convex compact, `B ⊆ SubNormSet D` nonempty convex compact,
and `σ_ref ∈ B` with `σ_ref ≥ exp(-n * c₀) • I` (`c₀ ≥ 0`). -/
structure BlockHypothesis (D n : ℕ) (c₀ : ℝ) where
  A : Set (Matrix (Fin D) (Fin D) ℂ)
  B : Set (Matrix (Fin D) (Fin D) ℂ)
  hn : 0 < n
  hD : 0 < D
  hc₀ : 0 ≤ c₀
  hA_sub : A ⊆ DensitySet D
  hA_ne : A.Nonempty
  hA_conv : Convex ℝ A
  hA_comp : IsCompact A
  hB_sub : B ⊆ SubNormSet D
  hB_ne : B.Nonempty
  hB_conv : Convex ℝ B
  hB_comp : IsCompact B
  σ_ref : Matrix (Fin D) (Fin D) ℂ
  hσ_mem : σ_ref ∈ B
  hσ_lb : ((Real.exp (-(n : ℝ) * c₀) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) ≤ σ_ref

/-! ### 2. Basic Properties of `EffectSet`, `supportFunc`, `minAccept`, and Compactness -/

lemma effectSet_isCompact (D : ℕ) : IsCompact (EffectSet D) := by
  -- Every T ∈ EffectSet D is Hermitian with 0 ≤ T ≤ I, hence ‖T i j‖ ≤ 1 for all i, j.
  -- In finite-dimensional Matrix (Fin D) (Fin D) ℂ, closed + bounded = compact.
  have hclosed : IsClosed (EffectSet D) := by
    have h1 : IsClosed {T : Matrix (Fin D) (Fin D) ℂ | T.PosSemidef} := by
      have : {T : Matrix (Fin D) (Fin D) ℂ | T.PosSemidef} = {T | (0 : Matrix (Fin D) (Fin D) ℂ) ≤ T} := by
        ext T; exact Matrix.nonneg_iff_posSemidef.symm
      rw [this]
      exact isClosed_le continuous_const continuous_id
    have h2 : IsClosed {T : Matrix (Fin D) (Fin D) ℂ | T ≤ 1} :=
      isClosed_le continuous_id continuous_const
    exact h1.inter h2
  have hbdd : Bornology.IsBounded (EffectSet D) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    -- Under the sup norm on Matrix, ‖T‖ ≤ 1 for 0 ≤ T ≤ I (since |T i j| ≤ √(T i i * T j j) ≤ 1).
    refine ⟨1, fun T hT => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
    intro i j
    -- Diagonal entries satisfy 0 ≤ (T i i).re ≤ 1 and (T i i).im = 0.
    have hdiag : ∀ k : Fin D, 0 ≤ (T k k).re ∧ (T k k).re ≤ 1 ∧ (T k k).im = 0 := by
      intro k
      let ek : Fin D → ℂ := Pi.single k 1
      have h0 := Complex.nonneg_iff.mp (hT.1.dotProduct_mulVec_nonneg ek)
      have h1 := Complex.nonneg_iff.mp (hT.2.dotProduct_mulVec_nonneg ek)
      have hek : star ek ⬝ᵥ (T *ᵥ ek) = T k k := by
        simp [ek, dotProduct, Matrix.mulVec, Pi.single_apply]
      have hek1 : star ek ⬝ᵥ (((1 : Matrix (Fin D) (Fin D) ℂ) - T) *ᵥ ek) = 1 - T k k := by
        rw [Matrix.sub_mulVec, dotProduct_sub, hek]
        simp [ek, dotProduct, Matrix.one_mulVec, Pi.single_apply]
      rw [hek] at h0
      rw [hek1] at h1
      exact ⟨h0.1, by simp at h1; linarith, h0.2.symm⟩
    -- Off-diagonal bound: ‖T i j‖² ≤ (T i i).re * (T j j).re ≤ 1 via 2×2 PSD minor!
    by_cases hij : i = j
    · subst hij
      obtain ⟨h0, h1, him⟩ := hdiag i
      have hnorm : ‖T i i‖ = (T i i).re := by
        rw [Complex.norm_def, Complex.normSq_apply, him]
        simp [Real.sqrt_mul_self h0]
      rw [hnorm]; exact h1
    · -- Test vector v = (T j i) • e_i - (T i i + 1) • ... simpler: use Cauchy-Schwarz for PSD form!
      -- For any t : ℝ, 0 ≤ ⟨e_i + (t * z) e_j, T (e_i + (t * z) e_j)⟩ where z = star(T i j) / ‖T i j‖.
      by_cases hzero : T i j = 0
      · simp [hzero]
      · set z : ℂ := star (T i j) / (‖T i j‖ : ℂ)
        have hnz : ‖T i j‖ ≠ 0 := norm_ne_zero_iff.mpr hzero
        have hz_norm : ‖z‖ = 1 := by
          simp [z, norm_div, norm_star, div_self hnz]
        have hz_mul : T i j * z = (‖T i j‖ : ℂ) := by
          simp only [z]
          rw [mul_div_assoc', Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnz)]
        -- Test v = e_i - z • e_j: ⟨v, T v⟩ = T i i + ‖z‖² T j j - 2 ‖T i j‖ ≥ 0!
        let v : Fin D → ℂ := Pi.single i (1 : ℂ) - z • Pi.single j (1 : ℂ)
        have hv_nonneg := (Complex.nonneg_iff.mp (hT.1.dotProduct_mulVec_nonneg v)).1
        have hTji : T j i = star (T i j) := by
          have := congrFun (congrFun hT.1.isHermitian.eq j) i
          simpa [Matrix.conjTranspose_apply] using this.symm
        have hv_eval : (star v ⬝ᵥ (T *ᵥ v)).re = (T i i).re + (T j j).re - 2 * ‖T i j‖ := by
          have h1 : star v ⬝ᵥ (T *ᵥ v) = T i i - T i j * z - star z * T j i + star z * z * T j j := by
            have hMv : T *ᵥ v = (fun x => T x i - z * T x j) := by
              ext x
              simp only [v, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.single_apply,
                smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              ring
            rw [hMv]
            simp only [v, dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.star_apply,
              Pi.single_apply, smul_eq_mul, star_sub, star_mul, apply_ite star, star_one, star_zero]
            simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
              mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
          rw [h1]
          have hsz_mul : star z * T j i = (‖T i j‖ : ℂ) := by
            rw [hTji, ← star_mul, hz_mul, Complex.star_def, Complex.conj_ofReal]
          have hzz : star z * z = 1 := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
            simp
          rw [hz_mul, hsz_mul, hzz, one_mul]
          simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
          ring
        rw [hv_eval] at hv_nonneg
        linarith [(hdiag i).2.1, (hdiag j).2.1]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

lemma supportFunc_attained {d : ℕ} {B : Set (Matrix (Fin d) (Fin d) ℂ)}
    (hB_ne : B.Nonempty) (hB_comp : IsCompact B) (X : Matrix (Fin d) (Fin d) ℂ) :
    ∃ σ ∈ B, supportFunc B X = trReal X σ ∧ ∀ σ' ∈ B, trReal X σ' ≤ trReal X σ := by
  obtain ⟨σ, hσB, hmax⟩ := hB_comp.exists_isMaxOn hB_ne (continuous_trReal_right X).continuousOn
  refine ⟨σ, hσB, ?_, fun σ' hσ' => hmax hσ'⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨σ, hσB, rfl⟩, ?_⟩
  rintro _ ⟨σ', hσ', rfl⟩
  exact hmax hσ'

lemma minAccept_attained {d : ℕ} {A : Set (Matrix (Fin d) (Fin d) ℂ)}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) (T : Matrix (Fin d) (Fin d) ℂ) :
    ∃ ρ ∈ A, minAccept A T = trReal T ρ ∧ ∀ ρ' ∈ A, trReal T ρ ≤ trReal T ρ' := by
  obtain ⟨ρ, hρA, hmin⟩ := hA_comp.exists_isMinOn hA_ne (continuous_trReal_right T).continuousOn
  refine ⟨ρ, hρA, ?_, fun ρ' hρ' => hmin hρ'⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨ρ, hρA, rfl⟩, ?_⟩
  rintro _ ⟨ρ', hρ', rfl⟩
  exact hmin hρ'

lemma supportFunc_continuous {d : ℕ} {B : Set (Matrix (Fin d) (Fin d) ℂ)}
    (hB_ne : B.Nonempty) (hB_comp : IsCompact B) :
    Continuous (supportFunc B) := by
  -- Use uniform Lipschitzness of X ↦ trReal X σ over compact B.
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hB_comp.isBounded
  have hR_nonneg : 0 ≤ R := by
    obtain ⟨σ₀, hσ₀⟩ := hB_ne
    have := hR hσ₀
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact le_trans (norm_nonneg _) this
  have hlip : ∀ X Y : Matrix (Fin d) (Fin d) ℂ,
      |supportFunc B X - supportFunc B Y| ≤ (d : ℝ) ^ 2 * R * ‖X - Y‖ := by
    intro X Y
    have hpt : ∀ σ ∈ B, |trReal X σ - trReal Y σ| ≤ (d : ℝ) ^ 2 * R * ‖X - Y‖ := by
      intro σ hσ
      rw [← trReal_sub_left]
      have hσ_norm : ‖σ‖ ≤ R := by
        have := hR hσ
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hentry : ∀ i j : Fin d, ‖(X - Y) i j‖ ≤ ‖X - Y‖ := fun i j =>
        (norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)
      have hσentry : ∀ i j : Fin d, ‖σ i j‖ ≤ R := fun i j =>
        ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)).trans hσ_norm
      have htr : |trReal (X - Y) σ| ≤ ∑ i : Fin d, ∑ j : Fin d, ‖(X - Y) i j‖ * ‖σ j i‖ := by
        calc |trReal (X - Y) σ|
            ≤ ‖((X - Y) * σ).trace‖ := Complex.abs_re_le_norm _
          _ = ‖∑ i : Fin d, ∑ j : Fin d, (X - Y) i j * σ j i‖ := rfl
          _ ≤ ∑ i : Fin d, ‖∑ j : Fin d, (X - Y) i j * σ j i‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖(X - Y) i j * σ j i‖ :=
              Finset.sum_le_sum fun i _ => norm_sum_le _ _
          _ = ∑ i : Fin d, ∑ j : Fin d, ‖(X - Y) i j‖ * ‖σ j i‖ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => norm_mul _ _
      calc |trReal (X - Y) σ|
          ≤ ∑ i : Fin d, ∑ j : Fin d, ‖(X - Y) i j‖ * ‖σ j i‖ := htr
        _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖X - Y‖ * R :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul (hentry i j) (hσentry j i) (norm_nonneg _) (norm_nonneg _)
        _ = (d : ℝ) ^ 2 * R * ‖X - Y‖ := by simp; ring
    obtain ⟨σX, hσXB, hXeq, hXmax⟩ := supportFunc_attained hB_ne hB_comp X
    obtain ⟨σY, hσYB, hYeq, hYmax⟩ := supportFunc_attained hB_ne hB_comp Y
    rw [abs_le]
    constructor
    · have h1 := (abs_le.mp (hpt σY hσYB)).1
      have h2 := hXmax σY hσYB
      linarith
    · have h1 := (abs_le.mp (hpt σX hσXB)).2
      have h2 := hYmax σX hσXB
      linarith
  have hlip_fn : LipschitzWith ⟨(d : ℝ) ^ 2 * R, by positivity⟩ (supportFunc B) :=
    LipschitzWith.of_dist_le_mul fun X Y => by
      rw [Real.dist_eq, dist_eq_norm]
      exact hlip X Y
  exact hlip_fn.continuous

lemma minAccept_continuous {d : ℕ} {A : Set (Matrix (Fin d) (Fin d) ℂ)}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) :
    Continuous (minAccept A) := by
  have heq : minAccept A = fun T => -supportFunc A (-T) := by
    ext T
    obtain ⟨ρ, hρA, hmin, hle⟩ := minAccept_attained hA_ne hA_comp T
    obtain ⟨ρ', hρ'A, hmax, hge⟩ := supportFunc_attained hA_ne hA_comp (-T)
    have hneg : ∀ X, trReal (-T) X = -trReal T X := fun X => by simp [trReal]
    have h1 := hle ρ' hρ'A
    have h2 := hge ρ hρA
    rw [hneg, hneg] at h2
    rw [hneg] at hmax
    linarith
  rw [heq]
  exact ((supportFunc_continuous hA_ne hA_comp).comp continuous_neg).neg

lemma supportFunc_smul {d : ℕ} {B : Set (Matrix (Fin d) (Fin d) ℂ)}
    (hB_ne : B.Nonempty) (hB_comp : IsCompact B)
    {c : ℝ} (hc : 0 ≤ c) (X : Matrix (Fin d) (Fin d) ℂ) :
    supportFunc B ((c : ℂ) • X) = c * supportFunc B X := by
  obtain ⟨σ₁, hσ₁, heq₁, hmax₁⟩ := supportFunc_attained hB_ne hB_comp X
  obtain ⟨σ₂, hσ₂, heq₂, hmax₂⟩ := supportFunc_attained hB_ne hB_comp ((c : ℂ) • X)
  rw [heq₁, heq₂]
  have h1 : trReal ((c : ℂ) • X) σ₁ ≤ trReal ((c : ℂ) • X) σ₂ := hmax₂ σ₁ hσ₁
  have h2 : trReal ((c : ℂ) • X) σ₂ ≤ c * trReal X σ₁ := by
    rw [trReal_smul_left]; exact mul_le_mul_of_nonneg_left (hmax₁ σ₂ hσ₂) hc
  rw [trReal_smul_left] at h1
  linarith

lemma minAccept_smul {d : ℕ} {A : Set (Matrix (Fin d) (Fin d) ℂ)}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    {c : ℝ} (hc : 0 ≤ c) (T : Matrix (Fin d) (Fin d) ℂ) :
    minAccept A ((c : ℂ) • T) = c * minAccept A T := by
  obtain ⟨ρ₁, hρ₁, heq₁, hmin₁⟩ := minAccept_attained hA_ne hA_comp T
  obtain ⟨ρ₂, hρ₂, heq₂, hmin₂⟩ := minAccept_attained hA_ne hA_comp ((c : ℂ) • T)
  rw [heq₁, heq₂]
  have h1 : trReal ((c : ℂ) • T) ρ₂ ≤ trReal ((c : ℂ) • T) ρ₁ := hmin₂ ρ₁ hρ₁
  have h2 : c * trReal T ρ₁ ≤ c * trReal T ρ₂ := mul_le_mul_of_nonneg_left (hmin₁ ρ₂ hρ₂) hc
  rw [trReal_smul_left, trReal_smul_left] at h1
  rw [trReal_smul_left]
  linarith

/-! ### 3. Lemma 1 (`lem:basic-sn`): Finite-Block Regularity and Saturation -/

namespace BlockHypothesis

variable {D n : ℕ} {c₀ : ℝ} (H : BlockHypothesis D n c₀)

lemma supportFunc_one_le : supportFunc H.B 1 ≤ 1 := by
  obtain ⟨σ, hσB, heq, _⟩ := supportFunc_attained H.hB_ne H.hB_comp 1
  rw [heq, trReal_one_left]
  exact (H.hB_sub hσB).2

lemma minAccept_one : minAccept H.A 1 = 1 := by
  obtain ⟨ρ, hρA, heq, _⟩ := minAccept_attained H.hA_ne H.hA_comp 1
  rw [heq, trReal_one_left, (H.hA_sub hρA).2, Complex.one_re]

/-- Reference-state operator-norm bound: if `T ≥ 0` and `μ_B(T) ≤ exp(-n * c₀) * M`
then `T ≤ M • 1`. In particular, `μ_B(T) ≤ exp(-n * c₀)` implies `T ≤ 1`. -/
lemma le_smul_one_of_supportFunc_le {T : Matrix (Fin D) (Fin D) ℂ}
    (hT : T.PosSemidef) {M : ℝ} (hμ : supportFunc H.B T ≤ Real.exp (-(n : ℝ) * c₀) * M) :
    T ≤ (M : ℂ) • 1 := by
  rw [isHermitian_le_smul_one_iff hT.isHermitian M]
  intro i
  -- Test T against σ_ref ≥ exp(-n c₀) • 1: Tr(T σ_ref) ≥ exp(-n c₀) Tr(T) ≥ exp(-n c₀) λ_i(T).
  obtain ⟨σ, hσB, heq, hmax⟩ := supportFunc_attained H.hB_ne H.hB_comp T
  have htr_ref : trReal T H.σ_ref ≤ Real.exp (-(n : ℝ) * c₀) * M :=
    (hmax H.σ_ref H.hσ_mem).trans (heq ▸ hμ)
  have htr_lb : Real.exp (-(n : ℝ) * c₀) * T.trace.re ≤ trReal T H.σ_ref := by
    have h1 := trReal_mono_right hT H.hσ_lb
    rwa [trReal_smul_right, trReal_one_right] at h1
  -- Also λ_i(T) ≤ Tr(T) because all eigenvalues of T ≥ 0 are nonnegative.
  have htr_eq : T.trace.re = ∑ j : Fin D, hT.isHermitian.eigenvalues j := by
    have h1 := hT.isHermitian.trace_eq_sum_eigenvalues
    rw [h1, Complex.re_sum]
    simp
  have heig_le_tr : hT.isHermitian.eigenvalues i ≤ T.trace.re := by
    rw [htr_eq]
    exact Finset.single_le_sum (fun j _ => hT.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hexp_pos : 0 < Real.exp (-(n : ℝ) * c₀) := Real.exp_pos _
  nlinarith

/-- Nonzero PSD test has strictly positive `supportFunc H.B T`. -/
lemma supportFunc_pos {T : Matrix (Fin D) (Fin D) ℂ}
    (hT : T.PosSemidef) (hTne : T ≠ 0) : 0 < supportFunc H.B T := by
  obtain ⟨σ, hσB, heq, hmax⟩ := supportFunc_attained H.hB_ne H.hB_comp T
  have htr_ref : Real.exp (-(n : ℝ) * c₀) * T.trace.re ≤ supportFunc H.B T := by
    have h1 := trReal_mono_right hT H.hσ_lb
    rw [trReal_smul_right, trReal_one_right] at h1
    exact h1.trans ((hmax H.σ_ref H.hσ_mem).trans heq.symm.le)
  have htr_pos : 0 < T.trace.re := by
    have hnn := (Complex.nonneg_iff.mp hT.trace_nonneg).1
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      have hcz : T.trace = 0 := Complex.ext h0.symm (Complex.nonneg_iff.mp hT.trace_nonneg).2.symm
      exact hTne (hT.trace_eq_zero_iff.mp hcz)
    · exact hpos
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) htr_pos) htr_ref

/-- Compactness attainment of `optDetectProb H.A H.B n r`, and strict positivity `p_n(r) > 0`. -/
lemma optDetectProb_attained (r : ℝ) :
    ∃ T ∈ EffectSet D, supportFunc H.B T ≤ Real.exp (-(n : ℝ) * r) ∧
      optDetectProb H.A H.B n r = minAccept H.A T ∧
      0 < optDetectProb H.A H.B n r ∧
      ∀ T' ∈ EffectSet D, supportFunc H.B T' ≤ Real.exp (-(n : ℝ) * r) →
        minAccept H.A T' ≤ minAccept H.A T := by
  let F : Set (Matrix (Fin D) (Fin D) ℂ) :=
    EffectSet D ∩ {T | supportFunc H.B T ≤ Real.exp (-(n : ℝ) * r)}
  have hF_comp : IsCompact F :=
    (effectSet_isCompact D).inter_right
      (isClosed_le (supportFunc_continuous H.hB_ne H.hB_comp) continuous_const)
  -- Witness T₀ = exp(-n * max r 0) • 1 ∈ F with minAccept = exp(-n * max r 0) > 0.
  set c_wit : ℝ := Real.exp (-(n : ℝ) * max r 0)
  have hc_pos : 0 < c_wit := Real.exp_pos _
  have hc_le1 : c_wit ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (n : ℝ) * max r 0 := mul_nonneg (Nat.cast_nonneg n) (le_max_right r 0)
    linarith
  let T₀ : Matrix (Fin D) (Fin D) ℂ := (c_wit : ℂ) • 1
  have hT₀_eff : T₀ ∈ EffectSet D := by
    refine ⟨posSemidef_smul_real Matrix.PosSemidef.one hc_pos.le, ?_⟩
    rw [Matrix.le_iff]
    have : (1 : Matrix (Fin D) (Fin D) ℂ) - T₀ = ((1 - c_wit : ℝ) : ℂ) • 1 := by
      simp [T₀, sub_smul]
    rw [this]
    exact posSemidef_smul_real Matrix.PosSemidef.one (by linarith)
  have hT₀_μ : supportFunc H.B T₀ ≤ Real.exp (-(n : ℝ) * r) := by
    rw [supportFunc_smul H.hB_ne H.hB_comp hc_pos.le]
    calc c_wit * supportFunc H.B 1 ≤ c_wit * 1 := mul_le_mul_of_nonneg_left H.supportFunc_one_le hc_pos.le
      _ = Real.exp (-(n : ℝ) * max r 0) := mul_one _
      _ ≤ Real.exp (-(n : ℝ) * r) := by
          apply Real.exp_le_exp.mpr
          have := le_max_left r 0
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
  have hF_ne : F.Nonempty := ⟨T₀, hT₀_eff, hT₀_μ⟩
  obtain ⟨T, hTF, hmax⟩ := hF_comp.exists_isMaxOn hF_ne (minAccept_continuous H.hA_ne H.hA_comp).continuousOn
  have hT_pos : 0 < minAccept H.A T := by
    have h0 : minAccept H.A T₀ = c_wit := by
      rw [minAccept_smul H.hA_ne H.hA_comp hc_pos.le, H.minAccept_one, mul_one]
    exact lt_of_lt_of_le (h0 ▸ hc_pos) (hmax ⟨hT₀_eff, hT₀_μ⟩)
  have hsup_eq : optDetectProb H.A H.B n r = minAccept H.A T := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨T, hTF.1, hTF.2, rfl⟩, ?_⟩
    rintro _ ⟨T', hT'eff, hT'μ, rfl⟩
    exact hmax ⟨hT'eff, hT'μ⟩
  exact ⟨T, hTF.1, hTF.2, hsup_eq, hsup_eq ▸ hT_pos, fun T' h1 h2 => hmax ⟨h1, h2⟩⟩

lemma ne_zero_of_minAccept_pos {T : Matrix (Fin D) (Fin D) ℂ}
    (hpos : 0 < minAccept H.A T) : T ≠ 0 := by
  intro h0
  obtain ⟨ρ, _, heq, _⟩ := minAccept_attained H.hA_ne H.hA_comp T
  rw [h0] at heq hpos
  simp [trReal] at heq
  linarith

/-- Instantiate `Tests` from `BasicSnCore.lean` on the positive-acceptance effects of `H`. -/
def toTests : Tests {T : Matrix (Fin D) (Fin D) ℂ // T ∈ EffectSet D ∧ 0 < minAccept H.A T} c₀ where
  level T := -(Real.log (supportFunc H.B T.1)) / (n : ℝ)
  cost T := -(Real.log (minAccept H.A T.1)) / (n : ℝ)
  cap := H.hc₀
  nonneg T := by
    have hle1 : minAccept H.A T.1 ≤ 1 := by
      obtain ⟨ρ, hρA, heq, _⟩ := minAccept_attained H.hA_ne H.hA_comp T.1
      rw [heq]
      have h1 := trReal_mono_left (H.hA_sub hρA).1 T.2.1.2
      rwa [trReal_one_left, (H.hA_sub hρA).2, Complex.one_re] at h1
    have hlog : Real.log (minAccept H.A T.1) ≤ 0 := Real.log_nonpos T.2.2.le hle1
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr H.hn
    exact div_nonneg (neg_nonneg.mpr hlog) hn.le
  identity := by
    refine ⟨⟨1, ⟨Matrix.PosSemidef.one, le_rfl⟩, by rw [H.minAccept_one]; exact zero_lt_one⟩, ?_, ?_⟩
    · have hμ_pos : 0 < supportFunc H.B 1 := H.supportFunc_pos Matrix.PosSemidef.one (by
        intro h10
        have : (1 : Matrix (Fin D) (Fin D) ℂ) ⟨0, H.hD⟩ ⟨0, H.hD⟩ = 0 := congrFun (congrFun h10 _) _
        simp at this)
      have hlog : Real.log (supportFunc H.B 1) ≤ 0 := Real.log_nonpos hμ_pos.le H.supportFunc_one_le
      exact div_nonneg (neg_nonneg.mpr hlog) (Nat.cast_nonneg n)
    · simp [H.minAccept_one]
  down T d hd := by
    set α : ℝ := Real.exp (-(n : ℝ) * d)
    have hα_pos : 0 < α := Real.exp_pos _
    have hα_le1 : α ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hT_ne : T.1 ≠ 0 := H.ne_zero_of_minAccept_pos T.2.2
    have hμ_pos : 0 < supportFunc H.B T.1 := H.supportFunc_pos T.2.1.1 hT_ne
    have hY_eff : (α : ℂ) • T.1 ∈ EffectSet D := by
      refine ⟨posSemidef_smul_real T.2.1.1 hα_pos.le, ?_⟩
      have h1 : (α : ℂ) • T.1 ≤ (α : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
        rw [Matrix.le_iff, ← smul_sub]
        exact posSemidef_smul_real T.2.1.2 hα_pos.le
      have h2 : (α : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) ≤ 1 := by
        rw [Matrix.le_iff]
        have : (1 : Matrix (Fin D) (Fin D) ℂ) - (α : ℂ) • 1 = ((1 - α : ℝ) : ℂ) • 1 := by simp [sub_smul]
        rw [this]; exact posSemidef_smul_real Matrix.PosSemidef.one (by linarith)
      exact h1.trans h2
    have hY_acc : 0 < minAccept H.A ((α : ℂ) • T.1) := by
      rw [minAccept_smul H.hA_ne H.hA_comp hα_pos.le]
      exact mul_pos hα_pos T.2.2
    refine ⟨⟨(α : ℂ) • T.1, hY_eff, hY_acc⟩, ?_, ?_⟩
    · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.hn.ne'
      rw [supportFunc_smul H.hB_ne H.hB_comp hα_pos.le, Real.log_mul hα_pos.ne' hμ_pos.ne', Real.log_exp]
      field_simp [hn]; ring
    · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.hn.ne'
      rw [minAccept_smul H.hA_ne H.hA_comp hα_pos.le, Real.log_mul hα_pos.ne' T.2.2.ne', Real.log_exp]
      field_simp [hn]; ring
  up T d hd hlev := by
    set α : ℝ := Real.exp ((n : ℝ) * d)
    have hα_pos : 0 < α := Real.exp_pos _
    have hT_ne : T.1 ≠ 0 := H.ne_zero_of_minAccept_pos T.2.2
    have hμ_pos : 0 < supportFunc H.B T.1 := H.supportFunc_pos T.2.1.1 hT_ne
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr H.hn
    have hμ_le : supportFunc H.B ((α : ℂ) • T.1) ≤ Real.exp (-(n : ℝ) * c₀) * 1 := by
      rw [supportFunc_smul H.hB_ne H.hB_comp hα_pos.le, mul_one]
      have hlog_le : Real.log (supportFunc H.B T.1) ≤ -(n : ℝ) * (c₀ + d) := by
        have := (le_div_iff₀ hn_pos).mp hlev
        linarith
      have hμ_exp : supportFunc H.B T.1 ≤ Real.exp (-(n : ℝ) * (c₀ + d)) :=
        (Real.log_le_iff_le_exp hμ_pos).mp hlog_le
      calc α * supportFunc H.B T.1
          ≤ Real.exp ((n : ℝ) * d) * Real.exp (-(n : ℝ) * (c₀ + d)) :=
            mul_le_mul_of_nonneg_left hμ_exp hα_pos.le
        _ = Real.exp (-(n : ℝ) * c₀) := by rw [← Real.exp_add]; congr 1; ring
    have hY_eff : (α : ℂ) • T.1 ∈ EffectSet D :=
      ⟨posSemidef_smul_real T.2.1.1 hα_pos.le,
       by simpa using H.le_smul_one_of_supportFunc_le (posSemidef_smul_real T.2.1.1 hα_pos.le) hμ_le⟩
    have hY_acc : 0 < minAccept H.A ((α : ℂ) • T.1) := by
      rw [minAccept_smul H.hA_ne H.hA_comp hα_pos.le]
      exact mul_pos hα_pos T.2.2
    refine ⟨⟨(α : ℂ) • T.1, hY_eff, hY_acc⟩, ?_, ?_⟩
    · have hn : (n : ℝ) ≠ 0 := hn_pos.ne'
      rw [supportFunc_smul H.hB_ne H.hB_comp hα_pos.le, Real.log_mul hα_pos.ne' hμ_pos.ne', Real.log_exp]
      field_simp [hn]; ring
    · have hn : (n : ℝ) ≠ 0 := hn_pos.ne'
      rw [minAccept_smul H.hA_ne H.hA_comp hα_pos.le, Real.log_mul hα_pos.ne' T.2.2.ne', Real.log_exp]
      field_simp [hn]; ring
  attained r := by
    obtain ⟨T, hTeff, hTμ, hpeq, hppos, hTmax⟩ := H.optDetectProb_attained r
    have hTacc : 0 < minAccept H.A T := hpeq ▸ hppos
    have hTne : T ≠ 0 := H.ne_zero_of_minAccept_pos hTacc
    have hμ_pos : 0 < supportFunc H.B T := H.supportFunc_pos hTeff.1 hTne
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr H.hn
    refine ⟨⟨T, hTeff, hTacc⟩, ?_, ?_⟩
    · rw [le_div_iff₀ hn_pos]
      have := (Real.log_le_iff_le_exp hμ_pos).mpr hTμ
      linarith
    · intro Y hYlev
      have hYne : Y.1 ≠ 0 := H.ne_zero_of_minAccept_pos Y.2.2
      have hYμ_pos : 0 < supportFunc H.B Y.1 := H.supportFunc_pos Y.2.1.1 hYne
      have hYμ : supportFunc H.B Y.1 ≤ Real.exp (-(n : ℝ) * r) := by
        rw [← Real.log_le_iff_le_exp hYμ_pos]
        have := (le_div_iff₀ hn_pos).mp hYlev
        linarith
      have hle := hTmax Y.1 Y.2.1 hYμ
      have hlog : Real.log (minAccept H.A Y.1) ≤ Real.log (minAccept H.A T) :=
        Real.log_le_log Y.2.2 hle
      exact div_le_div_of_nonneg_right (neg_le_neg hlog) hn_pos.le

/-- `H.toTests.s r` equals `finiteExp H.A H.B n r` identically. -/
lemma toTests_s_eq (r : ℝ) : H.toTests.s r = finiteExp H.A H.B n r := by
  obtain ⟨T, hTeff, hTμ, hpeq, hppos, hTmax⟩ := H.optDetectProb_attained r
  have hTacc : 0 < minAccept H.A T := hpeq ▸ hppos
  have hTne : T ≠ 0 := H.ne_zero_of_minAccept_pos hTacc
  have hμ_pos : 0 < supportFunc H.B T := H.supportFunc_pos hTeff.1 hTne
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr H.hn
  have hT_feas : r ≤ H.toTests.level ⟨T, hTeff, hTacc⟩ := by
    change r ≤ -(Real.log (supportFunc H.B T)) / (n : ℝ)
    rw [le_div_iff₀ hn_pos]
    have := (Real.log_le_iff_le_exp hμ_pos).mpr hTμ
    linarith
  apply le_antisymm
  · have h1 : H.toTests.s r ≤ H.toTests.cost ⟨T, hTeff, hTacc⟩ := H.toTests.minimum ⟨T, hTeff, hTacc⟩ hT_feas
    unfold finiteExp
    rw [hpeq]
    exact h1
  · set B_opt := H.toTests.best r
    have hBfeas := H.toTests.feasible r
    have hBne : B_opt.1 ≠ 0 := H.ne_zero_of_minAccept_pos B_opt.2.2
    have hBμ_pos : 0 < supportFunc H.B B_opt.1 := H.supportFunc_pos B_opt.2.1.1 hBne
    have hBμ : supportFunc H.B B_opt.1 ≤ Real.exp (-(n : ℝ) * r) := by
      rw [← Real.log_le_iff_le_exp hBμ_pos]
      have := (le_div_iff₀ hn_pos).mp hBfeas
      linarith
    have hle := hTmax B_opt.1 B_opt.2.1 hBμ
    have hlog := Real.log_le_log B_opt.2.2 hle
    unfold finiteExp Tests.s
    rw [hpeq]
    exact div_le_div_of_nonneg_right (neg_le_neg hlog) hn_pos.le

/-- **Lemma 1 (`lem:basic-sn`, Finite-Block Regularity and Saturation)**:
All three parts for `s_n(r) = finiteExp H.A H.B n r` and its Fenchel conjugate `s_n*(t)`. -/
theorem lemma1_basic_sn :
    (∀ r ≤ 0, finiteExp H.A H.B n r = 0) ∧
    (∀ r, 0 ≤ finiteExp H.A H.B n r ∧ finiteExp H.A H.B n r ≤ max r 0) ∧
    Monotone (finiteExp H.A H.B n) ∧
    LipschitzWith 1 (finiteExp H.A H.B n) ∧
    (∀ r, c₀ ≤ r → finiteExp H.A H.B n r = finiteExp H.A H.B n c₀ + (r - c₀)) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ r ∈ Set.Icc (0 : ℝ) c₀,
        fenchelConj (finiteExp H.A H.B n) t = t * r - finiteExp H.A H.B n r ∧
        ∀ x, t * x - finiteExp H.A H.B n x ≤ t * r - finiteExp H.A H.B n r) ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1, u ≤ v →
      0 ≤ fenchelConj (finiteExp H.A H.B n) v - fenchelConj (finiteExp H.A H.B n) u ∧
      fenchelConj (finiteExp H.A H.B n) v - fenchelConj (finiteExp H.A H.B n) u ≤ c₀ * (v - u)) := by
  have hfun : finiteExp H.A H.B n = H.toTests.s := funext fun r => (H.toTests_s_eq r).symm
  have hdual : fenchelConj (finiteExp H.A H.B n) = H.toTests.dual := by
    ext t; simp [fenchelConj, Tests.dual, hfun]
  rw [hdual, hfun]
  refine ⟨fun r hr => H.toTests.left_flat hr,
    fun r => H.toTests.bounds r,
    H.toTests.mono,
    H.toTests.lip,
    fun r hr => H.toTests.saturation hr,
    fun t ht => H.toTests.support ⟨ht.1.le, ht.2.le⟩,
    fun u hu v hv huv => H.toTests.dual_increment ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩ huv⟩

end BlockHypothesis

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
end
