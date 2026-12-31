import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem3SingletonPolar

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise
open Filter Topology

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-!
# Lemma 2: Universal 1/2-Hölder Polar Curve and Uniform Tilting Test

Formalizes Lemma 2 (`lem:holder-univ`) and Appendix B of `main.tex`:
- Part 1: Strong concavity of `F_ε(t, ω) = inf_{τ ∈ K} Tr(τ ω^t) - ε ‖ω‖_F²` on
  `K_ε = {ω ∈ B_{n₀}^∘ : ω ≥ ε I}`, uniqueness of the maximizer `ω_ε(t)`, `ω_ε(0) = ε I`,
  and the universal `1/2`-Hölder bound `‖ω_ε(t) - ω_ε(t')‖_F ≤ √((L_{n₀,ε} / ε) |t - t'|)`.
- Part 2: Universal `(1+δ)`-adic spectral binning, IVT slope matching, and 3-case
  non-i.i.d. Chebyshev exponential tilting yielding a universal test `T_{m n₀}^{univ}(r)`
  with threshold `m₀(ε, n₀, d, c₀)` independent of `K` and `r > 0`.
-/

/-- Regularized polar set `K_ε = {ω ∈ B^∘ : ε I ≤ ω}`. -/
def regPolarSet {D : ℕ} (B : Set (Matrix (Fin D) (Fin D) ℂ)) (ε : ℝ) :
    Set (Matrix (Fin D) (Fin D) ℂ) :=
  { ω ∈ posPolar B | ((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) ≤ ω }

/-- The Lipschitz constant `L_{n₀, ε} = e^{n₀ c₀} max(n₀ c₀, log(1/ε))`. -/
def holderL (n₀ : ℕ) (c₀ ε : ℝ) : ℝ :=
  Real.exp ((n₀ : ℝ) * c₀) * max ((n₀ : ℝ) * c₀) (Real.log (1 / ε))

/-- The regularized polar functional `F_ε(t, ω) = inf_{τ ∈ K} Tr(τ ω^t) - ε ‖ω‖_F²`. -/
def regPolarObj {D : ℕ} (K : Set (Matrix (Fin D) (Fin D) ℂ)) (ε t : ℝ)
    (ω : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  sInf ((fun τ => trReal τ (matRpow ω t)) '' K) - ε * frobNormSq ω

/-- The single-block polar exponent `Φ_{n₀}(K, B; t) = (1 / n₀) log sup_{ω ∈ B^∘} inf_{τ ∈ K} Tr(τ ω^t)`. -/
def blockPhi {D : ℕ} (n₀ : ℕ) (K B : Set (Matrix (Fin D) (Fin D) ℂ)) (t : ℝ) : ℝ :=
  (1 / (n₀ : ℝ)) * Real.log (sSup ((fun ω => sInf ((fun τ => trReal τ (matRpow ω t)) '' K)) '' posPolar B))

/-- Single-block Hoeffding anti-divergence `H_{n₀}(K, B; r) = sup_{t ∈ (0, 1)} (t r - Φ_{n₀}(K, B; t))`. -/
def blockHoeffding {D : ℕ} (n₀ : ℕ) (K B : Set (Matrix (Fin D) (Fin D) ℂ)) (r : ℝ) : ℝ :=
  sSup ((fun t => t * r - blockPhi n₀ K B t) '' Set.Ioo (0 : ℝ) 1)

/-! ### Helper Lemmas: Spectral & Frobenius Inequalities -/

/-- For Hermitian `A`, `A ≤ √(frobNormSq A) • 1`. -/
lemma hermitian_le_sqrt_frobNormSq {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : A.IsHermitian) :
    A ≤ (((Real.sqrt (frobNormSq A) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) := by
  set M := Real.sqrt (frobNormSq A)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_smul_real Matrix.PosSemidef.one hM_nn).isHermitian.sub hA, fun x => ?_⟩
  have hHerm_im : (star x ⬝ᵥ A.mulVec x).im = 0 := by
    have hconj : star (star x ⬝ᵥ A.mulVec x) = star x ⬝ᵥ A.mulVec x := by
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : star (A j i) = A i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) j
      rw [hij]; ring
    exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
  have h_norm_le : ‖star x ⬝ᵥ A.mulVec x‖ ≤ M * (∑ i : Fin D, ‖x i‖ ^ 2) := by
    have h1 : ‖star x ⬝ᵥ A.mulVec x‖ ≤ ∑ i : Fin D, ∑ j : Fin D, ‖A i j‖ * (‖x i‖ * ‖x j‖) := by
      calc ‖star x ⬝ᵥ A.mulVec x‖
          = ‖∑ i : Fin D, ∑ j : Fin D, star (x i) * (A i j * x j)‖ := by
            congr 1; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
        _ ≤ ∑ i : Fin D, ‖∑ j : Fin D, star (x i) * (A i j * x j)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin D, ∑ j : Fin D, ‖star (x i) * (A i j * x j)‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
        _ = ∑ i : Fin D, ∑ j : Fin D, ‖A i j‖ * (‖x i‖ * ‖x j‖) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, norm_mul, norm_star]; ring
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin D × Fin D))
      (fun p => ‖A p.1 p.2‖) (fun p => ‖x p.1‖ * ‖x p.2‖)
    have hsum1 : ∑ p : Fin D × Fin D, ‖A p.1 p.2‖ * (‖x p.1‖ * ‖x p.2‖) =
        ∑ i : Fin D, ∑ j : Fin D, ‖A i j‖ * (‖x i‖ * ‖x j‖) := Fintype.sum_prod_type _
    have hsum2 : ∑ p : Fin D × Fin D, ‖A p.1 p.2‖ ^ 2 = frobNormSq A := Fintype.sum_prod_type _
    have hsum3 : ∑ p : Fin D × Fin D, (‖x p.1‖ * ‖x p.2‖) ^ 2 = (∑ i : Fin D, ‖x i‖ ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum1, hsum2, hsum3, Real.sqrt_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hcs
    exact le_trans h1 hcs
  have hre_le : (star x ⬝ᵥ A.mulVec x).re ≤ M * (∑ i : Fin D, ‖x i‖ ^ 2) :=
    le_trans (Complex.re_le_norm _) h_norm_le
  have hlhs : star x ⬝ᵥ (((M : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - A).mulVec x =
      (((M * ∑ i : Fin D, ‖x i‖ ^ 2 - (star x ⬝ᵥ A.mulVec x).re : ℝ) : ℂ)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hxx : star x ⬝ᵥ x = ((∑ i : Fin D, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Complex.ofReal_sum, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hxx, ← Complex.ofReal_mul]
    apply Complex.ext
    · simp
    · simp [hHerm_im]
  rw [hlhs, Complex.nonneg_iff]
  exact ⟨by rw [Complex.ofReal_re]; linarith, by rw [Complex.ofReal_im]⟩

lemma matRpow_zero_of_posDef {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ} (hA : A.PosDef) :
    matRpow A 0 = 1 := by
  classical
  simp only [matRpow, hA.isHermitian, ↓reduceDIte]
  have hdiag : Matrix.diagonal (fun i : Fin D =>
      ((if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ (0 : ℝ) : ℝ) : ℂ)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hpos)),
        Real.rpow_zero, Complex.ofReal_one]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hdiag, Matrix.mul_one]
  exact Unitary.coe_mul_star_self _

lemma posDef_of_ge_smul_one {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) ≤ A) : A.PosDef := by
  have hsub : (A - ((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)).PosSemidef := Matrix.le_iff.mp h
  have hε1 : (((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)).PosDef := posDef_smul_one hε
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by
    have h1 : A = (A - ((ε : ℝ) : ℂ) • 1) + ((ε : ℝ) : ℂ) • 1 := by ext i j; simp
    rw [h1]; exact hsub.isHermitian.add hε1.isHermitian, fun x hx => ?_⟩
  have h1 : star x ⬝ᵥ A.mulVec x =
      star x ⬝ᵥ (A - ((ε : ℝ) : ℂ) • 1).mulVec x + star x ⬝ᵥ (((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)).mulVec x := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, sub_add_cancel]
  rw [h1]
  have ha := Complex.nonneg_iff.mp (hsub.dotProduct_mulVec_nonneg x)
  have hb := Complex.pos_iff.mp (hε1.dotProduct_mulVec_pos hx)
  rw [Complex.pos_iff]
  exact ⟨by rw [Complex.add_re]; linarith [ha.1, hb.1],
    by rw [Complex.add_im, ← ha.2, ← hb.2, add_zero]⟩

/-- For `lam ∈ [ε, M]` with `0 < ε ≤ 1 ≤ M`, `t ↦ lam^t` on `[0, 1]` is Lipschitz with constant
`M * max(log M, log(1/ε))`. -/
lemma rpow_lipschitz_on_Icc {ε M : ℝ} (hε0 : 0 < ε) (_hε1 : ε ≤ 1) (hM1 : 1 ≤ M)
    {lam : ℝ} (hlam_lo : ε ≤ lam) (hlam_hi : lam ≤ M) {t t' : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1) :
    |lam ^ t - lam ^ t'| ≤ M * max (Real.log M) (Real.log (1 / ε)) * |t - t'| := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le hε0 hlam_lo
  have hderiv : ∀ s ∈ Set.Icc (min t t') (max t t'),
      HasDerivAt (fun u : ℝ => lam ^ u) (lam ^ s * Real.log lam) s := fun s _ => by
    have heq : (fun u : ℝ => lam ^ u) = fun u : ℝ => Real.exp (Real.log lam * u) :=
      funext fun u => Real.rpow_def_of_pos hlam_pos u
    rw [heq]
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (Real.log lam * u))
        (Real.exp (Real.log lam * s) * (Real.log lam * 1)) s :=
      (Real.hasDerivAt_exp (Real.log lam * s)).comp s ((hasDerivAt_id s).const_mul (Real.log lam))
    simpa [Real.rpow_def_of_pos hlam_pos, mul_one] using h1
  have hbound : ∀ s ∈ Set.Icc (min t t') (max t t'),
      ‖lam ^ s * Real.log lam‖ ≤ M * max (Real.log M) (Real.log (1 / ε)) := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans (le_min ht.1 ht'.1) hs.1
    have hs1 : s ≤ 1 := le_trans hs.2 (max_le ht.2 ht'.2)
    have hpow_le : lam ^ s ≤ M := by
      calc lam ^ s ≤ M ^ s := Real.rpow_le_rpow hlam_pos.le hlam_hi hs0
        _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hs1
        _ = M := Real.rpow_one M
    have hlog_le : |Real.log lam| ≤ max (Real.log M) (Real.log (1 / ε)) := by
      rw [abs_le]
      constructor
      · have : Real.log ε ≤ Real.log lam := Real.log_le_log hε0 hlam_lo
        have h1 : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
        linarith [le_max_right (Real.log M) (Real.log (1 / ε))]
      · exact le_trans (Real.log_le_log hlam_pos hlam_hi) (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hlam_pos.le s)]
    exact mul_le_mul hpow_le hlog_le (abs_nonneg _) (by linarith)
  have hconv : Convex ℝ (Set.Icc (min t t') (max t t')) := convex_Icc _ _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hderiv s hs).hasDerivWithinAt) hbound hconv
    ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  simpa [Real.norm_eq_abs] using hmvt

/-! ### Part 1: Universal `1/2`-Hölder Polar Curve (`lem:holder-univ` Part 1) -/

/-- `posPolar H.B` is convex and compact. -/
lemma posPolar_convex_compact {D n₀ : ℕ} {c₀ : ℝ} (H : BlockHypothesis D n₀ c₀) :
    Convex ℝ (posPolar H.B) ∧ IsCompact (posPolar H.B) := by
  constructor
  · intro ω₁ hω₁ ω₂ hω₂ a b ha hb hab
    refine ⟨(posSemidef_smul_real hω₁.1 ha).add (posSemidef_smul_real hω₂.1 hb), ?_⟩
    unfold supportFunc
    refine csSup_le (H.hB_ne.image _) ?_
    rintro _ ⟨σ, hσ, rfl⟩
    have hsmul : ∀ (r : ℝ) (M : Matrix (Fin D) (Fin D) ℂ), r • M = ((r : ℝ) : ℂ) • M := fun _ _ => rfl
    rw [trReal_add_left, hsmul a ω₁, hsmul b ω₂, trReal_smul_left, trReal_smul_left]
    have hbdd1 : BddAbove (trReal ω₁ '' H.B) := (H.hB_comp.image (continuous_trReal_right ω₁)).bddAbove
    have hbdd2 : BddAbove (trReal ω₂ '' H.B) := (H.hB_comp.image (continuous_trReal_right ω₂)).bddAbove
    have h1 : trReal ω₁ σ ≤ 1 := le_trans (le_csSup hbdd1 ⟨σ, hσ, rfl⟩) hω₁.2
    have h2 : trReal ω₂ σ ≤ 1 := le_trans (le_csSup hbdd2 ⟨σ, hσ, rfl⟩) hω₂.2
    nlinarith
  · -- Closed + bounded in finite-dimensional `Matrix (Fin D) (Fin D) ℂ`!
    have hclosed : IsClosed (posPolar H.B) := by
      have h1 : IsClosed {ω : Matrix (Fin D) (Fin D) ℂ | ω.PosSemidef} := by
        have heq : {ω : Matrix (Fin D) (Fin D) ℂ | ω.PosSemidef} =
            {ω | (0 : Matrix (Fin D) (Fin D) ℂ) ≤ ω} := by
          ext ω; exact Matrix.nonneg_iff_posSemidef.symm
        rw [heq]; exact isClosed_Ici
      have h2 : IsClosed {ω : Matrix (Fin D) (Fin D) ℂ | supportFunc H.B ω ≤ 1} := by
        have heq : {ω : Matrix (Fin D) (Fin D) ℂ | supportFunc H.B ω ≤ 1} =
            ⋂ σ ∈ H.B, {ω | trReal ω σ ≤ 1} := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_iInter]
          constructor
          · intro h σ hσ
            have hbdd : BddAbove (trReal ω '' H.B) := (H.hB_comp.image (continuous_trReal_right ω)).bddAbove
            exact le_trans (le_csSup hbdd ⟨σ, hσ, rfl⟩) h
          · intro h; exact csSup_le (H.hB_ne.image _) (by rintro _ ⟨σ, hσ, rfl⟩; exact h σ hσ)
        rw [heq]
        exact isClosed_biInter fun σ _ => isClosed_le (continuous_trReal_left σ) continuous_const
      exact h1.inter h2
    have hbdd : Bornology.IsBounded (posPolar H.B) := by
      have hsub : posPolar H.B ⊆
          (fun M : Matrix (Fin D) (Fin D) ℂ => ((Real.exp ((n₀ : ℝ) * c₀) : ℝ) : ℂ) • M) '' EffectSet D := by
        intro ω hω
        refine ⟨((Real.exp (-((n₀ : ℝ) * c₀)) : ℝ) : ℂ) • ω, ?_, ?_⟩
        · refine ⟨posSemidef_smul_real hω.1 (Real.exp_pos _).le, ?_⟩
          rw [Matrix.le_iff]
          have hdiff := Matrix.le_iff.mp (le_exp_c0_of_mem_posPolar H hω)
          have hsc := posSemidef_smul_real hdiff (Real.exp_pos (-((n₀ : ℝ) * c₀))).le
          rw [smul_sub, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
            Real.exp_zero, Complex.ofReal_one, one_smul] at hsc
          exact hsc
        · dsimp only
          rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, Complex.ofReal_one, one_smul]
      have hcont_smul : Continuous (fun M : Matrix (Fin D) (Fin D) ℂ =>
          ((Real.exp ((n₀ : ℝ) * c₀) : ℝ) : ℂ) • M) := by fun_prop
      exact ((effectSet_isCompact D).image hcont_smul).isBounded.subset hsub
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- `regPolarSet H.B ε` is nonempty, convex, and compact when `0 < ε ≤ 1`. -/
lemma regPolarSet_props {D n₀ : ℕ} {c₀ ε : ℝ}
    (H : BlockHypothesis D n₀ c₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (regPolarSet H.B ε).Nonempty ∧ Convex ℝ (regPolarSet H.B ε) ∧ IsCompact (regPolarSet H.B ε) := by
  have h1_mem := one_mem_posPolar H
  have hε_mem : ((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) ∈ regPolarSet H.B ε := by
    refine ⟨⟨posSemidef_smul_real Matrix.PosSemidef.one hε0.le, ?_⟩, le_rfl⟩
    rw [supportFunc_smul H.hB_ne H.hB_comp hε0.le]
    nlinarith [h1_mem.2]
  obtain ⟨hconv_pol, hcomp_pol⟩ := posPolar_convex_compact H
  refine ⟨⟨_, hε_mem⟩, ?_, ?_⟩
  · intro ω₁ hω₁ ω₂ hω₂ a b ha hb hab
    refine ⟨hconv_pol hω₁.1 hω₂.1 ha hb hab, ?_⟩
    rw [Matrix.le_iff]
    have hEq : a • ω₁ + b • ω₂ - ((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
        ((a : ℝ) : ℂ) • (ω₁ - ((ε : ℝ) : ℂ) • 1) + ((b : ℝ) : ℂ) • (ω₂ - ((ε : ℝ) : ℂ) • 1) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul]
      have hab' : ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) = 1 := by exact_mod_cast hab
      linear_combination (1 : Matrix (Fin D) (Fin D) ℂ) i j * (ε : ℂ) * hab'
    rw [hEq]
    exact (posSemidef_smul_real (Matrix.le_iff.mp hω₁.2) ha).add
      (posSemidef_smul_real (Matrix.le_iff.mp hω₂.2) hb)
  · exact hcomp_pol.inter_right isClosed_Ici

/-- Continuity of `ω ↦ inf_{τ ∈ K} Tr(τ ω^t)` on `regPolarSet H.B ε` for every `t ∈ [0, 1]`,
proved via Löwner–Heinz and `hermitian_le_sqrt_frobNormSq`. -/
lemma continuousOn_inf_trReal_matRpow {D n₀ : ℕ} {c₀ ε t : ℝ}
    (H : BlockHypothesis D n₀ c₀) (hε0 : 0 < ε) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {K : Set (Matrix (Fin D) (Fin D) ℂ)} (hK_ne : K.Nonempty) (hK_sub : K ⊆ DensitySet D) :
    ContinuousOn (fun ω => sInf ((fun τ => trReal τ (matRpow ω t)) '' K)) (regPolarSet H.B ε) := by
  intro ω₀ hω₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro δ hδ
  have hω₀_pd : ω₀.PosDef := posDef_of_ge_smul_one hε0 hω₀.2
  have hg_nn : 0 ≤ sInf ((fun τ => trReal τ (matRpow ω₀ t)) '' K) :=
    le_csInf (hK_ne.image _) (by rintro _ ⟨τ, hτ, rfl⟩; exact trReal_nonneg (hK_sub hτ).1 (matRpow_posSemidef _ _))
  set M₀ : ℝ := sInf ((fun τ => trReal τ (matRpow ω₀ t)) '' K) + 1
  have hM₀_pos : 0 < M₀ := by linarith
  set η : ℝ := min (1 / 2) (δ / (2 * M₀))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ (by positivity))
  set r : ℝ := (ε * η) / ((D : ℝ) + 1)
  have hr_pos : 0 < r := div_pos (mul_pos hε0 hη_pos) (by positivity)
  have hopen : IsOpen {ω : Matrix (Fin D) (Fin D) ℂ | ∀ i j, ‖(ω - ω₀) i j‖ < r} := by
    have heq : {ω : Matrix (Fin D) (Fin D) ℂ | ∀ i j, ‖(ω - ω₀) i j‖ < r} =
        ⋂ i : Fin D, ⋂ j : Fin D, {ω | ‖(ω - ω₀) i j‖ < r} := by ext ω; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact isOpen_lt (by fun_prop) continuous_const
  have hmem_nhds : regPolarSet H.B ε ∩ {ω : Matrix (Fin D) (Fin D) ℂ | ∀ i j, ‖(ω - ω₀) i j‖ < r} ∈
      nhdsWithin ω₀ (regPolarSet H.B ε) :=
    inter_mem_nhdsWithin _ (hopen.mem_nhds (by show ∀ i j, ‖(ω₀ - ω₀) i j‖ < r; intro i j; simpa using hr_pos))
  filter_upwards [hmem_nhds] with ω ⟨hω, hdist⟩
  have hfrob : Real.sqrt (frobNormSq (ω - ω₀)) ≤ ε * η := by
    have hsq : frobNormSq (ω - ω₀) ≤ (ε * η) ^ 2 := by
      have hcard : (∑ _i : Fin D, ∑ _j : Fin D, r ^ 2 : ℝ) = ((D : ℝ) ^ 2) * r ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]; ring
      calc frobNormSq (ω - ω₀)
          = ∑ i : Fin D, ∑ j : Fin D, ‖(ω - ω₀) i j‖ ^ 2 := rfl
        _ ≤ ∑ _i : Fin D, ∑ _j : Fin D, r ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact sq_le_sq' (by linarith [norm_nonneg ((ω - ω₀) i j)]) (hdist i j).le
        _ = ((D : ℝ) ^ 2) * r ^ 2 := hcard
        _ ≤ (((D : ℝ) + 1) ^ 2) * r ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            nlinarith [Nat.cast_nonneg (α := ℝ) D]
        _ = (ε * η) ^ 2 := by
            simp only [r]; field_simp [(by positivity : (D : ℝ) + 1 ≠ 0)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have h1 : ω ≤ ((1 + η : ℝ) : ℂ) • ω₀ := by
    rw [Matrix.le_iff]
    have ha := Matrix.le_iff.mp (hermitian_le_sqrt_frobNormSq (hω.1.1.isHermitian.sub hω₀.1.1.isHermitian))
    have hb : (((ε * η : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - (ω - ω₀)).PosSemidef := by
      have hdiff : ((ε * η : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - (ω - ω₀) =
          (((ε * η - Real.sqrt (frobNormSq (ω - ω₀)) : ℝ) : ℂ) • 1) +
          (((Real.sqrt (frobNormSq (ω - ω₀)) : ℝ) : ℂ) • 1 - (ω - ω₀)) := by
        simp only [Complex.ofReal_sub, sub_smul]; abel
      rw [hdiff]; exact (posSemidef_smul_real Matrix.PosSemidef.one (by linarith)).add ha
    have hc : (((η : ℝ) : ℂ) • ω₀ - ((ε * η : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)).PosSemidef := by
      have hEq : ((η : ℝ) : ℂ) • ω₀ - ((ε * η : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
          ((η : ℝ) : ℂ) • (ω₀ - ((ε : ℝ) : ℂ) • 1) := by
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul, mul_comm]
      rw [hEq]; exact posSemidef_smul_real (Matrix.le_iff.mp hω₀.2) hη_pos.le
    have hsum : ((1 + η : ℝ) : ℂ) • ω₀ - ω =
        (((η : ℝ) : ℂ) • ω₀ - ((ε * η : ℝ) : ℂ) • 1) + (((ε * η : ℝ) : ℂ) • 1 - (ω - ω₀)) := by
      simp only [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]; abel
    rw [hsum]; exact hc.add hb
  have h2 : ω₀ ≤ ((1 + η : ℝ) : ℂ) • ω := by
    rw [Matrix.le_iff]
    have hfrob' : Real.sqrt (frobNormSq (ω₀ - ω)) ≤ ε * η := by
      have heq : frobNormSq (ω₀ - ω) = frobNormSq (ω - ω₀) := by
        simp only [frobNormSq, Matrix.sub_apply]; refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]
      rwa [heq]
    have ha := Matrix.le_iff.mp (hermitian_le_sqrt_frobNormSq (hω₀.1.1.isHermitian.sub hω.1.1.isHermitian))
    have hb : (((ε * η : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - (ω₀ - ω)).PosSemidef := by
      have hdiff : ((ε * η : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - (ω₀ - ω) =
          (((ε * η - Real.sqrt (frobNormSq (ω₀ - ω)) : ℝ) : ℂ) • 1) +
          (((Real.sqrt (frobNormSq (ω₀ - ω)) : ℝ) : ℂ) • 1 - (ω₀ - ω)) := by
        simp only [Complex.ofReal_sub, sub_smul]; abel
      rw [hdiff]; exact (posSemidef_smul_real Matrix.PosSemidef.one (by linarith)).add ha
    have hc : (((η : ℝ) : ℂ) • ω - ((ε * η : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)).PosSemidef := by
      have hEq : ((η : ℝ) : ℂ) • ω - ((ε * η : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
          ((η : ℝ) : ℂ) • (ω - ((ε : ℝ) : ℂ) • 1) := by
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul, mul_comm]
      rw [hEq]; exact posSemidef_smul_real (Matrix.le_iff.mp hω.2) hη_pos.le
    have hsum : ((1 + η : ℝ) : ℂ) • ω - ω₀ =
        (((η : ℝ) : ℂ) • ω - ((ε * η : ℝ) : ℂ) • 1) + (((ε * η : ℝ) : ℂ) • 1 - (ω₀ - ω)) := by
      simp only [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]; abel
    rw [hsum]; exact hc.add hb
  have hpow1 : matRpow ω t ≤ (((1 + η) ^ t : ℝ) : ℂ) • matRpow ω₀ t := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [Real.rpow_zero, Complex.ofReal_one, one_smul,
        matRpow_zero_of_posDef hω₀_pd, matRpow_zero_of_posDef (posDef_of_ge_smul_one hε0 hω.2)]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · rw [Real.rpow_one, matRpow_one hω₀.1.1, matRpow_one hω.1.1]; exact h1
      · have hlh := loewner_heinz hω.1.1 (posSemidef_smul_real hω₀.1.1 (by linarith)) h1 ht_pos ht_lt
        rwa [matRpow_smul hω₀.1.1 (by linarith : 0 < 1 + η) ht_pos ht_lt] at hlh
  have hpow2 : matRpow ω₀ t ≤ (((1 + η) ^ t : ℝ) : ℂ) • matRpow ω t := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [Real.rpow_zero, Complex.ofReal_one, one_smul,
        matRpow_zero_of_posDef hω₀_pd, matRpow_zero_of_posDef (posDef_of_ge_smul_one hε0 hω.2)]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · rw [Real.rpow_one, matRpow_one hω₀.1.1, matRpow_one hω.1.1]; exact h2
      · have hlh := loewner_heinz hω₀.1.1 (posSemidef_smul_real hω.1.1 (by linarith)) h2 ht_pos ht_lt
        rwa [matRpow_smul hω.1.1 (by linarith : 0 < 1 + η) ht_pos ht_lt] at hlh
  have hbdd_ω : BddBelow ((fun τ => trReal τ (matRpow ω t)) '' K) :=
    ⟨0, by rintro _ ⟨τ, hτ, rfl⟩; exact trReal_nonneg (hK_sub hτ).1 (matRpow_posSemidef _ _)⟩
  have hbdd_ω₀ : BddBelow ((fun τ => trReal τ (matRpow ω₀ t)) '' K) :=
    ⟨0, by rintro _ ⟨τ, hτ, rfl⟩; exact trReal_nonneg (hK_sub hτ).1 (matRpow_posSemidef _ _)⟩
  have hle_up : sInf ((fun τ => trReal τ (matRpow ω t)) '' K) ≤
      (1 + η) ^ t * sInf ((fun τ => trReal τ (matRpow ω₀ t)) '' K) := by
    rw [← div_le_iff₀' (Real.rpow_pos_of_pos (by linarith) t)]
    refine le_csInf (hK_ne.image _) ?_
    rintro _ ⟨τ, hτ, rfl⟩
    rw [div_le_iff₀' (Real.rpow_pos_of_pos (by linarith) t)]
    have htr := trReal_mono_right (hK_sub hτ).1 hpow1
    rw [trReal_smul_right] at htr
    exact le_trans (csInf_le hbdd_ω ⟨τ, hτ, rfl⟩) htr
  have hle_dn : sInf ((fun τ => trReal τ (matRpow ω₀ t)) '' K) ≤
      (1 + η) ^ t * sInf ((fun τ => trReal τ (matRpow ω t)) '' K) := by
    rw [← div_le_iff₀' (Real.rpow_pos_of_pos (by linarith) t)]
    refine le_csInf (hK_ne.image _) ?_
    rintro _ ⟨τ, hτ, rfl⟩
    rw [div_le_iff₀' (Real.rpow_pos_of_pos (by linarith) t)]
    have htr := trReal_mono_right (hK_sub hτ).1 hpow2
    rw [trReal_smul_right] at htr
    exact le_trans (csInf_le hbdd_ω₀ ⟨τ, hτ, rfl⟩) htr
  have hpow_le : (1 + η) ^ t ≤ 1 + η :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ht.2) (by rw [Real.rpow_one])
  have hη_le : η * M₀ ≤ δ / 2 := by
    have : η ≤ δ / (2 * M₀) := min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_right this hM₀_pos.le
    have h2 : δ / (2 * M₀) * M₀ = δ / 2 := by field_simp [hM₀_pos.ne']
    linarith
  have hgω_nn : 0 ≤ sInf ((fun τ => trReal τ (matRpow ω t)) '' K) :=
    le_csInf (hK_ne.image _) (by rintro _ ⟨τ, hτ, rfl⟩; exact trReal_nonneg (hK_sub hτ).1 (matRpow_posSemidef _ _))
  rw [Real.dist_eq, abs_lt]
  have hup_diff : sInf ((fun τ => trReal τ (matRpow ω t)) '' K) -
      sInf ((fun τ => trReal τ (matRpow ω₀ t)) '' K) ≤ η * sInf ((fun τ => trReal τ (matRpow ω₀ t)) '' K) := by
    nlinarith
  have hdn_diff : sInf ((fun τ => trReal τ (matRpow ω₀ t)) '' K) -
      sInf ((fun τ => trReal τ (matRpow ω t)) '' K) ≤ η * sInf ((fun τ => trReal τ (matRpow ω t)) '' K) := by
    nlinarith
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  constructor <;> nlinarith

/-- **Lemma 2, Part 1 (`lem:holder-univ`):**
For every nonempty convex compact `K ⊆ DensitySet D` and every `t ∈ [0, 1]`,
`F_ε(t, ·)` has a unique maximizer `ω_ε(t) ∈ regPolarSet H.B ε`, satisfying `ω_ε(0) = ε I`
and the universal `1/2`-Hölder bound
`‖ω_ε(t) - ω_ε(t')‖_F ≤ √((L_{n₀,ε} / ε) |t - t'|)` with `L_{n₀,ε}` independent of `K`. -/
theorem lemma2_part1_holder_curve {D n₀ : ℕ} {c₀ ε : ℝ}
    (H : BlockHypothesis D n₀ c₀) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (K : Set (Matrix (Fin D) (Fin D) ℂ)) (hK_ne : K.Nonempty) (hK_sub : K ⊆ DensitySet D) :
    ∃ ω_curve : ℝ → Matrix (Fin D) (Fin D) ℂ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ω_curve t ∈ regPolarSet H.B ε ∧
        (∀ ω ∈ regPolarSet H.B ε, regPolarObj K ε t ω ≤ regPolarObj K ε t (ω_curve t) -
          ε * frobNormSq (ω - ω_curve t))) ∧
      ω_curve 0 = ((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
        Real.sqrt (frobNormSq (ω_curve t - ω_curve t')) ≤
          Real.sqrt ((holderL n₀ c₀ ε / ε) * |t - t'|)) := by
  have hc₀ : 0 ≤ c₀ := H.hc₀
  obtain ⟨hKε_ne, hKε_conv, hKε_comp⟩ := regPolarSet_props H hε0 (by linarith)
  have hg_conc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ω₁ ∈ regPolarSet H.B ε, ∀ ω₂ ∈ regPolarSet H.B ε,
      ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        (1 - θ) * sInf ((fun τ => trReal τ (matRpow ω₁ t)) '' K) +
          θ * sInf ((fun τ => trReal τ (matRpow ω₂ t)) '' K) ≤
        sInf ((fun τ => trReal τ (matRpow ((1 - θ) • ω₁ + θ • ω₂) t)) '' K) := by
    intro t ht ω₁ hω₁ ω₂ hω₂ θ hθ
    refine le_csInf (hK_ne.image _) ?_
    rintro _ ⟨τ, hτ, rfl⟩
    have hbdd1 : BddBelow ((fun τ => trReal τ (matRpow ω₁ t)) '' K) :=
      ⟨0, by rintro _ ⟨τ', hτ', rfl⟩; exact trReal_nonneg (hK_sub hτ').1 (matRpow_posSemidef _ _)⟩
    have hbdd2 : BddBelow ((fun τ => trReal τ (matRpow ω₂ t)) '' K) :=
      ⟨0, by rintro _ ⟨τ', hτ', rfl⟩; exact trReal_nonneg (hK_sub hτ').1 (matRpow_posSemidef _ _)⟩
    have h1 := csInf_le hbdd1 ⟨τ, hτ, rfl⟩
    have h2 := csInf_le hbdd2 ⟨τ, hτ, rfl⟩
    have hcomb_mem : (1 - θ) • ω₁ + θ • ω₂ ∈ regPolarSet H.B ε :=
      hKε_conv hω₁ hω₂ (by linarith [hθ.2]) hθ.1.le (by ring)
    have hoc : ((1 - θ : ℝ) : ℂ) • matRpow ω₁ t + ((θ : ℝ) : ℂ) • matRpow ω₂ t ≤
        matRpow ((1 - θ) • ω₁ + θ • ω₂) t := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [matRpow_zero_of_posDef (posDef_of_ge_smul_one hε0 hcomb_mem.2),
          matRpow_zero_of_posDef (posDef_of_ge_smul_one hε0 hω₁.2),
          matRpow_zero_of_posDef (posDef_of_ge_smul_one hε0 hω₂.2),
          ← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
      · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
        · rw [matRpow_one hcomb_mem.1.1, matRpow_one hω₁.1.1, matRpow_one hω₂.1.1]
          exact le_rfl
        · exact matRpow_operator_concave hω₁.1.1 hω₂.1.1 ht_pos ht_lt hθ.1.le hθ.2.le
    have htr := trReal_mono_right (hK_sub hτ).1 hoc
    rw [trReal_add_right, trReal_smul_right, trReal_smul_right] at htr
    nlinarith [hθ.1, hθ.2]
  have hex_max : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ ω_star ∈ regPolarSet H.B ε,
      ∀ ω ∈ regPolarSet H.B ε, regPolarObj K ε t ω ≤ regPolarObj K ε t ω_star -
        ε * frobNormSq (ω - ω_star) := by
    intro t ht
    have hfrob_cont : Continuous (fun ω : Matrix (Fin D) (Fin D) ℂ => frobNormSq ω) := by
      unfold frobNormSq; fun_prop
    have hcont : ContinuousOn (regPolarObj K ε t) (regPolarSet H.B ε) :=
      (continuousOn_inf_trReal_matRpow H hε0 ht hK_ne hK_sub).sub
        (continuousOn_const.mul hfrob_cont.continuousOn)
    obtain ⟨ω_star, hω_star, hmax⟩ := hKε_comp.exists_isMaxOn hKε_ne hcont
    refine ⟨ω_star, hω_star, fun ω hω => ?_⟩
    have hθ_ineq : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        regPolarObj K ε t ω + ε * (1 - θ) * frobNormSq (ω - ω_star) ≤ regPolarObj K ε t ω_star := by
      intro θ hθ
      have hcomb_mem : (1 - θ) • ω_star + θ • ω ∈ regPolarSet H.B ε :=
        hKε_conv hω_star hω (by linarith [hθ.2]) hθ.1.le (by ring)
      have h1 : regPolarObj K ε t ((1 - θ) • ω_star + θ • ω) ≤ regPolarObj K ε t ω_star := hmax hcomb_mem
      have h2 := hg_conc t ht ω_star hω_star ω hω θ hθ
      have h3 : frobNormSq ((1 - θ) • ω_star + θ • ω) =
          (1 - θ) * frobNormSq ω_star + θ * frobNormSq ω - θ * (1 - θ) * frobNormSq (ω - ω_star) := by
        have h := frobNormSq_convex_comb ω_star ω θ
        have hfrob_sym : frobNormSq (ω_star - ω) = frobNormSq (ω - ω_star) := by
          simp only [frobNormSq, Matrix.sub_apply]; refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]
        rw [hfrob_sym] at h; exact h
      unfold regPolarObj at h1 ⊢
      have h4 : θ * (sInf ((fun τ => trReal τ (matRpow ω t)) '' K) - ε * frobNormSq ω +
          ε * (1 - θ) * frobNormSq (ω - ω_star)) ≤
          θ * (sInf ((fun τ => trReal τ (matRpow ω_star t)) '' K) - ε * frobNormSq ω_star) := by
        nlinarith [h1, h2, h3, hε0]
      exact le_of_mul_le_mul_left h4 hθ.1
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set θ : ℝ := min (1 / 2) (δ / (ε * frobNormSq (ω - ω_star) + 1))
    have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by norm_num) (div_pos hδ (by linarith [mul_nonneg hε0.le (frobNormSq_nonneg (ω - ω_star))])),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
    have hle := hθ_ineq θ hθ
    have hθ_bd : θ * (ε * frobNormSq (ω - ω_star) + 1) ≤ δ :=
      (le_div_iff₀ (by linarith [mul_nonneg hε0.le (frobNormSq_nonneg (ω - ω_star))])).mp (min_le_right _ _)
    nlinarith [hθ.1, frobNormSq_nonneg (ω - ω_star)]
  let ω_curve : ℝ → Matrix (Fin D) (Fin D) ℂ := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then (hex_max t ht).choose else 0
  have hcurve_prop : ∀ t ∈ Set.Icc (0 : ℝ) 1, ω_curve t ∈ regPolarSet H.B ε ∧
      ∀ ω ∈ regPolarSet H.B ε, regPolarObj K ε t ω ≤ regPolarObj K ε t (ω_curve t) -
        ε * frobNormSq (ω - ω_curve t) := by
    intro t ht; simp only [ω_curve, ht, ↓reduceDIte]; exact (hex_max t ht).choose_spec
  have h0_eq : ω_curve 0 = ((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hεI_mem : ((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) ∈ regPolarSet H.B ε := by
      refine ⟨⟨posSemidef_smul_real Matrix.PosSemidef.one hε0.le, ?_⟩, le_rfl⟩
      rw [supportFunc_smul H.hB_ne H.hB_comp hε0.le]; nlinarith [(one_mem_posPolar H).2]
    have hqg := (hcurve_prop 0 h0_mem).2 (((ε : ℝ) : ℂ) • 1) hεI_mem
    have hg0 : ∀ ω ∈ regPolarSet H.B ε, sInf ((fun τ => trReal τ (matRpow ω 0)) '' K) = 1 := by
      intro ω hω
      have hpd := posDef_of_ge_smul_one hε0 hω.2
      have himg : (fun τ => trReal τ (matRpow ω 0)) '' K = {1} := by
        ext x; constructor
        · rintro ⟨τ, hτ, rfl⟩; dsimp only; rw [matRpow_zero_of_posDef hpd, trReal_one_right, (hK_sub hτ).2]; simp
        · rintro rfl; obtain ⟨τ, hτ⟩ := hK_ne
          exact ⟨τ, hτ, by dsimp only; rw [matRpow_zero_of_posDef hpd, trReal_one_right, (hK_sub hτ).2]; simp⟩
      rw [himg, csInf_singleton]
    have hfrob_ge : frobNormSq (((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) ≤ frobNormSq (ω_curve 0) := by
      set Δ := ω_curve 0 - ((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)
      have hΔ : Δ.PosSemidef := Matrix.le_iff.mp (hcurve_prop 0 h0_mem).1.2
      have hω0_eq : ω_curve 0 = ((ε : ℝ) : ℂ) • 1 + Δ := by simp only [Δ]; abel
      rw [frobNormSq_eq_trReal, frobNormSq_eq_trReal, hω0_eq]
      have hHerm1 : (((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ))ᴴ = ((ε : ℝ) : ℂ) • 1 :=
        (posSemidef_smul_real Matrix.PosSemidef.one hε0.le).isHermitian.eq
      rw [Matrix.conjTranspose_add, hHerm1, hΔ.isHermitian.eq,
        trReal_add_left, trReal_add_right, trReal_add_right, trReal_comm Δ (((ε : ℝ) : ℂ) • 1)]
      have hcross : 0 ≤ trReal (((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) Δ :=
        trReal_nonneg (posSemidef_smul_real Matrix.PosSemidef.one hε0.le) hΔ
      have hsq : 0 ≤ trReal Δ Δ := trReal_nonneg hΔ hΔ
      linarith
    unfold regPolarObj at hqg
    rw [hg0 _ hεI_mem, hg0 _ (hcurve_prop 0 h0_mem).1] at hqg
    have hfrob0 : frobNormSq (((ε : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - ω_curve 0) = 0 :=
      le_antisymm (by nlinarith [frobNormSq_nonneg (((ε : ℝ) : ℂ) • 1 - ω_curve 0)])
        (frobNormSq_nonneg _)
    exact (sub_eq_zero.mp (frobNormSq_eq_zero_iff.mp hfrob0)).symm
  refine ⟨ω_curve, hcurve_prop, h0_eq, fun t ht t' ht' => ?_⟩
  have hg_lip : ∀ ω ∈ regPolarSet H.B ε,
      |sInf ((fun τ => trReal τ (matRpow ω t)) '' K) -
        sInf ((fun τ => trReal τ (matRpow ω t')) '' K)| ≤ holderL n₀ c₀ ε * |t - t'| := by
    intro ω hω
    have hω_hi := le_exp_c0_of_mem_posPolar H hω.1
    set L := holderL n₀ c₀ ε
    have hspec_bd : ∀ i : Fin D, ε ≤ hω.1.1.isHermitian.eigenvalues i ∧
        hω.1.1.isHermitian.eigenvalues i ≤ Real.exp ((n₀ : ℝ) * c₀) := by
      intro i
      set v : Fin D → ℂ := ⇑(hω.1.1.isHermitian.eigenvectorBasis i)
      have hv_norm : star v ⬝ᵥ v = 1 := by
        have hU := congrFun (congrFun (Unitary.coe_star_mul_self hω.1.1.isHermitian.eigenvectorUnitary) i) i
        simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply,
          Matrix.IsHermitian.eigenvectorUnitary_apply] at hU
        simpa [dotProduct, v, Pi.star_apply] using hU
      have hωv : ω.mulVec v = ((hω.1.1.isHermitian.eigenvalues i : ℝ) : ℂ) • v :=
        hω.1.1.isHermitian.mulVec_eigenvectorBasis i
      have hlo := Complex.nonneg_iff.mp ((Matrix.le_iff.mp hω.2).dotProduct_mulVec_nonneg v)
      have hhi := Complex.nonneg_iff.mp ((Matrix.le_iff.mp hω_hi).dotProduct_mulVec_nonneg v)
      rw [Matrix.sub_mulVec, dotProduct_sub, hωv, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, dotProduct_smul, hv_norm, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hlo hhi
      have hlo' : 0 ≤ hω.1.1.isHermitian.eigenvalues i - ε := by
        have h := hlo.1; rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h; exact h
      have hhi' : 0 ≤ Real.exp ((n₀ : ℝ) * c₀) - hω.1.1.isHermitian.eigenvalues i := by
        have h := hhi.1; rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h; exact h
      exact ⟨by linarith, by linarith⟩
    have hmat_diff : matRpow ω t - matRpow ω t' ≤ ((L * |t - t'| : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) ∧
        matRpow ω t' - matRpow ω t ≤ ((L * |t - t'| : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      classical
      set U : Matrix (Fin D) (Fin D) ℂ := ↑hω.1.1.isHermitian.eigenvectorUnitary
      have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hω.1.1.isHermitian.eigenvectorUnitary
      have hpow_eq : ∀ s : ℝ, matRpow ω s =
          U * Matrix.diagonal (fun i : Fin D => (((hω.1.1.isHermitian.eigenvalues i) ^ s : ℝ) : ℂ)) * Uᴴ := by
        intro s; simp only [matRpow, hω.1.1.isHermitian, ↓reduceDIte]
        congr 2; ext i j; by_cases hij : i = j
        · subst hij
          have hpos : 0 < hω.1.1.isHermitian.eigenvalues i := lt_of_lt_of_le hε0 (hspec_bd i).1
          simp [Matrix.diagonal_apply_eq, not_le.mpr hpos]
        · simp [Matrix.diagonal_apply_ne _ hij]
      have hbd_i : ∀ i : Fin D, |(hω.1.1.isHermitian.eigenvalues i) ^ t -
          (hω.1.1.isHermitian.eigenvalues i) ^ t'| ≤ L * |t - t'| := by
        intro i
        have h := rpow_lipschitz_on_Icc hε0 (by linarith) (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hc₀))
          (hspec_bd i).1 (hspec_bd i).2 ht ht'
        simpa [L, holderL, Real.log_exp] using h
      have hdiag_diff : ∀ (f : Fin D → ℝ), (∀ i, 0 ≤ f i) →
          (U * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) * Uᴴ).PosSemidef := fun f hf =>
        (Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨by simp [hf i], by simp⟩).mul_mul_conjTranspose_same U
      have h1_mat : ((L * |t - t'| : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
          U * Matrix.diagonal (fun _ : Fin D => ((L * |t - t'| : ℝ) : ℂ)) * Uᴴ := by
        rw [show Matrix.diagonal (fun _ : Fin D => ((L * |t - t'| : ℝ) : ℂ)) =
          ((L * |t - t'| : ℝ) : ℂ) • 1 by ext i j; by_cases h : i = j <;> simp [h],
          Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
      constructor
      · rw [Matrix.le_iff]
        have heq : ((L * |t - t'| : ℝ) : ℂ) • 1 - (matRpow ω t - matRpow ω t') =
            U * Matrix.diagonal (fun i => (((L * |t - t'| - ((hω.1.1.isHermitian.eigenvalues i) ^ t -
              (hω.1.1.isHermitian.eigenvalues i) ^ t') : ℝ) : ℂ))) * Uᴴ := by
          rw [h1_mat, hpow_eq t, hpow_eq t', ← Matrix.sub_mul, ← Matrix.mul_sub,
            ← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2; ext i j; by_cases h : i = j <;> simp [h]
        rw [heq]; exact hdiag_diff _ fun i => by linarith [(abs_le.mp (hbd_i i)).2]
      · rw [Matrix.le_iff]
        have heq : ((L * |t - t'| : ℝ) : ℂ) • 1 - (matRpow ω t' - matRpow ω t) =
            U * Matrix.diagonal (fun i => (((L * |t - t'| - ((hω.1.1.isHermitian.eigenvalues i) ^ t' -
              (hω.1.1.isHermitian.eigenvalues i) ^ t) : ℝ) : ℂ))) * Uᴴ := by
          rw [h1_mat, hpow_eq t, hpow_eq t', ← Matrix.sub_mul, ← Matrix.mul_sub,
            ← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2; ext i j; by_cases h : i = j <;> simp [h]
        rw [heq]; exact hdiag_diff _ fun i => by linarith [(abs_le.mp (hbd_i i)).1]
    have hbdd_t : BddBelow ((fun τ => trReal τ (matRpow ω t)) '' K) :=
      ⟨0, by rintro _ ⟨τ, hτ, rfl⟩; exact trReal_nonneg (hK_sub hτ).1 (matRpow_posSemidef _ _)⟩
    have hbdd_t' : BddBelow ((fun τ => trReal τ (matRpow ω t')) '' K) :=
      ⟨0, by rintro _ ⟨τ, hτ, rfl⟩; exact trReal_nonneg (hK_sub hτ).1 (matRpow_posSemidef _ _)⟩
    rw [abs_le]; constructor
    · have hle : sInf ((fun τ => trReal τ (matRpow ω t')) '' K) - L * |t - t'| ≤
          sInf ((fun τ => trReal τ (matRpow ω t)) '' K) := by
        refine le_csInf (hK_ne.image _) ?_; rintro _ ⟨τ, hτ, rfl⟩
        have h1 := trReal_mono_right (hK_sub hτ).1 hmat_diff.2
        rw [trReal_sub_right, trReal_smul_right, trReal_one_right, (hK_sub hτ).2,
          Complex.one_re, mul_one] at h1
        linarith [csInf_le hbdd_t' ⟨τ, hτ, rfl⟩]
      linarith
    · have hle : sInf ((fun τ => trReal τ (matRpow ω t)) '' K) - L * |t - t'| ≤
          sInf ((fun τ => trReal τ (matRpow ω t')) '' K) := by
        refine le_csInf (hK_ne.image _) ?_; rintro _ ⟨τ, hτ, rfl⟩
        have h1 := trReal_mono_right (hK_sub hτ).1 hmat_diff.1
        rw [trReal_sub_right, trReal_smul_right, trReal_one_right, (hK_sub hτ).2,
          Complex.one_re, mul_one] at h1
        linarith [csInf_le hbdd_t ⟨τ, hτ, rfl⟩]
      linarith
  have hqg1 := (hcurve_prop t ht).2 (ω_curve t') (hcurve_prop t' ht').1
  have hqg2 := (hcurve_prop t' ht').2 (ω_curve t) (hcurve_prop t ht).1
  have hfrob_sym : frobNormSq (ω_curve t' - ω_curve t) = frobNormSq (ω_curve t - ω_curve t') := by
    simp only [frobNormSq, Matrix.sub_apply]; refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]
  rw [hfrob_sym] at hqg1
  unfold regPolarObj at hqg1 hqg2
  have hlip1 := (abs_le.mp (hg_lip (ω_curve t) (hcurve_prop t ht).1)).2
  have hlip2 := (abs_le.mp (hg_lip (ω_curve t') (hcurve_prop t' ht').1)).1
  have h2ε : 2 * ε * frobNormSq (ω_curve t - ω_curve t') ≤ 2 * holderL n₀ c₀ ε * |t - t'| := by
    linarith
  have hfrob_le : frobNormSq (ω_curve t - ω_curve t') ≤ (holderL n₀ c₀ ε / ε) * |t - t'| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε0]; linarith
  exact Real.sqrt_le_sqrt hfrob_le

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
