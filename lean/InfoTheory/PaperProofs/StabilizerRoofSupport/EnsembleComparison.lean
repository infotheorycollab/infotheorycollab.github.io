import InfoTheory.PaperProofs.StabilizerRoofSupport.Pauli

/-!
# Theorem 1: Dimension-Independent Ensemble Comparison

Proves Theorem 1 (`thm:pair`) in full generality:
for any positive constant `K > 0` and any norm `N` on the real vector space of `n`-qubit
Hermitian matrices, the convex roof `C(ρ) = inf E[-K log₂ h(ψ)]` and norm-roof
`B(ρ) = -K log₂ (sup E[h(ψ)])` satisfy
  `0 ≤ C(ρ) - B(ρ) ≤ K log₂ 3`.
Specializing `N` to the normalized `ℓ_p` Pauli norm yields
  `0 ≤ C(ρ) - B(ρ) ≤ K log₂ 3` and `C^∞(ρ) = B^∞(ρ)`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.StabilizerRoof

/-- An arbitrary norm on the real vector space `selfAdjoint (QubitMat n)` of Hermitian matrices. -/
structure HermMatrixNorm (n : ℕ) where
  val : selfAdjoint (QubitMat n) → ℝ
  nonneg : ∀ A, 0 ≤ val A
  eq_zero : ∀ A, val A = 0 → A = 0
  smul : ∀ (c : ℝ) (A : selfAdjoint (QubitMat n)), val (c • A) = |c| * val A
  triangle : ∀ A B, val (A + B) ≤ val A + val B

/-- Pure-state projector packaged as an element of `selfAdjoint (QubitMat n)`. -/
def projHerm {n : ℕ} (ψ : QubitVec n) : selfAdjoint (QubitMat n) :=
  ⟨proj ψ, proj_isHermitian ψ⟩

/-- Density matrix packaged as an element of `selfAdjoint (QubitMat n)`. -/
def dmHerm {n : ℕ} (ρ : DensityMatrix n) : selfAdjoint (QubitMat n) :=
  ⟨ρ.mat, ρ.posSemidef.isHermitian⟩

lemma HermMatrixNorm.val_proj_pos {n : ℕ} (N : HermMatrixNorm n) (ψ : PureState n) :
    0 < N.val (projHerm ψ.vec) := by
  have hnn := N.nonneg (projHerm ψ.vec)
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have heq := N.eq_zero (projHerm ψ.vec) h0.symm
    have hmat : proj ψ.vec = 0 := congrArg Subtype.val heq
    have htr := congrArg Matrix.trace hmat
    rw [proj_trace, ψ.normSq_eq_one, Matrix.trace_zero] at htr
    norm_num at htr
  · exact hpos

/-- Convert a `HermMatrixNorm` into a `Seminorm ℝ` for Hahn-Banach. -/
def HermMatrixNorm.toSeminorm {n : ℕ} (N : HermMatrixNorm n) :
    Seminorm ℝ (selfAdjoint (QubitMat n)) where
  toFun := N.val
  map_zero' := by
    have h := N.smul 0 0
    simp at h
    exact h
  add_le' := N.triangle
  neg' A := by
    have h := N.smul (-1) A
    simpa using h
  smul' c A := by
    simpa [Real.norm_eq_abs] using N.smul c A

/-- Hahn-Banach supporting functional: for any nonzero Hermitian matrix `u`, there is a real
linear functional `ℓ` of dual norm at most 1 attaining `ℓ(u) = N.val u`. -/
lemma HermMatrixNorm.exists_supporting_functional {n : ℕ} (N : HermMatrixNorm n)
    (u : selfAdjoint (QubitMat n)) :
    ∃ ℓ : selfAdjoint (QubitMat n) →ₗ[ℝ] ℝ,
      ℓ u = N.val u ∧ ∀ A, |ℓ A| ≤ N.val A := by
  by_cases hu : u = 0
  · subst hu
    refine ⟨0, ?_, fun A => by simp [N.nonneg A]⟩
    have h := N.smul 0 0
    simp at h
    exact h.symm
  · have hu_pos : 0 < N.val u := by
      rcases eq_or_lt_of_le (N.nonneg u) with h0 | hpos
      · exact absurd (N.eq_zero u h0.symm) hu
      · exact hpos
    -- Linear functional on `span ℝ {u}` sending `c • u ↦ c * N.val u`
    let p : Submodule ℝ (selfAdjoint (QubitMat n)) := Submodule.span ℝ {u}
    have hcoeff : ∀ x : p, ∃! c : ℝ, c • u = x.1 := by
      intro x
      rcases Submodule.mem_span_singleton.mp x.2 with ⟨c, hc⟩
      refine ⟨c, hc, fun c' hc' => ?_⟩
      have hsub : (c' - c) • u = 0 := by rw [sub_smul, hc', hc, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | hu0
      · linarith
      · exact absurd hu0 hu
    let f : p →ₗ[ℝ] ℝ :=
      { toFun := fun x => (hcoeff x).choose * N.val u
        map_add' := fun x y => by
          have hx := (hcoeff x).choose_spec.1
          have hy := (hcoeff y).choose_spec.1
          have hxy : ((hcoeff x).choose + (hcoeff y).choose) • u = (x + y).1 := by
            rw [add_smul, hx, hy]; rfl
          have huniq := (hcoeff (x + y)).choose_spec.2 _ hxy
          rw [← huniq, add_mul]
        map_smul' := fun r x => by
          have hx := (hcoeff x).choose_spec.1
          have hrx : (r * (hcoeff x).choose) • u = (r • x).1 := by
            rw [mul_smul, hx]; rfl
          have huniq := (hcoeff (r • x)).choose_spec.2 _ hrx
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [← huniq, mul_assoc] }
    have hf_le : ∀ x : p, f x ≤ N.val x.1 := by
      intro x
      have hx : (hcoeff x).choose • u = x.1 := (hcoeff x).choose_spec.1
      change (hcoeff x).choose * N.val u ≤ N.val x.1
      calc
        (hcoeff x).choose * N.val u
            ≤ |(hcoeff x).choose| * N.val u :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (N.nonneg u)
        _ = N.val ((hcoeff x).choose • u) := (N.smul _ _).symm
        _ = N.val x.1 := by rw [hx]
    let fP : selfAdjoint (QubitMat n) →ₗ.[ℝ] ℝ := ⟨p, f⟩
    rcases exists_extension_of_le_sublinear fP N.val
      (fun c hc A => by rw [N.smul, abs_of_pos hc])
      N.triangle hf_le with ⟨ℓ, hℓ_ext, hℓ_le⟩
    refine ⟨ℓ, ?_, fun A => ?_⟩
    · have hu_mem : u ∈ p := Submodule.subset_span (Set.mem_singleton u)
      have h1 : ℓ u = f ⟨u, hu_mem⟩ := hℓ_ext ⟨u, hu_mem⟩
      have hc1 : (hcoeff ⟨u, hu_mem⟩).choose = 1 :=
        ((hcoeff ⟨u, hu_mem⟩).choose_spec.2 1 (one_smul ℝ u)).symm
      rw [h1]
      change (hcoeff ⟨u, hu_mem⟩).choose * N.val u = N.val u
      rw [hc1, one_mul]
    · rw [abs_le]
      refine ⟨?_, hℓ_le A⟩
      have hneg := hℓ_le (-A)
      rw [map_neg] at hneg
      have hNneg : N.val (-A) = N.val A := by
        have h := N.smul (-1) A
        simpa using h
      linarith

/-! ### General roofs `C`, `G`, `B` for an arbitrary Hermitian matrix norm -/

noncomputable def genRoofG {n : ℕ} (N : HermMatrixNorm n) (ρ : DensityMatrix n) : ℝ :=
  sSup { v : ℝ | ∃ E : PureEnsemble ρ, v = ∑ i, E.prob i * N.val (projHerm (E.state i).vec) }

noncomputable def genRoofC {n : ℕ} (K : ℝ) (N : HermMatrixNorm n) (ρ : DensityMatrix n) : ℝ :=
  sInf { v : ℝ | ∃ E : PureEnsemble ρ,
    v = ∑ i, E.prob i * (-K * Real.logb 2 (N.val (projHerm (E.state i).vec))) }

noncomputable def genRoofB {n : ℕ} (K : ℝ) (N : HermMatrixNorm n) (ρ : DensityMatrix n) : ℝ :=
  -K * Real.logb 2 (genRoofG N ρ)

/-- Every Hermitian matrix norm is bounded above on pure states by a finite constant
(via triangle inequality in the Pauli basis). -/
lemma HermMatrixNorm.bdd_on_pure {n : ℕ} (N : HermMatrixNorm n) :
    ∃ M : ℝ, 0 < M ∧ ∀ ψ : PureState n, N.val (projHerm ψ.vec) ≤ M := by
  let M : ℝ := (2 : ℝ)⁻¹ ^ n * ∑ P : PauliString n, N.val ⟨pauliMat P, pauliMat_isHermitian P⟩
  refine ⟨M + 1, by
    have hnn : 0 ≤ M :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun P _ => N.nonneg _)
    linarith, fun ψ => ?_⟩
  have hcomp := pauliMat_completeness (proj ψ.vec)
  -- Each coefficient `(pauliMat P * proj ψ.vec).trace` is real with `|·| ≤ 1`
  have hreal : ∀ P : PauliString n,
      (pauliMat P * proj ψ.vec).trace = (((pauliMat P * proj ψ.vec).trace.re : ℝ) : ℂ) := by
    intro P
    rw [← pauliBilinear_self_eq_trace]
    have hs := pauliBilinear_self_real P ψ.vec
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      have him := congrArg Complex.im hs
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
  have hcoe_sum : ∀ (s : Finset (PauliString n)) (g : PauliString n → selfAdjoint (QubitMat n)),
      (∑ P ∈ s, g P).1 = ∑ P ∈ s, (g P).1 := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((g a).1 + ·) ih
  have hdecom : projHerm ψ.vec =
      ((2 : ℝ)⁻¹ ^ n) • ∑ P : PauliString n,
        ((pauliMat P * proj ψ.vec).trace.re) • (⟨pauliMat P, pauliMat_isHermitian P⟩ : selfAdjoint (QubitMat n)) := by
    apply Subtype.ext
    change proj ψ.vec = (((2 : ℝ)⁻¹ ^ n) • ∑ P : PauliString n,
      ((pauliMat P * proj ψ.vec).trace.re) • (⟨pauliMat P, pauliMat_isHermitian P⟩ : selfAdjoint (QubitMat n))).1
    have hval : (((2 : ℝ)⁻¹ ^ n) • ∑ P : PauliString n,
        ((pauliMat P * proj ψ.vec).trace.re) • (⟨pauliMat P, pauliMat_isHermitian P⟩ : selfAdjoint (QubitMat n))).1 =
        ((2 : ℂ)⁻¹ ^ n) • ∑ P : PauliString n, (pauliMat P * proj ψ.vec).trace • pauliMat P := by
      change ((2 : ℝ)⁻¹ ^ n) • (∑ P : PauliString n,
        ((pauliMat P * proj ψ.vec).trace.re) • (⟨pauliMat P, pauliMat_isHermitian P⟩ : selfAdjoint (QubitMat n))).1 = _
      rw [hcoe_sum]
      ext x y
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
      congr 1
      refine Finset.sum_congr rfl fun P _ => ?_
      change (((pauliMat P * proj ψ.vec).trace.re : ℝ) : ℂ) * pauliMat P x y = _
      rw [← hreal P]
    rw [hval]
    exact hcomp
  have hle_sum : ∀ (s : Finset (PauliString n)) (f : PauliString n → selfAdjoint (QubitMat n)),
      N.val (∑ P ∈ s, f P) ≤ ∑ P ∈ s, N.val (f P) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : N.val 0 = 0 := by
        have h := N.smul 0 0; simp at h; exact h
      rw [h0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (N.triangle _ _) (by linarith)
  have hle : N.val (projHerm ψ.vec) ≤ M := by
    rw [hdecom, N.smul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (hle_sum Finset.univ _) (Finset.sum_le_sum fun P _ => ?_)
    rw [N.smul]
    have habs : |(pauliMat P * proj ψ.vec).trace.re| ≤ 1 := by
      rw [← pauliBilinear_self_eq_trace]
      have h1 := Complex.abs_re_le_norm (pauliBilinear P ψ.vec ψ.vec)
      have h2 := pauliBilinear_norm_le P ψ.vec ψ.vec
      rw [ψ.normSq_eq_one, Real.sqrt_one, mul_one] at h2
      exact le_trans h1 h2
    calc
      |(pauliMat P * proj ψ.vec).trace.re| * N.val ⟨pauliMat P, pauliMat_isHermitian P⟩
          ≤ 1 * N.val ⟨pauliMat P, pauliMat_isHermitian P⟩ :=
            mul_le_mul_of_nonneg_right habs (N.nonneg _)
      _ = N.val _ := one_mul _
  linarith

lemma genRoofG_pos {n : ℕ} (N : HermMatrixNorm n) (ρ : DensityMatrix n) :
    0 < genRoofG N ρ := by
  rcases N.bdd_on_pure with ⟨M, hM, hMbdd⟩
  have hbdd : BddAbove { v : ℝ | ∃ E : PureEnsemble ρ,
      v = ∑ i, E.prob i * N.val (projHerm (E.state i).vec) } := by
    refine ⟨M, ?_⟩
    rintro v ⟨E, rfl⟩
    calc
      ∑ i, E.prob i * N.val (projHerm (E.state i).vec)
          ≤ ∑ i, E.prob i * M :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hMbdd (E.state i)) (E.prob_nonneg i)
      _ = M := by rw [← Finset.sum_mul, E.sum_prob, one_mul]
  rcases PureEnsemble.nonempty ρ with ⟨E⟩
  have hex : ∃ i, 0 < E.prob i := by
    by_contra hall
    have h0 : ∑ i, E.prob i = 0 := Finset.sum_eq_zero fun i _ =>
      le_antisymm (not_lt.mp fun hi => hall ⟨i, hi⟩) (E.prob_nonneg i)
    linarith [E.sum_prob]
  rcases hex with ⟨i₀, hi₀⟩
  have hpos : 0 < ∑ i, E.prob i * N.val (projHerm (E.state i).vec) :=
    lt_of_lt_of_le (mul_pos hi₀ (N.val_proj_pos (E.state i₀)))
      (Finset.single_le_sum (f := fun i => E.prob i * N.val (projHerm (E.state i).vec))
        (fun i _ => mul_nonneg (E.prob_nonneg i) (N.nonneg _)) (Finset.mem_univ i₀))
  exact lt_of_lt_of_le hpos (le_csSup hbdd ⟨E, rfl⟩)

lemma genRoofC_bddBelow {n : ℕ} {K : ℝ} (hK : 0 < K) (N : HermMatrixNorm n) (ρ : DensityMatrix n) :
    BddBelow { v : ℝ | ∃ E : PureEnsemble ρ,
      v = ∑ i, E.prob i * (-K * Real.logb 2 (N.val (projHerm (E.state i).vec))) } := by
  rcases N.bdd_on_pure with ⟨M, hM, hMbdd⟩
  refine ⟨-K * Real.logb 2 M, ?_⟩
  rintro v ⟨E, rfl⟩
  calc
    -K * Real.logb 2 M = ∑ i, E.prob i * (-K * Real.logb 2 M) := by
      rw [← Finset.sum_mul, E.sum_prob, one_mul]
    _ ≤ ∑ i, E.prob i * (-K * Real.logb 2 (N.val (projHerm (E.state i).vec))) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (E.prob_nonneg i)
      have hlog : Real.logb 2 (N.val (projHerm (E.state i).vec)) ≤ Real.logb 2 M :=
        Real.logb_le_logb_of_le (by norm_num) (N.val_proj_pos (E.state i)) (hMbdd (E.state i))
      nlinarith

/-! ### Step 1: Lower bound `B(ρ) ≤ C(ρ)` by Jensen's inequality for `-log₂` -/

lemma genRoofB_le_genRoofC {n : ℕ} {K : ℝ} (hK : 0 < K) (N : HermMatrixNorm n)
    (ρ : DensityMatrix n) :
    genRoofB K N ρ ≤ genRoofC K N ρ := by
  rcases N.bdd_on_pure with ⟨M, hM, hMbdd⟩
  have hbddG : BddAbove { v : ℝ | ∃ E : PureEnsemble ρ,
      v = ∑ i, E.prob i * N.val (projHerm (E.state i).vec) } := by
    refine ⟨M, ?_⟩
    rintro v ⟨E, rfl⟩
    calc
      ∑ i, E.prob i * N.val (projHerm (E.state i).vec)
          ≤ ∑ i, E.prob i * M :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hMbdd (E.state i)) (E.prob_nonneg i)
      _ = M := by rw [← Finset.sum_mul, E.sum_prob, one_mul]
  rcases PureEnsemble.nonempty ρ with ⟨E0⟩
  have hne : { v : ℝ | ∃ E : PureEnsemble ρ,
      v = ∑ i, E.prob i * (-K * Real.logb 2 (N.val (projHerm (E.state i).vec))) }.Nonempty :=
    ⟨_, E0, rfl⟩
  refine le_csInf hne ?_
  rintro v ⟨E, rfl⟩
  -- Jensen for concave `Real.log` on `(0, ∞)`
  have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log := StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi
  have hjen := hconc.le_map_sum (t := Finset.univ) (w := E.prob)
    (p := fun i => N.val (projHerm (E.state i).vec))
    (fun i _ => E.prob_nonneg i) E.sum_prob (fun i _ => N.val_proj_pos (E.state i))
  have hmean_pos : 0 < ∑ i, E.prob i * N.val (projHerm (E.state i).vec) := by
    have hex : ∃ i, 0 < E.prob i := by
      by_contra hall
      have h0 : ∑ i, E.prob i = 0 := Finset.sum_eq_zero fun i _ =>
        le_antisymm (not_lt.mp fun hi => hall ⟨i, hi⟩) (E.prob_nonneg i)
      linarith [E.sum_prob]
    rcases hex with ⟨i₀, hi₀⟩
    exact lt_of_lt_of_le (mul_pos hi₀ (N.val_proj_pos (E.state i₀)))
      (Finset.single_le_sum (f := fun i => E.prob i * N.val (projHerm (E.state i).vec))
        (fun i _ => mul_nonneg (E.prob_nonneg i) (N.nonneg _)) (Finset.mem_univ i₀))
  have hmean_le : ∑ i, E.prob i * N.val (projHerm (E.state i).vec) ≤ genRoofG N ρ :=
    le_csSup hbddG ⟨E, rfl⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_jen : ∑ i, E.prob i * Real.logb 2 (N.val (projHerm (E.state i).vec)) ≤
      Real.logb 2 (∑ i, E.prob i * N.val (projHerm (E.state i).vec)) := by
    simp only [Real.logb]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    have hjen' : ∑ i, E.prob i * Real.log (N.val (projHerm (E.state i).vec)) ≤
        Real.log (∑ i, E.prob i * N.val (projHerm (E.state i).vec)) := by
      simpa [smul_eq_mul] using hjen
    exact div_le_div_of_nonneg_right hjen' (le_of_lt hlog2_pos)
  have hlogb_mon : Real.logb 2 (∑ i, E.prob i * N.val (projHerm (E.state i).vec)) ≤
      Real.logb 2 (genRoofG N ρ) :=
    Real.logb_le_logb_of_le (by norm_num) hmean_pos hmean_le
  have hsum_eq : ∑ i, E.prob i * (-K * Real.logb 2 (N.val (projHerm (E.state i).vec))) =
      -K * ∑ i, E.prob i * Real.logb 2 (N.val (projHerm (E.state i).vec)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  unfold genRoofB
  rw [hsum_eq]
  nlinarith

/-! ### Step 2: Pair-support decomposition of a probability vector with fixed mean -/

/-- Any probability vector `p` with mean `g = ∑ p_i h_i` is a convex combination of probability
vectors each having mean `g` and support of cardinality at most 2. -/
lemma pair_support_decomposition {k : ℕ} (h : Fin k → ℝ) (g : ℝ) :
    ∀ (p : Fin k → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i = 1) → (∑ i, p i * h i = g) →
      ∃ (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin k → ℝ),
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧
        (∀ a i, 0 ≤ q a i) ∧ (∀ a, ∑ i, q a i = 1) ∧
        (∀ a, ∑ i, q a i * h i = g) ∧
        (∀ i, ∑ a, w a * q a i = p i) ∧
        (∀ a, ∃ i₁ i₂ : Fin k, ∀ j, j ≠ i₁ → j ≠ i₂ → q a j = 0) := by
  -- Strong induction on the support size `s = |{i | p i ≠ 0}|`
  suffices hmain : ∀ (s : ℕ) (p : Fin k → ℝ),
      (Finset.univ.filter fun i => p i ≠ 0).card ≤ s →
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) → (∑ i, p i * h i = g) →
      ∃ (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin k → ℝ),
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧
        (∀ a i, 0 ≤ q a i) ∧ (∀ a, ∑ i, q a i = 1) ∧
        (∀ a, ∑ i, q a i * h i = g) ∧
        (∀ i, ∑ a, w a * q a i = p i) ∧
        (∀ a, ∃ i₁ i₂ : Fin k, ∀ j, j ≠ i₁ → j ≠ i₂ → q a j = 0) by
    intro p hp hsum hmean
    exact hmain k p (le_trans (Finset.card_filter_le _ _) (by simp)) hp hsum hmean
  intro s
  induction s with
  | zero =>
    intro p hcard hp hsum _
    exfalso
    have hemp : Finset.univ.filter (fun i => p i ≠ 0) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hp0 : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ => by
      by_contra hne
      have : i ∈ Finset.univ.filter (fun i => p i ≠ 0) := by simp [hne]
      rw [hemp] at this; exact Finset.notMem_empty i this
    linarith
  | succ s ih =>
    intro p hcard hp hsum hmean
    set supp := Finset.univ.filter (fun i : Fin k => p i ≠ 0) with hsupp_def
    by_cases hle2 : supp.card ≤ 2
    · -- Already supported on at most 2 indices
      refine ⟨1, fun _ => 1, fun _ => p, fun _ => by norm_num, by simp, fun _ => hp,
        fun _ => hsum, fun _ => hmean, fun i => by simp, fun _ => ?_⟩
      have hne : supp.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hp0 : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ => by
          by_contra hne
          have : i ∈ supp := by simp [supp, hne]
          rw [hemp] at this; exact Finset.notMem_empty i this
        linarith
      rcases hne with ⟨i₁, hi₁⟩
      by_cases hex2 : (supp.erase i₁).Nonempty
      · rcases hex2 with ⟨i₂, hi₂⟩
        refine ⟨i₁, i₂, fun j hj1 hj2 => ?_⟩
        by_contra hne
        have hj_mem : j ∈ supp := by simp [supp, hne]
        have hsub : ({i₁, i₂, j} : Finset (Fin k)) ⊆ supp := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hi₁
          · exact Finset.mem_of_mem_erase hi₂
          · exact hj_mem
        have h12 : i₁ ≠ i₂ := (Finset.ne_of_mem_erase hi₂).symm
        have hcard3 : ({i₁, i₂, j} : Finset (Fin k)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Ne.symm hj2]
          · simp [h12, Ne.symm hj1]
        have := Finset.card_le_card hsub
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hex2
        refine ⟨i₁, i₁, fun j hj1 _ => ?_⟩
        by_contra hne
        have : j ∈ supp.erase i₁ := Finset.mem_erase.mpr ⟨hj1, by simp [supp, hne]⟩
        rw [hex2] at this; exact Finset.notMem_empty j this
    · -- Support has size ≥ 3: pick 3 distinct elements i₁, i₂, i₃ ∈ supp
      have h3 : 2 < supp.card := not_le.mp hle2
      have hne1 : supp.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne1 with ⟨i₁, hi₁⟩
      have hne2 : (supp.erase i₁).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hi₁]; omega)
      rcases hne2 with ⟨i₂, hi₂⟩
      have hi₂_mem : i₂ ∈ supp := Finset.mem_of_mem_erase hi₂
      have h21 : i₂ ≠ i₁ := Finset.ne_of_mem_erase hi₂
      have hne3 : ((supp.erase i₁).erase i₂).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hi₂, Finset.card_erase_of_mem hi₁]; omega)
      rcases hne3 with ⟨i₃, hi₃⟩
      have hi₃_mem : i₃ ∈ supp := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₃)
      have h32 : i₃ ≠ i₂ := Finset.ne_of_mem_erase hi₃
      have h31 : i₃ ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi₃)
      -- Construct nonzero perturbation v supported on {i₁, i₂, i₃} with ∑ v = 0 and ∑ v h = 0
      let a₁ : ℝ := if h i₁ = h i₂ ∧ h i₂ = h i₃ then 1 else h i₂ - h i₃
      let a₂ : ℝ := if h i₁ = h i₂ ∧ h i₂ = h i₃ then -1 else h i₃ - h i₁
      let a₃ : ℝ := if h i₁ = h i₂ ∧ h i₂ = h i₃ then 0 else h i₁ - h i₂
      let v : Fin k → ℝ := fun j =>
        if j = i₁ then a₁ else if j = i₂ then a₂ else if j = i₃ then a₃ else 0
      have hv_sum : ∑ j, v j = 0 := by
        have hsplit : ∑ j, v j = a₁ + a₂ + a₃ := by
          calc
            ∑ j, v j = v i₁ + ∑ j ∈ Finset.univ.erase i₁, v j :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ i₁)).symm
            _ = v i₁ + (v i₂ + ∑ j ∈ (Finset.univ.erase i₁).erase i₂, v j) := by
              rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h21, Finset.mem_univ i₂⟩)]
            _ = v i₁ + (v i₂ + (v i₃ + ∑ j ∈ ((Finset.univ.erase i₁).erase i₂).erase i₃, v j)) := by
              rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h32, Finset.mem_erase.mpr ⟨h31, Finset.mem_univ i₃⟩⟩)]
            _ = a₁ + a₂ + a₃ := by
              have hrest : ∑ j ∈ ((Finset.univ.erase i₁).erase i₂).erase i₃, v j = 0 :=
                Finset.sum_eq_zero fun j hj => by
                  have hj3 : j ≠ i₃ := Finset.ne_of_mem_erase hj
                  have hj2 : j ≠ i₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                  have hj1 : j ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
                  simp [v, hj1, hj2, hj3]
              rw [hrest]
              simp only [v, ↓reduceIte, h21, h31, h32]
              ring
        rw [hsplit]
        by_cases heq : h i₁ = h i₂ ∧ h i₂ = h i₃
        · simp [a₁, a₂, a₃, heq]
        · simp [a₁, a₂, a₃, heq]
      have hv_mean : ∑ j, v j * h j = 0 := by
        have hsplit : ∑ j, v j * h j = a₁ * h i₁ + a₂ * h i₂ + a₃ * h i₃ := by
          calc
            ∑ j, v j * h j = v i₁ * h i₁ + ∑ j ∈ Finset.univ.erase i₁, v j * h j :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ i₁)).symm
            _ = v i₁ * h i₁ + (v i₂ * h i₂ + ∑ j ∈ (Finset.univ.erase i₁).erase i₂, v j * h j) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h21, Finset.mem_univ i₂⟩)]
            _ = v i₁ * h i₁ + (v i₂ * h i₂ + (v i₃ * h i₃ + ∑ j ∈ ((Finset.univ.erase i₁).erase i₂).erase i₃, v j * h j)) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h32, Finset.mem_erase.mpr ⟨h31, Finset.mem_univ i₃⟩⟩)]
            _ = a₁ * h i₁ + a₂ * h i₂ + a₃ * h i₃ := by
              have hrest : ∑ j ∈ ((Finset.univ.erase i₁).erase i₂).erase i₃, v j * h j = 0 :=
                Finset.sum_eq_zero fun j hj => by
                  have hj3 : j ≠ i₃ := Finset.ne_of_mem_erase hj
                  have hj2 : j ≠ i₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                  have hj1 : j ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
                  simp [v, hj1, hj2, hj3]
              rw [hrest]
              simp only [v, ↓reduceIte, h21, h31, h32]
              ring
        rw [hsplit]
        by_cases heq : h i₁ = h i₂ ∧ h i₂ = h i₃
        · rcases heq with ⟨h12, h23⟩
          simp [a₁, a₂, a₃, h12, h23]
        · simp [a₁, a₂, a₃, heq]; ring
      have hv_supp : ∀ j, v j ≠ 0 → j ∈ supp := by
        intro j hj
        by_cases h1 : j = i₁
        · subst h1; exact hi₁
        · by_cases h2 : j = i₂
          · subst h2; exact hi₂_mem
          · by_cases h3' : j = i₃
            · subst h3'; exact hi₃_mem
            · exfalso; exact hj (by simp [v, h1, h2, h3'])
      have hv_ne : ∃ j, v j ≠ 0 := by
        by_cases heq : h i₁ = h i₂ ∧ h i₂ = h i₃
        · exact ⟨i₁, by simp [v, a₁, heq]⟩
        · by_cases h23 : h i₂ ≠ h i₃
          · exact ⟨i₁, by simp [v, a₁, heq, sub_ne_zero.mpr h23]⟩
          · push Not at h23
            have h12 : h i₁ ≠ h i₂ := fun h12 => heq ⟨h12, h23⟩
            exact ⟨i₃, by simp [v, a₃, heq, h31, h32, sub_ne_zero.mpr h12]⟩
      -- Since ∑ v = 0 and v ≠ 0, v has both positive and negative entries
      set Spos := Finset.univ.filter (fun j : Fin k => 0 < v j)
      set Sneg := Finset.univ.filter (fun j : Fin k => v j < 0)
      have hSpos : Spos.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hle0 : ∀ j, v j ≤ 0 := fun j => not_lt.mp fun hj => by
          have : j ∈ Spos := by simp [Spos, hj]
          rw [hemp] at this; exact Finset.notMem_empty j this
        rcases hv_ne with ⟨j₀, hj₀⟩
        have hlt : v j₀ < 0 := lt_of_le_of_ne (hle0 j₀) hj₀
        have hsum_neg : ∑ j, v j < 0 := by
          calc
            ∑ j, v j = v j₀ + ∑ j ∈ Finset.univ.erase j₀, v j :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
            _ ≤ v j₀ + 0 := by linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.univ.erase j₀) => hle0 j]
            _ < 0 := by linarith
        linarith
      have hSneg : Sneg.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hge0 : ∀ j, 0 ≤ v j := fun j => not_lt.mp fun hj => by
          have : j ∈ Sneg := by simp [Sneg, hj]
          rw [hemp] at this; exact Finset.notMem_empty j this
        rcases hv_ne with ⟨j₀, hj₀⟩
        have hgt : 0 < v j₀ := lt_of_le_of_ne (hge0 j₀) (Ne.symm hj₀)
        have hsum_pos : 0 < ∑ j, v j := by
          calc
            0 < v j₀ := hgt
            _ ≤ v j₀ + ∑ j ∈ Finset.univ.erase j₀, v j :=
              le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hge0 j)
            _ = ∑ j, v j := Finset.add_sum_erase _ _ (Finset.mem_univ j₀)
        linarith
      -- Choose step sizes t⁺ (killing an entry in Sneg) and t⁻ (killing an entry in Spos)
      rcases Finset.exists_min_image Sneg (fun j => p j / (-v j)) hSneg with ⟨j_neg, hj_neg_mem, hj_neg_min⟩
      rcases Finset.exists_min_image Spos (fun j => p j / v j) hSpos with ⟨j_pos, hj_pos_mem, hj_pos_min⟩
      let t_plus : ℝ := p j_neg / (-v j_neg)
      let t_minus : ℝ := p j_pos / v j_pos
      have hv_jneg : v j_neg < 0 := (Finset.mem_filter.mp hj_neg_mem).2
      have hv_jpos : 0 < v j_pos := (Finset.mem_filter.mp hj_pos_mem).2
      have hp_jneg : 0 < p j_neg := lt_of_le_of_ne (hp j_neg) (Ne.symm (Finset.mem_filter.mp (hv_supp j_neg (ne_of_lt hv_jneg))).2)
      have hp_jpos : 0 < p j_pos := lt_of_le_of_ne (hp j_pos) (Ne.symm (Finset.mem_filter.mp (hv_supp j_pos (ne_of_gt hv_jpos))).2)
      have ht_plus_pos : 0 < t_plus := div_pos hp_jneg (by linarith)
      have ht_minus_pos : 0 < t_minus := div_pos hp_jpos hv_jpos
      let p_plus : Fin k → ℝ := fun j => p j + t_plus * v j
      let p_minus : Fin k → ℝ := fun j => p j - t_minus * v j
      have hp_plus_nn : ∀ j, 0 ≤ p_plus j := by
        intro j
        by_cases hj : v j < 0
        · have hle : t_plus ≤ p j / (-v j) := hj_neg_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
          have h1 : t_plus * (-v j) ≤ p j := (le_div_iff₀ (by linarith)).mp hle
          dsimp only [p_plus]; linarith
        · push Not at hj
          dsimp only [p_plus]; nlinarith [hp j]
      have hp_minus_nn : ∀ j, 0 ≤ p_minus j := by
        intro j
        by_cases hj : 0 < v j
        · have hle : t_minus ≤ p j / v j := hj_pos_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
          have h1 : t_minus * v j ≤ p j := (le_div_iff₀ hj).mp hle
          dsimp only [p_minus]; linarith
        · push Not at hj
          dsimp only [p_minus]; nlinarith [hp j]
      have hp_plus_sum : ∑ j, p_plus j = 1 := by
        simp only [p_plus, Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, hsum, mul_zero, add_zero]
      have hp_minus_sum : ∑ j, p_minus j = 1 := by
        simp only [p_minus, Finset.sum_sub_distrib, ← Finset.mul_sum, hv_sum, hsum, mul_zero, sub_zero]
      have hp_plus_mean : ∑ j, p_plus j * h j = g := by
        have h1 : ∑ j, (p j + t_plus * v j) * h j = ∑ j, p j * h j + t_plus * ∑ j, v j * h j := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [show (∑ j, p_plus j * h j) = ∑ j, (p j + t_plus * v j) * h j from rfl, h1, hv_mean, hmean, mul_zero, add_zero]
      have hp_minus_mean : ∑ j, p_minus j * h j = g := by
        have h1 : ∑ j, (p j - t_minus * v j) * h j = ∑ j, p j * h j - t_minus * ∑ j, v j * h j := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rw [show (∑ j, p_minus j * h j) = ∑ j, (p j - t_minus * v j) * h j from rfl, h1, hv_mean, hmean, mul_zero, sub_zero]
      -- Strictly smaller supports
      have hcard_plus : (Finset.univ.filter fun j => p_plus j ≠ 0).card ≤ s := by
        have hss : Finset.univ.filter (fun j => p_plus j ≠ 0) ⊆ supp.erase j_neg := by
          intro j hj
          have hjne : p_plus j ≠ 0 := (Finset.mem_filter.mp hj).2
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hj_eq
            rw [hj_eq] at hjne
            apply hjne
            dsimp only [p_plus, t_plus]
            have hvn : v j_neg ≠ 0 := ne_of_lt hv_jneg
            have h1 : p j_neg / -v j_neg * v j_neg = -p j_neg := by field_simp [hvn]
            linarith
          · by_contra hnot
            have hpj0 : p j = 0 := by
              by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
            have hvj0 : v j = 0 := by
              by_contra hne; exact hnot (hv_supp j hne)
            exact hjne (by simp [p_plus, hpj0, hvj0])
        have hlt := Finset.card_le_card hss
        rw [Finset.card_erase_of_mem (hv_supp j_neg (ne_of_lt hv_jneg))] at hlt
        omega
      have hcard_minus : (Finset.univ.filter fun j => p_minus j ≠ 0).card ≤ s := by
        have hss : Finset.univ.filter (fun j => p_minus j ≠ 0) ⊆ supp.erase j_pos := by
          intro j hj
          have hjne : p_minus j ≠ 0 := (Finset.mem_filter.mp hj).2
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hj_eq
            rw [hj_eq] at hjne
            apply hjne
            dsimp only [p_minus, t_minus]
            have hvp : v j_pos ≠ 0 := ne_of_gt hv_jpos
            field_simp [hvp]; ring
          · by_contra hnot
            have hpj0 : p j = 0 := by
              by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
            have hvj0 : v j = 0 := by
              by_contra hne; exact hnot (hv_supp j hne)
            exact hjne (by simp [p_minus, hpj0, hvj0])
        have hlt := Finset.card_le_card hss
        rw [Finset.card_erase_of_mem (hv_supp j_pos (ne_of_gt hv_jpos))] at hlt
        omega
      rcases ih p_plus hcard_plus hp_plus_nn hp_plus_sum hp_plus_mean with
        ⟨m₁, w₁, q₁, hw₁_nn, hw₁_sum, hq₁_nn, hq₁_sum, hq₁_mean, hq₁_comb, hq₁_supp⟩
      rcases ih p_minus hcard_minus hp_minus_nn hp_minus_sum hp_minus_mean with
        ⟨m₂, w₂, q₂, hw₂_nn, hw₂_sum, hq₂_nn, hq₂_sum, hq₂_mean, hq₂_comb, hq₂_supp⟩
      -- Combine with weights α₁ = t_minus / (t_plus + t_minus), α₂ = t_plus / (t_plus + t_minus)
      let α₁ : ℝ := t_minus / (t_plus + t_minus)
      let α₂ : ℝ := t_plus / (t_plus + t_minus)
      have hα₁_nn : 0 ≤ α₁ := div_nonneg (le_of_lt ht_minus_pos) (by linarith)
      have hα₂_nn : 0 ≤ α₂ := div_nonneg (le_of_lt ht_plus_pos) (by linarith)
      have hα_sum : α₁ + α₂ = 1 := by
        dsimp only [α₁, α₂]; field_simp [show t_plus + t_minus ≠ 0 by linarith]; ring
      have hp_comb : ∀ j, α₁ * p_plus j + α₂ * p_minus j = p j := by
        intro j
        dsimp only [α₁, α₂, p_plus, p_minus]
        have hden : t_plus + t_minus ≠ 0 := by linarith
        field_simp [hden]; ring
      refine ⟨m₁ + m₂, Fin.addCases (fun a => α₁ * w₁ a) (fun b => α₂ * w₂ b),
        Fin.addCases q₁ q₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a
        refine Fin.addCases (fun i => by simp [mul_nonneg hα₁_nn (hw₁_nn i)])
          (fun j => by simp [mul_nonneg hα₂_nn (hw₂_nn j)]) a
      · rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hw₁_sum, hw₂_sum,
          mul_one, hα_sum]
      · intro a i
        refine Fin.addCases (fun a₁ => by simp [hq₁_nn a₁ i])
          (fun a₂ => by simp [hq₂_nn a₂ i]) a
      · intro a
        refine Fin.addCases (fun a₁ => by simp [hq₁_sum a₁])
          (fun a₂ => by simp [hq₂_sum a₂]) a
      · intro a
        refine Fin.addCases (fun a₁ => by simp [hq₁_mean a₁])
          (fun a₂ => by simp [hq₂_mean a₂]) a
      · intro j
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum,
          hq₁_comb, hq₂_comb, hp_comb]
      · intro a
        refine Fin.addCases (fun a₁ => by simp [hq₁_supp a₁])
          (fun a₂ => by simp [hq₂_supp a₂]) a

/-! ### Step 3: Constant-functional pure ensemble for a rank-≤2 mixture -/

set_option maxHeartbeats 800000 in
/-- Any convex combination `τ = t |ψ₁⟩⟨ψ₁| + (1 - t) |ψ₂⟩⟨ψ₂|` of two pure states admits
an equal-weight two-state pure ensemble on which any given real linear functional `ℓ` is constant. -/
lemma exists_constant_functional_ensemble_of_pair {n : ℕ}
    (ψ₁ ψ₂ : PureState n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ℓ : selfAdjoint (QubitMat n) →ₗ[ℝ] ℝ) :
    ∃ φ₁ φ₂ : PureState n,
      (2⁻¹ : ℂ) • proj φ₁.vec + (2⁻¹ : ℂ) • proj φ₂.vec =
        (t : ℂ) • proj ψ₁.vec + ((1 - t : ℝ) : ℂ) • proj ψ₂.vec ∧
      ℓ (projHerm φ₁.vec) =
        ℓ (t • projHerm ψ₁.vec + (1 - t) • projHerm ψ₂.vec) ∧
      ℓ (projHerm φ₂.vec) =
        ℓ (t • projHerm ψ₁.vec + (1 - t) • projHerm ψ₂.vec) := by
  let τHerm : selfAdjoint (QubitMat n) := t • projHerm ψ₁.vec + (1 - t) • projHerm ψ₂.vec
  -- Gram-Schmidt `{ψ₁, ψ₂}`
  let c : ℂ := qInner ψ₁.vec ψ₂.vec
  let w : QubitVec n := fun x => ψ₂.vec x - c * ψ₁.vec x
  by_cases hw0 : qNormSq w = 0
  · -- ψ₂ = c • ψ₁ with |c| = 1, so proj ψ₂ = proj ψ₁ = τ
    have hwz : w = 0 := (qNormSq_eq_zero_iff w).mp hw0
    have hψ₂ : ∀ x, ψ₂.vec x = c * ψ₁.vec x := fun x => sub_eq_zero.mp (congrFun hwz x)
    have hc_norm : Complex.normSq c = 1 := by
      have h1 : qNormSq ψ₂.vec = Complex.normSq c * qNormSq ψ₁.vec := by
        simp only [qNormSq, hψ₂, Complex.normSq_mul, ← Finset.mul_sum]
      rw [ψ₁.normSq_eq_one, ψ₂.normSq_eq_one, mul_one] at h1
      exact h1.symm
    have hproj_eq : proj ψ₂.vec = proj ψ₁.vec := by
      ext x y
      simp only [proj, Matrix.of_apply, hψ₂, star_mul']
      have hc1 : c * star c = 1 := by rw [complex_mul_star, hc_norm, Complex.ofReal_one]
      calc
        c * ψ₁.vec x * (star c * star (ψ₁.vec y))
            = (c * star c) * (ψ₁.vec x * star (ψ₁.vec y)) := by ring
        _ = ψ₁.vec x * star (ψ₁.vec y) := by rw [hc1, one_mul]
    have hτ_eq : τHerm = projHerm ψ₁.vec := by
      apply Subtype.ext
      change (t : ℂ) • proj ψ₁.vec + ((1 - t : ℝ) : ℂ) • proj ψ₂.vec = proj ψ₁.vec
      rw [hproj_eq, ← add_smul]
      simp [Complex.ofReal_sub]
    refine ⟨ψ₁, ψ₁, ?_, by change ℓ (projHerm ψ₁.vec) = ℓ τHerm; rw [hτ_eq],
      by change ℓ (projHerm ψ₁.vec) = ℓ τHerm; rw [hτ_eq]⟩
    rw [hproj_eq, ← add_smul, ← add_smul]
    congr 1
    simp [Complex.ofReal_sub]; ring
  · -- Orthonormal basis `{e₁, e₂}` for `span{ψ₁, ψ₂}`
    have hw_pos : 0 < qNormSq w := lt_of_le_of_ne (qNormSq_nonneg w) (Ne.symm hw0)
    let r : ℝ := Real.sqrt (qNormSq w)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
    have hr_sq : r ^ 2 = qNormSq w := Real.sq_sqrt (le_of_lt hw_pos)
    let e₁ : QubitVec n := ψ₁.vec
    let e₂ : QubitVec n := fun x => ((r⁻¹ : ℝ) : ℂ) * w x
    have he₁_norm : qNormSq e₁ = 1 := ψ₁.normSq_eq_one
    have he₂_norm : qNormSq e₂ = 1 := by
      simp only [qNormSq, e₂, Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
      change r⁻¹ * r⁻¹ * qNormSq w = 1
      rw [← hr_sq]
      field_simp [ne_of_gt hr_pos]
    have he₁₂_orth : qInner e₁ e₂ = 0 := by
      simp only [qInner, e₁, e₂, w, Complex.ofReal_inv]
      have h1 : ∑ x, star (ψ₁.vec x) * ((r : ℂ)⁻¹ * (ψ₂.vec x - c * ψ₁.vec x)) =
          (r : ℂ)⁻¹ * (qInner ψ₁.vec ψ₂.vec - c * qInner ψ₁.vec ψ₁.vec) := by
        simp only [qInner, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1, qInner_self, ψ₁.normSq_eq_one, Complex.ofReal_one, mul_one]
      simp [c]
    have hψ₂_expand : ∀ x, ψ₂.vec x = c * e₁ x + (r : ℂ) * e₂ x := by
      intro x
      dsimp only [e₁, e₂, w]
      rw [Complex.ofReal_inv]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      field_simp [hr0]; ring
    -- 2×2 matrix M representing τ in the orthonormal basis `{e₁, e₂}`
    let α : ℂ := ((t + (1 - t) * Complex.normSq c : ℝ) : ℂ)
    let β : ℂ := ((1 - t : ℝ) : ℂ) * c * (r : ℂ)
    let δ : ℂ := (((1 - t) * r ^ 2 : ℝ) : ℂ)
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![α, β; star β, δ]
    have hM_herm : M.IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, α, δ, Matrix.conjTranspose_apply, Complex.star_def]
    have hM_psd : M.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hM_herm, fun v => ?_⟩
      -- v† M v = t |v 0|^2 + (1 - t) |c* v 0 + r v 1|^2 ≥ 0
      have hcalc : star v ⬝ᵥ M.mulVec v =
          (t : ℂ) * (star (v 0) * v 0) +
          ((1 - t : ℝ) : ℂ) * (star (star c * v 0 + (r : ℂ) * v 1) * (star c * v 0 + (r : ℂ) * v 1)) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, M, α, β, δ,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Pi.star_apply, star_add, star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
        push_cast
        have hc_sq : ((Complex.normSq c : ℝ) : ℂ) = c * (starRingEnd ℂ) c := (Complex.mul_conj c).symm
        rw [hc_sq, Complex.conj_conj]
        ring
      rw [hcalc, complex_star_mul, complex_star_mul]
      have hnn : 0 ≤ t * Complex.normSq (v 0) +
          (1 - t) * Complex.normSq (star c * v 0 + (r : ℂ) * v 1) := by
        have h1 : 0 ≤ t * Complex.normSq (v 0) := mul_nonneg ht0 (Complex.normSq_nonneg _)
        have h2 : 0 ≤ (1 - t) * Complex.normSq (star c * v 0 + (r : ℂ) * v 1) :=
          mul_nonneg (by linarith) (Complex.normSq_nonneg _)
        linarith
      exact_mod_cast hnn
    -- Spectral decomposition of the 2×2 matrix M
    let U : Matrix (Fin 2) (Fin 2) ℂ := (hM_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
    let ev : Fin 2 → ℝ := hM_herm.eigenvalues
    have hev_nn : ∀ k, 0 ≤ ev k := hM_psd.eigenvalues_nonneg
    have hU_unit : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hM_herm.eigenvectorUnitary.2
    have hM_spec : M = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
      simpa [U, ev, Matrix.star_eq_conjTranspose] using hM_herm.spectral_theorem
    -- Lift eigenvectors of M to orthonormal vectors u₀, u₁ in QubitVec n
    let u₀ : QubitVec n := fun x => U 0 0 * e₁ x + U 1 0 * e₂ x
    let u₁ : QubitVec n := fun x => U 0 1 * e₁ x + U 1 1 * e₂ x
    have hu_inner : ∀ a b : Fin 2,
        qInner (fun x => U 0 a * e₁ x + U 1 a * e₂ x) (fun x => U 0 b * e₁ x + U 1 b * e₂ x) =
          if a = b then 1 else 0 := by
      intro a b
      have horth : (Uᴴ * U) a b = if a = b then 1 else 0 := by rw [hU_unit, Matrix.one_apply]
      rw [Matrix.mul_apply, Fin.sum_univ_two] at horth
      simp only [Matrix.conjTranspose_apply] at horth
      rw [← horth]
      simp only [qInner, star_add, star_mul', add_mul, mul_add, Finset.sum_add_distrib]
      have hs00 : ∑ x, star (U 0 a) * star (e₁ x) * (U 0 b * e₁ x) = star (U 0 a) * U 0 b := by
        rw [show (∑ x, star (U 0 a) * star (e₁ x) * (U 0 b * e₁ x)) =
          (star (U 0 a) * U 0 b) * qInner e₁ e₁ by
          simp only [qInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring]
        rw [qInner_self, he₁_norm, Complex.ofReal_one, mul_one]
      have hs11 : ∑ x, star (U 1 a) * star (e₂ x) * (U 1 b * e₂ x) = star (U 1 a) * U 1 b := by
        rw [show (∑ x, star (U 1 a) * star (e₂ x) * (U 1 b * e₂ x)) =
          (star (U 1 a) * U 1 b) * qInner e₂ e₂ by
          simp only [qInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring]
        rw [qInner_self, he₂_norm, Complex.ofReal_one, mul_one]
      have hs01 : ∑ x, star (U 0 a) * star (e₁ x) * (U 1 b * e₂ x) = 0 := by
        rw [show (∑ x, star (U 0 a) * star (e₁ x) * (U 1 b * e₂ x)) =
          (star (U 0 a) * U 1 b) * qInner e₁ e₂ by
          simp only [qInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring]
        rw [he₁₂_orth, mul_zero]
      have hs10 : ∑ x, star (U 1 a) * star (e₂ x) * (U 0 b * e₁ x) = 0 := by
        rw [show (∑ x, star (U 1 a) * star (e₂ x) * (U 0 b * e₁ x)) =
          (star (U 1 a) * U 0 b) * qInner e₂ e₁ by
          simp only [qInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring]
        rw [← qInner_conj_symm, he₁₂_orth, star_zero, mul_zero]
      rw [hs00, hs11, hs01, hs10]; ring
    have hu₀_norm : qNormSq u₀ = 1 := by
      have h := hu_inner 0 0; rw [if_pos rfl] at h
      exact Complex.ofReal_eq_one.mp (by rw [← qInner_self]; exact h)
    have hu₁_norm : qNormSq u₁ = 1 := by
      have h := hu_inner 1 1; rw [if_pos rfl] at h
      exact Complex.ofReal_eq_one.mp (by rw [← qInner_self]; exact h)
    have hu₀₁_orth : qInner u₀ u₁ = 0 := by
      have h := hu_inner 0 1; simpa using h
    -- Express τ in terms of u₀, u₁
    have hτ_diag : (t : ℂ) • proj ψ₁.vec + ((1 - t : ℝ) : ℂ) • proj ψ₂.vec =
        (ev 0 : ℂ) • proj u₀ + (ev 1 : ℂ) • proj u₁ := by
      ext x y
      have hLHS : ((t : ℂ) • proj ψ₁.vec + ((1 - t : ℝ) : ℂ) • proj ψ₂.vec) x y =
          M 0 0 * (e₁ x * star (e₁ y)) + M 0 1 * (e₁ x * star (e₂ y)) +
          M 1 0 * (e₂ x * star (e₁ y)) + M 1 1 * (e₂ x * star (e₂ y)) := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, proj, Matrix.of_apply,
          hψ₂_expand, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
          M, α, β, δ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        push_cast
        rw [← Complex.mul_conj c]
        ring
      have hRHS : ((ev 0 : ℂ) • proj u₀ + (ev 1 : ℂ) • proj u₁) x y =
          M 0 0 * (e₁ x * star (e₁ y)) + M 0 1 * (e₁ x * star (e₂ y)) +
          M 1 0 * (e₂ x * star (e₁ y)) + M 1 1 * (e₂ x * star (e₂ y)) := by
        have hMij : ∀ i j : Fin 2,
            M i j = (ev 0 : ℂ) * U i 0 * star (U j 0) + (ev 1 : ℂ) * U i 1 * star (U j 1) := by
          intro i j
          have h := congrFun (congrFun hM_spec i) j
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
            Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Matrix.conjTranspose_apply,
            ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.one_eq_zero_iff, Fin.zero_eq_one_iff,
            Nat.reduceEqDiff, mul_zero, add_zero, zero_add] at h
          rw [h]; ring
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, proj, Matrix.of_apply,
          u₀, u₁, star_add, star_mul', hMij]
        ring
      rw [hLHS, hRHS]
    have hev_sum : ev 0 + ev 1 = 1 := by
      have htr := congrArg Matrix.trace hτ_diag
      rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_smul] at htr
      simp only [smul_eq_mul, proj_trace, ψ₁.normSq_eq_one, ψ₂.normSq_eq_one,
        hu₀_norm, hu₁_norm, Complex.ofReal_one, mul_one] at htr
      have h1 : (ev 0 : ℂ) + (ev 1 : ℂ) = 1 := by
        rw [← htr]; push_cast; ring
      exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_add] using h1)
    -- Construct the Hermitian cross-term matrices X and Y
    let Xmat : QubitMat n := Matrix.of fun x y => u₀ x * star (u₁ y) + u₁ x * star (u₀ y)
    let Ymat : QubitMat n := Matrix.of fun x y =>
      Complex.I * (u₁ x * star (u₀ y)) - Complex.I * (u₀ x * star (u₁ y))
    have hX_herm : Xmat.IsHermitian := by
      ext x y
      simp only [Xmat, Matrix.conjTranspose_apply, Matrix.of_apply, star_add, star_mul', star_star]
      ring
    have hY_herm : Ymat.IsHermitian := by
      ext x y
      simp only [Ymat, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul',
        Complex.star_def, Complex.conj_I, Complex.conj_conj]
      ring
    let c₁ : ℝ := ℓ ⟨Xmat, hX_herm⟩
    let c₂ : ℝ := ℓ ⟨Ymat, hY_herm⟩
    let normC : ℝ := Real.sqrt (c₁ ^ 2 + c₂ ^ 2)
    let a : ℝ := if normC = 0 then 1 else c₂ / normC
    let b : ℝ := if normC = 0 then 0 else -c₁ / normC
    have hab_sq : a ^ 2 + b ^ 2 = 1 := by
      by_cases h0 : normC = 0
      · simp [a, b, h0]
      · simp only [a, b, h0, ↓reduceIte]
        have hpos : 0 < c₁ ^ 2 + c₂ ^ 2 := by
          rcases eq_or_lt_of_le (add_nonneg (sq_nonneg c₁) (sq_nonneg c₂)) with heq | hgt
          · exfalso; exact h0 (by simp [normC, ← heq])
          · exact hgt
        have hnsq : normC ^ 2 = c₁ ^ 2 + c₂ ^ 2 := Real.sq_sqrt (le_of_lt hpos)
        field_simp [h0]
        linarith
    have hab_orth : a * c₁ + b * c₂ = 0 := by
      by_cases h0 : normC = 0
      · have hsq : c₁ ^ 2 + c₂ ^ 2 = 0 := by
          have := Real.sq_sqrt (add_nonneg (sq_nonneg c₁) (sq_nonneg c₂))
          change normC ^ 2 = c₁ ^ 2 + c₂ ^ 2 at this
          rw [h0, zero_pow (by norm_num)] at this
          exact this.symm
        have hc1 : c₁ = 0 := by nlinarith [sq_nonneg c₁, sq_nonneg c₂]
        have hc2 : c₂ = 0 := by nlinarith [sq_nonneg c₁, sq_nonneg c₂]
        simp [hc1, hc2]
      · simp only [a, b, h0, ↓reduceIte]; field_simp [h0]; ring
    let ζ : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
    have hζ_norm : Complex.normSq ζ = 1 := by
      simp only [ζ, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      nlinarith [hab_sq]
    let s₀ : ℝ := Real.sqrt (ev 0)
    let s₁ : ℝ := Real.sqrt (ev 1)
    let v_plus : QubitVec n := fun x => (s₀ : ℂ) * u₀ x + ζ * (s₁ : ℂ) * u₁ x
    let v_minus : QubitVec n := fun x => (s₀ : ℂ) * u₀ x - ζ * (s₁ : ℂ) * u₁ x
    have hv_norm : ∀ σ : ℝ, σ ^ 2 = 1 →
        qNormSq (fun x => (s₀ : ℂ) * u₀ x + (σ : ℂ) * ζ * (s₁ : ℂ) * u₁ x) = 1 := by
      intro σ hσ
      have hinner : qInner (fun x => (s₀ : ℂ) * u₀ x + (σ : ℂ) * ζ * (s₁ : ℂ) * u₁ x)
          (fun x => (s₀ : ℂ) * u₀ x + (σ : ℂ) * ζ * (s₁ : ℂ) * u₁ x) = 1 := by
        simp only [qInner, star_add, star_mul', add_mul, mul_add, Finset.sum_add_distrib]
        have hs00 : ∑ x, star (s₀ : ℂ) * star (u₀ x) * ((s₀ : ℂ) * u₀ x) = (ev 0 : ℂ) := by
          rw [show (∑ x, star (s₀ : ℂ) * star (u₀ x) * ((s₀ : ℂ) * u₀ x)) =
            ((s₀ ^ 2 : ℝ) : ℂ) * qInner u₀ u₀ by
            simp only [qInner, Finset.mul_sum, Complex.star_def, Complex.conj_ofReal, sq,
              Complex.ofReal_mul]
            refine Finset.sum_congr rfl fun x _ => by ring]
          rw [qInner_self, hu₀_norm, Complex.ofReal_one, mul_one, Real.sq_sqrt (hev_nn 0)]
        have hs11 : ∑ x, star (σ : ℂ) * star ζ * star (s₁ : ℂ) * star (u₁ x) *
            ((σ : ℂ) * ζ * (s₁ : ℂ) * u₁ x) = (ev 1 : ℂ) := by
          rw [show (∑ x, star (σ : ℂ) * star ζ * star (s₁ : ℂ) * star (u₁ x) *
            ((σ : ℂ) * ζ * (s₁ : ℂ) * u₁ x)) =
            (((σ ^ 2 : ℝ) : ℂ) * (star ζ * ζ) * ((s₁ ^ 2 : ℝ) : ℂ)) * qInner u₁ u₁ by
            simp only [qInner, Finset.mul_sum, Complex.star_def, Complex.conj_ofReal, sq,
              Complex.ofReal_mul]
            refine Finset.sum_congr rfl fun x _ => by ring]
          rw [qInner_self, hu₁_norm, Complex.ofReal_one, mul_one, hσ, Complex.ofReal_one,
            complex_star_mul, hζ_norm, Complex.ofReal_one, Real.sq_sqrt (hev_nn 1), one_mul, one_mul]
        have hs01 : ∑ x, star (s₀ : ℂ) * star (u₀ x) * ((σ : ℂ) * ζ * (s₁ : ℂ) * u₁ x) = 0 := by
          rw [show (∑ x, star (s₀ : ℂ) * star (u₀ x) * ((σ : ℂ) * ζ * (s₁ : ℂ) * u₁ x)) =
            (star (s₀ : ℂ) * (σ : ℂ) * ζ * (s₁ : ℂ)) * qInner u₀ u₁ by
            simp only [qInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring]
          rw [hu₀₁_orth, mul_zero]
        have hs10 : ∑ x, star (σ : ℂ) * star ζ * star (s₁ : ℂ) * star (u₁ x) *
            ((s₀ : ℂ) * u₀ x) = 0 := by
          rw [show (∑ x, star (σ : ℂ) * star ζ * star (s₁ : ℂ) * star (u₁ x) *
            ((s₀ : ℂ) * u₀ x)) =
            (star (s₁ : ℂ) * star ζ * star (σ : ℂ) * (s₀ : ℂ)) * qInner u₁ u₀ by
            simp only [qInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring]
          rw [← qInner_conj_symm, hu₀₁_orth, star_zero, mul_zero]
        rw [hs00, hs11, hs01, hs10]
        have : (ev 0 : ℂ) + (ev 1 : ℂ) = 1 := by exact_mod_cast hev_sum
        rw [add_zero, zero_add, this]
      rw [qInner_self] at hinner
      exact Complex.ofReal_eq_one.mp hinner
    let φ₁ : PureState n := ⟨v_plus, by
      have h := hv_norm 1 (by norm_num)
      simpa [v_plus] using h⟩
    let φ₂ : PureState n := ⟨v_minus, by
      have h := hv_norm (-1) (by norm_num)
      have heq : (fun x => (s₀ : ℂ) * u₀ x + ((-1 : ℝ) : ℂ) * ζ * (s₁ : ℂ) * u₁ x) = v_minus := by
        funext x; simp [v_minus, sub_eq_add_neg]
      rwa [heq] at h⟩
    -- Express proj φ₁, proj φ₂ in terms of τ, Xmat, Ymat
    have hproj_plus : projHerm φ₁.vec =
        τHerm + (s₀ * s₁ * a) • ⟨Xmat, hX_herm⟩ + (s₀ * s₁ * b) • ⟨Ymat, hY_herm⟩ := by
      apply Subtype.ext
      change proj v_plus = (t : ℂ) • proj ψ₁.vec + ((1 - t : ℝ) : ℂ) • proj ψ₂.vec +
        ((s₀ * s₁ * a : ℝ) : ℂ) • Xmat + ((s₀ * s₁ * b : ℝ) : ℂ) • Ymat
      rw [hτ_diag]
      ext x y
      simp only [proj, v_plus, Xmat, Ymat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, star_add, star_mul', ζ, Complex.star_def, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul]
      have hs0 : (s₀ : ℂ) * (s₀ : ℂ) = (ev 0 : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hev_nn 0)
      have hs1 : (s₁ : ℂ) * (s₁ : ℂ) = (ev 1 : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hev_nn 1)
      have hζ1 : ((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) + (b : ℂ) * (-Complex.I)) = 1 := by
        have : ((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) + (b : ℂ) * (-Complex.I)) =
            ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by push_cast; ring_nf; simp [Complex.I_sq]
        rw [this, hab_sq, Complex.ofReal_one]
      rw [← hs0, ← hs1]
      linear_combination
        (s₁ : ℂ) * (s₁ : ℂ) * (u₁ x * (starRingEnd ℂ) (u₁ y)) * hζ1
    have hproj_minus : projHerm φ₂.vec =
        τHerm - (s₀ * s₁ * a) • ⟨Xmat, hX_herm⟩ - (s₀ * s₁ * b) • ⟨Ymat, hY_herm⟩ := by
      apply Subtype.ext
      change proj v_minus = (t : ℂ) • proj ψ₁.vec + ((1 - t : ℝ) : ℂ) • proj ψ₂.vec -
        ((s₀ * s₁ * a : ℝ) : ℂ) • Xmat - ((s₀ * s₁ * b : ℝ) : ℂ) • Ymat
      rw [hτ_diag]
      ext x y
      simp only [proj, v_minus, Xmat, Ymat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, star_sub, star_mul', ζ, Complex.star_def, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul]
      have hs0 : (s₀ : ℂ) * (s₀ : ℂ) = (ev 0 : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hev_nn 0)
      have hs1 : (s₁ : ℂ) * (s₁ : ℂ) = (ev 1 : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hev_nn 1)
      have hζ1 : ((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) + (b : ℂ) * (-Complex.I)) = 1 := by
        have : ((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) + (b : ℂ) * (-Complex.I)) =
            ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by push_cast; ring_nf; simp [Complex.I_sq]
        rw [this, hab_sq, Complex.ofReal_one]
      rw [← hs0, ← hs1]
      linear_combination
        (s₁ : ℂ) * (s₁ : ℂ) * (u₁ x * (starRingEnd ℂ) (u₁ y)) * hζ1
    refine ⟨φ₁, φ₂, ?_, ?_, ?_⟩
    · have hadd : projHerm φ₁.vec + projHerm φ₂.vec = (2 : ℝ) • τHerm := by
        rw [hproj_plus, hproj_minus]; module
      have hmat : proj φ₁.vec + proj φ₂.vec = (2 : ℂ) • ((t : ℂ) • proj ψ₁.vec + ((1 - t : ℝ) : ℂ) • proj ψ₂.vec) := by
        ext x y
        have h := congrFun (congrFun (congrArg Subtype.val hadd) x) y
        simpa [projHerm, τHerm, Complex.real_smul, mul_add] using h
      calc
        (2⁻¹ : ℂ) • proj φ₁.vec + (2⁻¹ : ℂ) • proj φ₂.vec
            = (2⁻¹ : ℂ) • (proj φ₁.vec + proj φ₂.vec) := by rw [smul_add]
        _ = (2⁻¹ : ℂ) • ((2 : ℂ) • ((t : ℂ) • proj ψ₁.vec + ((1 - t : ℝ) : ℂ) • proj ψ₂.vec)) := by
            rw [hmat]
        _ = (t : ℂ) • proj ψ₁.vec + ((1 - t : ℝ) : ℂ) • proj ψ₂.vec := by
            rw [smul_smul]; norm_num
    · rw [hproj_plus, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change ℓ τHerm + s₀ * s₁ * a * c₁ + s₀ * s₁ * b * c₂ = ℓ τHerm
      calc
        ℓ τHerm + s₀ * s₁ * a * c₁ + s₀ * s₁ * b * c₂
            = ℓ τHerm + s₀ * s₁ * (a * c₁ + b * c₂) := by ring
        _ = ℓ τHerm := by rw [hab_orth, mul_zero, add_zero]
    · rw [hproj_minus, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change ℓ τHerm - s₀ * s₁ * a * c₁ - s₀ * s₁ * b * c₂ = ℓ τHerm
      calc
        ℓ τHerm - s₀ * s₁ * a * c₁ - s₀ * s₁ * b * c₂
            = ℓ τHerm - s₀ * s₁ * (a * c₁ + b * c₂) := by ring
        _ = ℓ τHerm := by rw [hab_orth, mul_zero, sub_zero]

/-! ### Step 4: Pair replacement and Theorem 1 (general Hermitian matrix norm) -/

/-- Replacing a pair `(t, ψ₁), (1 - t, ψ₂)` of mean norm `g` by a two-state pure ensemble
of the same density operator where every state has norm at least `g / 3`. -/
lemma pair_replacement {n : ℕ} (N : HermMatrixNorm n)
    (ψ₁ ψ₂ : PureState n) {t g : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hg : t * N.val (projHerm ψ₁.vec) + (1 - t) * N.val (projHerm ψ₂.vec) = g) :
    ∃ (w₁ w₂ : ℝ) (φ₁ φ₂ : PureState n),
      0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₁ + w₂ = 1 ∧
      (w₁ : ℂ) • proj φ₁.vec + (w₂ : ℂ) • proj φ₂.vec =
        (t : ℂ) • proj ψ₁.vec + ((1 - t : ℝ) : ℂ) • proj ψ₂.vec ∧
      g / 3 ≤ N.val (projHerm φ₁.vec) ∧ g / 3 ≤ N.val (projHerm φ₂.vec) := by
  -- WLOG `N.val (projHerm ψ₁.vec) ≥ N.val (projHerm ψ₂.vec)`
  suffices hordered : ∀ (u v : PureState n) (s : ℝ), 0 ≤ s → s ≤ 1 →
      s * N.val (projHerm u.vec) + (1 - s) * N.val (projHerm v.vec) = g →
      N.val (projHerm v.vec) ≤ N.val (projHerm u.vec) →
      ∃ (w₁ w₂ : ℝ) (φ₁ φ₂ : PureState n),
        0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₁ + w₂ = 1 ∧
        (w₁ : ℂ) • proj φ₁.vec + (w₂ : ℂ) • proj φ₂.vec =
          (s : ℂ) • proj u.vec + ((1 - s : ℝ) : ℂ) • proj v.vec ∧
        g / 3 ≤ N.val (projHerm φ₁.vec) ∧ g / 3 ≤ N.val (projHerm φ₂.vec) by
    rcases le_total (N.val (projHerm ψ₂.vec)) (N.val (projHerm ψ₁.vec)) with hle | hle
    · exact hordered ψ₁ ψ₂ t ht0 ht1 hg hle
    · rcases hordered ψ₂ ψ₁ (1 - t) (by linarith) (by linarith) (by linarith) hle with
        ⟨w₁, w₂, φ₁, φ₂, hw1, hw2, hwsum, hdecomp, h1, h2⟩
      refine ⟨w₁, w₂, φ₁, φ₂, hw1, hw2, hwsum, ?_, h1, h2⟩
      rw [hdecomp, add_comm]
      congr 2; simp
  intro u v s hs0 hs1 hgs hvu
  have hgu : g ≤ N.val (projHerm u.vec) := by nlinarith
  by_cases hv : g / 3 ≤ N.val (projHerm v.vec)
  · refine ⟨s, 1 - s, u, v, hs0, by linarith, by ring, rfl, ?_, hv⟩
    have hg0 : 0 ≤ g := by nlinarith [N.nonneg (projHerm u.vec), N.nonneg (projHerm v.vec)]
    linarith
  · push Not at hv
    rcases N.exists_supporting_functional (projHerm u.vec) with ⟨ℓ, hℓu, hℓ_le⟩
    rcases exists_constant_functional_ensemble_of_pair u v hs0 hs1 ℓ with
      ⟨φ₁, φ₂, hdecomp, hℓ1, hℓ2⟩
    have hℓv : -N.val (projHerm v.vec) ≤ ℓ (projHerm v.vec) :=
      (abs_le.mp (hℓ_le (projHerm v.vec))).1
    have hℓτ : g / 3 < ℓ (s • projHerm u.vec + (1 - s) • projHerm v.vec) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hℓu]
      have h1 : s * N.val (projHerm u.vec) + (1 - s) * ℓ (projHerm v.vec) ≥
          s * N.val (projHerm u.vec) - (1 - s) * N.val (projHerm v.vec) := by nlinarith
      have h2 : s * N.val (projHerm u.vec) - (1 - s) * N.val (projHerm v.vec) =
          g - 2 * (1 - s) * N.val (projHerm v.vec) := by linarith
      have h3 : (1 - s) * N.val (projHerm v.vec) ≤ N.val (projHerm v.vec) := by
        nlinarith [N.nonneg (projHerm v.vec)]
      linarith
    refine ⟨1 / 2, 1 / 2, φ₁, φ₂, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · simpa [one_div] using hdecomp
    · have h1 := (abs_le.mp (hℓ_le (projHerm φ₁.vec))).2
      linarith
    · have h2 := (abs_le.mp (hℓ_le (projHerm φ₂.vec))).2
      linarith

/-- **Theorem 1 (general Hermitian matrix norm version).**
For any `K > 0` and any norm `N` on the real space of `n`-qubit Hermitian matrices,
  `0 ≤ C(ρ) - B(ρ) ≤ K log₂ 3`. -/
theorem theorem1_general {n : ℕ} {K : ℝ} (hK : 0 < K) (N : HermMatrixNorm n)
    (ρ : DensityMatrix n) :
    0 ≤ genRoofC K N ρ - genRoofB K N ρ ∧
      genRoofC K N ρ - genRoofB K N ρ ≤ K * Real.logb 2 3 := by
  refine ⟨sub_nonneg.mpr (genRoofB_le_genRoofC hK N ρ), ?_⟩
  -- For EVERY pure ensemble E of ρ with mean norm g, C(ρ) ≤ -K log₂ g + K log₂ 3
  have hE_bound : ∀ E : PureEnsemble ρ,
      genRoofC K N ρ ≤
        -K * Real.logb 2 (∑ i, E.prob i * N.val (projHerm (E.state i).vec)) +
          K * Real.logb 2 3 := by
    intro E
    set g := ∑ i, E.prob i * N.val (projHerm (E.state i).vec) with hg_def
    have hg_pos : 0 < g := by
      have hex : ∃ i, 0 < E.prob i := by
        by_contra hall
        have h0 : ∑ i, E.prob i = 0 := Finset.sum_eq_zero fun i _ =>
          le_antisymm (not_lt.mp fun hi => hall ⟨i, hi⟩) (E.prob_nonneg i)
        linarith [E.sum_prob]
      rcases hex with ⟨i₀, hi₀⟩
      exact lt_of_lt_of_le (mul_pos hi₀ (N.val_proj_pos (E.state i₀)))
        (Finset.single_le_sum (f := fun i => E.prob i * N.val (projHerm (E.state i).vec))
          (fun i _ => mul_nonneg (E.prob_nonneg i) (N.nonneg _)) (Finset.mem_univ i₀))
    rcases pair_support_decomposition (fun i => N.val (projHerm (E.state i).vec)) g
      E.prob E.prob_nonneg E.sum_prob rfl with
      ⟨m, w, q, hw_nn, hw_sum, hq_nn, hq_sum, hq_mean, hq_comb, hq_supp⟩
    -- Replace each pair subensemble a : Fin m by two states with norm ≥ g / 3
    have hrep : ∀ a : Fin m, ∃ (r₁ r₂ : ℝ) (φ₁ φ₂ : PureState n),
        0 ≤ r₁ ∧ 0 ≤ r₂ ∧ r₁ + r₂ = 1 ∧
        (r₁ : ℂ) • proj φ₁.vec + (r₂ : ℂ) • proj φ₂.vec =
          ∑ i, (q a i : ℂ) • proj (E.state i).vec ∧
        g / 3 ≤ N.val (projHerm φ₁.vec) ∧ g / 3 ≤ N.val (projHerm φ₂.vec) := by
      intro a
      rcases hq_supp a with ⟨i₁, i₂, hi_zero⟩
      by_cases h12 : i₁ = i₂
      · subst h12
        have hq1 : q a i₁ = 1 := by
          have h := hq_sum a
          rw [Finset.sum_eq_single i₁] at h
          · exact h
          · intro j _ hji; exact hi_zero j hji hji
          · intro hi; exact absurd (Finset.mem_univ i₁) hi
        have hmean1 : N.val (projHerm (E.state i₁).vec) = g := by
          have h := hq_mean a
          rw [Finset.sum_eq_single i₁] at h
          · rwa [hq1, one_mul] at h
          · intro j _ hji; rw [hi_zero j hji hji, zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i₁) hi
        refine ⟨1, 0, E.state i₁, E.state i₁, by norm_num, by norm_num, by norm_num, ?_,
          by linarith, by linarith⟩
        rw [Finset.sum_eq_single i₁]
        · simp [hq1]
        · intro j _ hji; simp [hi_zero j hji hji]
        · intro hi; exact absurd (Finset.mem_univ i₁) hi
      · have hq12 : q a i₁ + q a i₂ = 1 := by
          have h := hq_sum a
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ i₂⟩)] at h
          have hrest : ∑ j ∈ (Finset.univ.erase i₁).erase i₂, q a j = 0 :=
            Finset.sum_eq_zero fun j hj =>
              hi_zero j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
                (Finset.ne_of_mem_erase hj)
          linarith
        have hmean12 : q a i₁ * N.val (projHerm (E.state i₁).vec) +
            (1 - q a i₁) * N.val (projHerm (E.state i₂).vec) = g := by
          have h := hq_mean a
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ i₂⟩)] at h
          have hrest : ∑ j ∈ (Finset.univ.erase i₁).erase i₂,
              q a j * N.val (projHerm (E.state j).vec) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              rw [hi_zero j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
                (Finset.ne_of_mem_erase hj), zero_mul]
          rw [hrest, add_zero] at h
          have hq2 : q a i₂ = 1 - q a i₁ := by linarith
          rwa [hq2] at h
        have hdecomp12 : ∑ i, (q a i : ℂ) • proj (E.state i).vec =
            (q a i₁ : ℂ) • proj (E.state i₁).vec +
              ((1 - q a i₁ : ℝ) : ℂ) • proj (E.state i₂).vec := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ i₂⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase i₁).erase i₂,
              (q a j : ℂ) • proj (E.state j).vec = 0 :=
            Finset.sum_eq_zero fun j hj => by
              rw [hi_zero j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
                (Finset.ne_of_mem_erase hj), Complex.ofReal_zero, zero_smul]
          rw [hrest, add_zero]
          have hq2 : q a i₂ = 1 - q a i₁ := by linarith
          rw [hq2]
        rcases pair_replacement N (E.state i₁) (E.state i₂) (hq_nn a i₁) (by linarith [hq_nn a i₂])
          hmean12 with ⟨r₁, r₂, φ₁, φ₂, hr1, hr2, hrsum, hd, h1, h2⟩
        exact ⟨r₁, r₂, φ₁, φ₂, hr1, hr2, hrsum, by rw [hd, hdecomp12], h1, h2⟩
    choose r₁ r₂ φ₁ φ₂ hr₁_nn hr₂_nn hr_sum hr_decomp hφ₁ hφ₂ using hrep
    -- Assemble the combined 2m-element ensemble of ρ
    let e : Fin m × Fin 2 ≃ Fin (m * 2) := finProdFinEquiv
    let E' : PureEnsemble ρ :=
      { card := m * 2
        prob := fun k =>
          let a := (e.symm k).1
          w a * if (e.symm k).2 = 0 then r₁ a else r₂ a
        state := fun k =>
          let a := (e.symm k).1
          if (e.symm k).2 = 0 then φ₁ a else φ₂ a
        prob_nonneg := fun k => by
          dsimp only
          split_ifs
          · exact mul_nonneg (hw_nn _) (hr₁_nn _)
          · exact mul_nonneg (hw_nn _) (hr₂_nn _)
        sum_prob := by
          have h := Fintype.sum_equiv e.symm
            (fun k : Fin (m * 2) => w (e.symm k).1 * if (e.symm k).2 = 0 then r₁ (e.symm k).1 else r₂ (e.symm k).1)
            (fun p : Fin m × Fin 2 => w p.1 * if p.2 = 0 then r₁ p.1 else r₂ p.1)
            (fun _ => rfl)
          rw [h, Fintype.sum_prod_type]
          simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ← mul_add,
            hr_sum, mul_one, hw_sum]
        decomp := by
          have h := Fintype.sum_equiv e.symm
            (fun k : Fin (m * 2) =>
              ((w (e.symm k).1 * if (e.symm k).2 = 0 then r₁ (e.symm k).1 else r₂ (e.symm k).1 : ℝ) : ℂ) •
                proj (if (e.symm k).2 = 0 then φ₁ (e.symm k).1 else φ₂ (e.symm k).1).vec)
            (fun p : Fin m × Fin 2 =>
              ((w p.1 * if p.2 = 0 then r₁ p.1 else r₂ p.1 : ℝ) : ℂ) •
                proj (if p.2 = 0 then φ₁ p.1 else φ₂ p.1).vec)
            (fun _ => rfl)
          rw [h, Fintype.sum_prod_type]
          simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
            Complex.ofReal_mul, mul_smul, ← smul_add, hr_decomp]
          rw [← E.decomp]
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_smul]
          congr 1
          have := hq_comb i
          exact_mod_cast this }
    -- Every element of E' has norm ≥ g / 3, hence cost ≤ -K log₂ (g / 3)
    have hcost : ∀ k : Fin E'.card,
        -K * Real.logb 2 (N.val (projHerm (E'.state k).vec)) ≤ -K * Real.logb 2 (g / 3) := by
      intro k
      have hge : g / 3 ≤ N.val (projHerm (E'.state k).vec) := by
        dsimp only [E']
        split_ifs
        · exact hφ₁ _
        · exact hφ₂ _
      have hlog : Real.logb 2 (g / 3) ≤ Real.logb 2 (N.val (projHerm (E'.state k).vec)) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith : 0 < g / 3) hge
      nlinarith
    have hC_le : genRoofC K N ρ ≤ -K * Real.logb 2 (g / 3) := by
      calc
        genRoofC K N ρ
            ≤ ∑ k, E'.prob k * (-K * Real.logb 2 (N.val (projHerm (E'.state k).vec))) :=
              csInf_le (genRoofC_bddBelow hK N ρ) ⟨E', rfl⟩
        _ ≤ ∑ k, E'.prob k * (-K * Real.logb 2 (g / 3)) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcost k) (E'.prob_nonneg k)
        _ = -K * Real.logb 2 (g / 3) := by rw [← Finset.sum_mul, E'.sum_prob, one_mul]
    have hlog_div : Real.logb 2 (g / 3) = Real.logb 2 g - Real.logb 2 3 :=
      Real.logb_div (ne_of_gt hg_pos) (by norm_num)
    rw [hlog_div] at hC_le
    linarith
  -- Pass to supremum over g ∈ genRoofG set
  -- Equivalently: for every E, mean(E) ≤ 2^((K log₂ 3 - genRoofC K N ρ) / K) = 3 * 2^(-genRoofC / K)
  have hG_le : genRoofG N ρ ≤ (2 : ℝ) ^ ((K * Real.logb 2 3 - genRoofC K N ρ) / K) := by
    rcases PureEnsemble.nonempty ρ with ⟨E0⟩
    refine csSup_le ⟨_, E0, rfl⟩ ?_
    rintro v ⟨E, rfl⟩
    have hb := hE_bound E
    have hv_pos : 0 < ∑ i, E.prob i * N.val (projHerm (E.state i).vec) := by
      have hex : ∃ i, 0 < E.prob i := by
        by_contra hall
        have h0 : ∑ i, E.prob i = 0 := Finset.sum_eq_zero fun i _ =>
          le_antisymm (not_lt.mp fun hi => hall ⟨i, hi⟩) (E.prob_nonneg i)
        linarith [E.sum_prob]
      rcases hex with ⟨i₀, hi₀⟩
      exact lt_of_lt_of_le (mul_pos hi₀ (N.val_proj_pos (E.state i₀)))
        (Finset.single_le_sum (f := fun i => E.prob i * N.val (projHerm (E.state i).vec))
          (fun i _ => mul_nonneg (E.prob_nonneg i) (N.nonneg _)) (Finset.mem_univ i₀))
    have hlog_le : Real.logb 2 (∑ i, E.prob i * N.val (projHerm (E.state i).vec)) ≤
        (K * Real.logb 2 3 - genRoofC K N ρ) / K := by
      rw [le_div_iff₀ hK]; linarith
    calc
      ∑ i, E.prob i * N.val (projHerm (E.state i).vec)
          = (2 : ℝ) ^ Real.logb 2 (∑ i, E.prob i * N.val (projHerm (E.state i).vec)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hv_pos).symm
      _ ≤ (2 : ℝ) ^ ((K * Real.logb 2 3 - genRoofC K N ρ) / K) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
  have hlogG : Real.logb 2 (genRoofG N ρ) ≤ (K * Real.logb 2 3 - genRoofC K N ρ) / K := by
    calc
      Real.logb 2 (genRoofG N ρ)
          ≤ Real.logb 2 ((2 : ℝ) ^ ((K * Real.logb 2 3 - genRoofC K N ρ) / K)) :=
            Real.logb_le_logb_of_le (by norm_num) (genRoofG_pos N ρ) hG_le
      _ = (K * Real.logb 2 3 - genRoofC K N ρ) / K :=
            Real.logb_rpow (by norm_num) (by norm_num)
  have hmul : K * Real.logb 2 (genRoofG N ρ) ≤ K * Real.logb 2 3 - genRoofC K N ρ := by
    have := (le_div_iff₀ hK).mp hlogG
    linarith
  unfold genRoofB
  linarith

/-! ### Specialization to the Pauli norm and equality of regularizations `C^∞ = B^∞` -/

/-- Value of the normalized `ℓ_{2α}` Pauli norm on a Hermitian matrix. -/
noncomputable def pauliHermVal (α : ℝ) {n : ℕ} (A : selfAdjoint (QubitMat n)) : ℝ :=
  ((2 : ℝ)⁻¹ ^ n * ∑ P : PauliString n, ‖(pauliMat P * A.1).trace‖ ^ (2 * α)) ^ ((2 * α)⁻¹)

lemma pauliHermVal_nonneg (α : ℝ) {n : ℕ} (A : selfAdjoint (QubitMat n)) : 0 ≤ pauliHermVal α A :=
  Real.rpow_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun P _ => Real.rpow_nonneg (norm_nonneg _) _)) _

lemma pauliHermVal_eq_zero {α : ℝ} (hα : 1 < α) {n : ℕ} (A : selfAdjoint (QubitMat n))
    (h0 : pauliHermVal α A = 0) : A = 0 := by
  have hp_pos : 0 < 2 * α := by linarith
  have hsum0 : (2 : ℝ)⁻¹ ^ n * ∑ P : PauliString n, ‖(pauliMat P * A.1).trace‖ ^ (2 * α) = 0 := by
    have h := congrArg (fun x : ℝ => x ^ (2 * α)) h0
    dsimp only [pauliHermVal] at h
    rw [← Real.rpow_mul (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun P _ => Real.rpow_nonneg (norm_nonneg _) _)),
      inv_mul_cancel₀ (ne_of_gt hp_pos), Real.rpow_one, Real.zero_rpow (ne_of_gt hp_pos)] at h
    exact h
  have hsum0' : ∑ P : PauliString n, ‖(pauliMat P * A.1).trace‖ ^ (2 * α) = 0 := by
    rcases mul_eq_zero.mp hsum0 with h2 | hs
    · exfalso; exact (pow_ne_zero n (by norm_num)) h2
    · exact hs
  have htr0 : ∀ P : PauliString n, (pauliMat P * A.1).trace = 0 := by
    intro P
    have hterm : ‖(pauliMat P * A.1).trace‖ ^ (2 * α) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun Q _ => Real.rpow_nonneg (norm_nonneg _) _).mp
        hsum0' P (Finset.mem_univ P)
    have hnorm0 : ‖(pauliMat P * A.1).trace‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖(pauliMat P * A.1).trace‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      linarith [Real.rpow_pos_of_pos hpos (2 * α)]
    exact norm_eq_zero.mp hnorm0
  apply Subtype.ext
  change A.1 = 0
  rw [pauliMat_completeness A.1]
  simp [htr0]

lemma pauliHermVal_smul {α : ℝ} (hα : 1 < α) {n : ℕ} (c : ℝ) (A : selfAdjoint (QubitMat n)) :
    pauliHermVal α (c • A) = |c| * pauliHermVal α A := by
  unfold pauliHermVal
  have hp_pos : 0 < 2 * α := by linarith
  have htr : ∀ P : PauliString n,
      ‖(pauliMat P * (c • A).1).trace‖ ^ (2 * α) =
        |c| ^ (2 * α) * ‖(pauliMat P * A.1).trace‖ ^ (2 * α) := by
    intro P
    change ‖(pauliMat P * (c • A.1)).trace‖ ^ (2 * α) = _
    rw [Matrix.mul_smul, Matrix.trace_smul, norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]
  have hsum :
      (2 : ℝ)⁻¹ ^ n * ∑ P : PauliString n, ‖(pauliMat P * (c • A).1).trace‖ ^ (2 * α) =
      |c| ^ (2 * α) *
        ((2 : ℝ)⁻¹ ^ n * ∑ P : PauliString n, ‖(pauliMat P * A.1).trace‖ ^ (2 * α)) := by
    simp_rw [htr, ← Finset.mul_sum]; ring
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun P _ => Real.rpow_nonneg (norm_nonneg _) _)),
    ← Real.rpow_mul (abs_nonneg c), mul_inv_cancel₀ (ne_of_gt hp_pos), Real.rpow_one]

lemma pauliHermVal_triangle {α : ℝ} (hα : 1 < α) {n : ℕ} (A B : selfAdjoint (QubitMat n)) :
    pauliHermVal α (A + B) ≤ pauliHermVal α A + pauliHermVal α B := by
  unfold pauliHermVal
  have hp1 : 1 ≤ 2 * α := by linarith
  have hfactor : ∀ X : selfAdjoint (QubitMat n),
      ((2 : ℝ)⁻¹ ^ n * ∑ P : PauliString n, ‖(pauliMat P * X.1).trace‖ ^ (2 * α)) ^ ((2 * α)⁻¹) =
      ((2 : ℝ)⁻¹ ^ n) ^ ((2 * α)⁻¹) *
        (∑ P : PauliString n, ‖(pauliMat P * X.1).trace‖ ^ (2 * α)) ^ ((2 * α)⁻¹) := fun X =>
    Real.mul_rpow (by positivity) (Finset.sum_nonneg fun P _ => Real.rpow_nonneg (norm_nonneg _) _)
  rw [hfactor (A + B), hfactor A, hfactor B, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htri : ∀ P : PauliString n,
      ‖(pauliMat P * (A + B).1).trace‖ ≤
        ‖(pauliMat P * A.1).trace‖ + ‖(pauliMat P * B.1).trace‖ := by
    intro P
    change ‖(pauliMat P * (A.1 + B.1)).trace‖ ≤ _
    rw [Matrix.mul_add, Matrix.trace_add]
    exact norm_add_le _ _
  have hle : (∑ P : PauliString n, ‖(pauliMat P * (A + B).1).trace‖ ^ (2 * α)) ^ ((2 * α)⁻¹) ≤
      (∑ P : PauliString n, (‖(pauliMat P * A.1).trace‖ + ‖(pauliMat P * B.1).trace‖) ^ (2 * α)) ^ ((2 * α)⁻¹) := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun P _ => Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum fun P _ => Real.rpow_le_rpow (norm_nonneg _) (htri P) (by linarith))
      (by positivity)
  refine le_trans hle ?_
  have hmink := Real.Lp_add_le (s := (Finset.univ : Finset (PauliString n)))
    (f := fun P => ‖(pauliMat P * A.1).trace‖)
    (g := fun P => ‖(pauliMat P * B.1).trace‖) hp1
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), one_div] using hmink

/-- The normalized `ℓ_{2α}` Pauli norm on Hermitian matrices. -/
noncomputable def pauliHermNorm (α : ℝ) (hα : 1 < α) (n : ℕ) : HermMatrixNorm n where
  val := pauliHermVal α
  nonneg := pauliHermVal_nonneg α
  eq_zero := pauliHermVal_eq_zero hα
  smul := pauliHermVal_smul hα
  triangle := pauliHermVal_triangle hα

lemma pauliHermNorm_proj {α : ℝ} (hα : 1 < α) {n : ℕ} (ψ : QubitVec n) :
    (pauliHermNorm α hα n).val (projHerm ψ) = pauliNorm α ψ := by
  simp only [pauliHermNorm, pauliHermVal, projHerm, pauliNorm, pauliPowerSum,
    pauliBilinear_self_eq_trace]

/-- **Theorem 1 (Pauli norm specialization, Eq. (3)).**
For every `α > 1` and every `n`-qubit density matrix `ρ`,
  `0 ≤ C(ρ) - B(ρ) ≤ K log₂ 3`. -/
theorem theorem1_pauli_comparison {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) :
    0 ≤ roofC α ρ - roofB α ρ ∧ roofC α ρ - roofB α ρ ≤ stabK α * Real.logb 2 3 := by
  have hgen := theorem1_general (stabK_pos hα) (pauliHermNorm α hα n) ρ
  have hC : genRoofC (stabK α) (pauliHermNorm α hα n) ρ = roofC α ρ := by
    simp only [genRoofC, roofC, roofCSet, stabEntropy, pauliHermNorm_proj]
  have hG : genRoofG (pauliHermNorm α hα n) ρ = roofG α ρ := by
    simp only [genRoofG, roofG, roofGSet, pauliHermNorm_proj]
  have hB : genRoofB (stabK α) (pauliHermNorm α hα n) ρ = roofB α ρ := by
    simp only [genRoofB, roofB, hG]
  rwa [hC, hB] at hgen

/-- **Consequence of Theorem 1:** `C^∞(ρ) = B^∞(ρ)` for every `α > 1` and every mixed state `ρ`. -/
theorem regC_eq_regB {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) :
    regC α ρ = regB α ρ := by
  have htC := tendsto_regC hα ρ
  have htB := tendsto_regB hα ρ
  have hdiff : Tendsto (fun j : ℕ => roofC α (dmPow ρ j) / (j : ℝ) - roofB α (dmPow ρ j) / (j : ℝ))
      atTop (𝓝 (regC α ρ - regB α ρ)) := htC.sub htB
  have hzero : Tendsto (fun j : ℕ => roofC α (dmPow ρ j) / (j : ℝ) - roofB α (dmPow ρ j) / (j : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_div_atTop_nhds_zero_nat (stabK α * Real.logb 2 3))
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    have hcomp := theorem1_pauli_comparison hα (dmPow ρ j)
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    rw [Real.norm_eq_abs, ← sub_div, abs_of_nonneg (div_nonneg hcomp.1 (le_of_lt hjpos))]
    exact div_le_div_of_nonneg_right hcomp.2 (le_of_lt hjpos)
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hzero)

end InfoTheory.PaperProofs.StabilizerRoof
