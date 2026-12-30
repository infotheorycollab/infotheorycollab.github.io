import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Duality
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Schmidt Decomposition and Vidal–Tarrach Bound

Proves:
- `exists_schmidt_decomp`: Schmidt decomposition `|v⟩ = (U_A ⊗ U_B) ∑_{i<m} s_i |i, i⟩` (`m ≤ n`).
- `vidal_tarrach_pure_sep`: `I + 2 |ψ⟩⟨ψ| ∈ SEP_{m,n}` via an explicit `4^m`-point finite phase average.
- `vidal_tarrach_mu1_neg`: `μ_1^-(W) ≤ (1/2) Tr(W)` for every `W ∈ W_{m,n}` (`1 ≤ m ≤ n`).
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds

/-- **Schmidt Decomposition:** For `m ≤ n`, every vector `v : Fin m × Fin n → ℂ` admits
    unitaries `U ∈ U(m)`, `V ∈ U(n)` and nonincreasing `s : Fin m → ℝ` (`s_i ≥ 0`) such that
    `v = (U ⊗ V) (∑_{i : Fin m} s_i |i, i⟩)` and `∑_i s_i^2 = ∑_p ‖v p‖^2`. -/
theorem exists_schmidt_decomp {m n : ℕ} (hmn : m ≤ n) (v : Fin m × Fin n → ℂ) :
    ∃ (U : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin n) (Fin n) ℂ) (s : Fin m → ℝ),
      U ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
      V ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      Antitone s ∧
      (∀ i, 0 ≤ s i) ∧
      (∑ i : Fin m, s i ^ 2 = ∑ p : Fin m × Fin n, ‖v p‖ ^ 2) ∧
      v = (kronProd U V).mulVec (fun p => if p.1.1 = p.2.1 then (s p.1 : ℂ) else 0) := by
  let M : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => v (i, j)
  have hMM : (M * Mᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Mᴴ
  let σ : Equiv.Perm (Fin m) := Tuple.sort hMM.isHermitian.eigenvalues
  let π : Fin m ≃ Fin m := Fin.revPerm.trans σ
  let P : Matrix (Fin m) (Fin m) ℂ := permMat π
  have hP_unit : P ∈ Matrix.unitaryGroup (Fin m) ℂ := permMat_mem_unitaryGroup π
  obtain ⟨U₀, hU₀_mem, hU₀_spec⟩ : ∃ U₀ : Matrix (Fin m) (Fin m) ℂ,
      U₀ ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
      M * Mᴴ = U₀ * Matrix.diagonal (fun i => (hMM.isHermitian.eigenvalues i : ℂ)) * U₀ᴴ :=
    ⟨(hMM.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ),
      hMM.isHermitian.eigenvectorUnitary.2, by
      simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hMM.isHermitian.spectral_theorem⟩
  have hU₀l : U₀ᴴ * U₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU₀_mem
  obtain ⟨U, hU_eq⟩ : ∃ U : Matrix (Fin m) (Fin m) ℂ, U = U₀ * P := ⟨U₀ * P, rfl⟩
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin m) ℂ :=
    hU_eq ▸ Submonoid.mul_mem _ hU₀_mem hP_unit
  let s : Fin m → ℝ := fun i => Real.sqrt (hMM.isHermitian.eigenvalues (π i))
  have hs0 : ∀ i, 0 ≤ s i := fun _ => Real.sqrt_nonneg _
  have hs_anti : Antitone s := fun i j hij =>
    Real.sqrt_le_sqrt (Tuple.monotone_sort hMM.isHermitian.eigenvalues (Fin.rev_le_rev.mpr hij))
  obtain ⟨A, hA_eq_def⟩ : ∃ A : Matrix (Fin m) (Fin n) ℂ, A = Uᴴ * M := ⟨Uᴴ * M, rfl⟩
  have hAA : A * Aᴴ = Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) := by
    set D := Matrix.diagonal (fun i => (hMM.isHermitian.eigenvalues i : ℂ))
    have hstep2 : U₀ᴴ * (M * Mᴴ) * U₀ = D := by
      rw [hU₀_spec]
      calc U₀ᴴ * (U₀ * D * U₀ᴴ) * U₀
          = (U₀ᴴ * U₀) * D * (U₀ᴴ * U₀) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hU₀l, Matrix.one_mul, Matrix.mul_one]
    calc A * Aᴴ = Pᴴ * (U₀ᴴ * (M * Mᴴ) * U₀) * P := by
            rw [hA_eq_def, hU_eq]
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Pᴴ * D * P := by rw [hstep2]
      _ = Matrix.diagonal (fun i => (hMM.isHermitian.eigenvalues (π i) : ℂ)) :=
            permMat_conjTranspose_mul_diagonal_mul π _
      _ = Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) := by
            congr 1; ext i; simp only [s]; rw [Real.sq_sqrt (hMM.eigenvalues_nonneg _)]
  let rowVec : Fin n → EuclideanSpace ℂ (Fin n) := fun j =>
    if h : j.1 < m then
      let i : Fin m := ⟨j.1, h⟩
      WithLp.toLp 2 (fun c : Fin n => ((s i)⁻¹ : ℂ) * A i c)
    else 0
  let activeSet : Set (Fin n) := { j : Fin n | ∃ h : j.1 < m, 0 < s ⟨j.1, h⟩ }
  have horth : Orthonormal ℂ (activeSet.domRestrict rowVec) := by
    rw [orthonormal_iff_ite]
    intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    rcases hj₁ with ⟨h₁, hs₁⟩
    rcases hj₂ with ⟨h₂, hs₂⟩
    simp only [Set.domRestrict_apply, rowVec, h₁, h₂, ↓reduceDIte]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hsum : (WithLp.toLp 2 (fun c : Fin n => ((s ⟨j₂.1, h₂⟩)⁻¹ : ℂ) * A ⟨j₂.1, h₂⟩ c)).ofLp ⬝ᵥ
        star (WithLp.toLp 2 (fun c : Fin n => ((s ⟨j₁.1, h₁⟩)⁻¹ : ℂ) * A ⟨j₁.1, h₁⟩ c)).ofLp =
        (((s ⟨j₂.1, h₂⟩)⁻¹ * (s ⟨j₁.1, h₁⟩)⁻¹ : ℝ) : ℂ) * (A * Aᴴ) ⟨j₂.1, h₂⟩ ⟨j₁.1, h₁⟩ := by
      simp only [dotProduct, Pi.star_apply, WithLp.ofLp_toLp, star_mul,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Complex.ofReal_mul,
        Complex.ofReal_inv]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hsc1 : star (((s ⟨j₁.1, h₁⟩)⁻¹ : ℂ)) = ((s ⟨j₁.1, h₁⟩)⁻¹ : ℂ) := by
        rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv]
      rw [hsc1]
      ring
    rw [hsum, hAA, Matrix.diagonal_apply]
    by_cases heq : (⟨j₂.1, h₂⟩ : Fin m) = ⟨j₁.1, h₁⟩
    · have hj : (⟨j₁, ⟨h₁, hs₁⟩⟩ : activeSet) = ⟨j₂, ⟨h₂, hs₂⟩⟩ :=
        Subtype.ext (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq.symm))
      rw [if_pos heq, if_pos hj]
      rw [← heq]
      push_cast
      have hne : (s ⟨j₂.1, h₂⟩ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₂.ne'
      field_simp [hne]
    · have hj : (⟨j₁, ⟨h₁, hs₁⟩⟩ : activeSet) ≠ ⟨j₂, ⟨h₂, hs₂⟩⟩ := fun h =>
        heq (Fin.ext (congrArg (fun x : activeSet => x.1.1) h.symm))
      rw [if_neg heq, if_neg hj, mul_zero]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by
    simp
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun c j => b j c
  have hV_unit : V ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext j₁ j₂
    change (Vᴴ * V) j₁ j₂ = (1 : Matrix (Fin n) (Fin n) ℂ) j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, Matrix.one_apply]
    have hinner := orthonormal_iff_ite.mp b.orthonormal j₁ j₂
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [dotProduct, Pi.star_apply, mul_comm] using hinner
  refine ⟨U, V, s, hU_unit, hV_unit, hs_anti, hs0, ?_, ?_⟩
  · have htr : (A * Aᴴ).trace.re = ∑ i : Fin m, s i ^ 2 := by
      rw [hAA, Matrix.trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by norm_cast
    rw [← htr]
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_unit
    have htr2 : (A * Aᴴ).trace = (M * Mᴴ).trace := by
      rw [hA_eq_def]
      calc (Uᴴ * M * (Uᴴ * M)ᴴ).trace
          = (Uᴴ * M * (Mᴴ * U)).trace := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        _ = (U * (Uᴴ * M * Mᴴ)).trace := by
              rw [← Matrix.mul_assoc (Uᴴ * M) Mᴴ U, Matrix.trace_mul_comm _ U]
        _ = ((U * Uᴴ) * (M * Mᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = (M * Mᴴ).trace := by rw [hUU, Matrix.one_mul]
    rw [htr2]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      M, Matrix.of_apply, Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [complex_mul_star_self]; norm_cast
  · have hA_eq : ∀ (i : Fin m) (c : Fin n),
        A i c = (s i : ℂ) * V c ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ := by
      intro i c
      by_cases hsi : s i = 0
      · have hnorm : ∑ l : Fin n, ‖A i l‖ ^ 2 = 0 := by
          have h := congr_fun (congr_fun hAA i) i
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, hsi,
            zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero] at h
          have hre := congrArg Complex.re h
          simp only [Complex.re_sum, Complex.zero_re] at hre
          rw [← hre]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [complex_mul_star_self]; norm_cast
        have hsq : ‖A i c‖ ^ 2 = 0 :=
          le_antisymm
            (hnorm ▸ Finset.single_le_sum (f := fun l => ‖A i l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ c))
            (sq_nonneg _)
        have hzero : A i c = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        simp [hsi, hzero]
      · have hspos : 0 < s i := lt_of_le_of_ne (hs0 i) (Ne.symm hsi)
        have hmem : (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin n) ∈ activeSet := ⟨i.2, hspos⟩
        have hbi := hb ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ hmem
        simp only [V, Matrix.of_apply, hbi, rowVec, i.2, ↓reduceDIte]
        have hne : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsi
        change A i c = (s i : ℂ) * (((s i)⁻¹ : ℂ) * A i c)
        field_simp [hne]
    ext ⟨i, a⟩
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_unit
    have hM_eq : M = U * A := by
      calc M = (U * Uᴴ) * M := by rw [hUU, Matrix.one_mul]
        _ = U * A := by rw [hA_eq_def, Matrix.mul_assoc]
    have h1 : v (i, a) = (U * A) i a := by
      change M i a = (U * A) i a
      rw [hM_eq]
    rw [h1, Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct, kronProd, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hA_eq k a]
    symm
    rw [Finset.sum_eq_single ⟨k.1, lt_of_lt_of_le k.2 hmn⟩]
    · simp only [↓reduceIte]; ring
    · intro c _ hc
      have hne : k.1 ≠ c.1 := fun h => hc (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Fourth root of unity `i^a` for `a : Fin 4`. -/
private def phase4 (a : Fin 4) : ℂ :=
  match a with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Complex.I
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -Complex.I

private lemma phase4_mul_star (a : Fin 4) : phase4 a * star (phase4 a) = 1 := by
  fin_cases a <;> simp [phase4, Complex.I_mul_I]

private lemma sum_phase4 : ∑ a : Fin 4, phase4 a = 0 := by
  simp [Fin.sum_univ_four, phase4]

private lemma sum_star_phase4 : ∑ a : Fin 4, star (phase4 a) = 0 := by
  simp [Fin.sum_univ_four, phase4]

private lemma sum_phase4_sq : ∑ a : Fin 4, phase4 a * phase4 a = 0 := by
  simp [Fin.sum_univ_four, phase4, Complex.I_mul_I]

private lemma phase4_four_point_sum {m : ℕ} (i a j b : Fin m) :
    (∑ ω : Fin m → Fin 4,
      phase4 (ω i) * star (phase4 (ω a)) * star (phase4 (ω j)) * phase4 (ω b)) =
    if (i = a ∧ j = b) ∨ (i = j ∧ a = b ∧ i ≠ a) then (4 ^ m : ℂ) else 0 := by
  let factor : Fin m → Fin 4 → ℂ := fun k c =>
    (if k = i then phase4 c else 1) *
    (if k = a then star (phase4 c) else 1) *
    (if k = j then star (phase4 c) else 1) *
    (if k = b then phase4 c else 1)
  have hprod_eq : ∀ ω : Fin m → Fin 4,
      phase4 (ω i) * star (phase4 (ω a)) * star (phase4 (ω j)) * phase4 (ω b) =
      ∏ k : Fin m, factor k (ω k) := by
    intro ω
    simp only [factor, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum]
  by_cases h1 : i = a ∧ j = b
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [true_and, true_or, ↓reduceIte]
    have hfac : ∀ k : Fin m, ∑ c : Fin 4, factor k c = 4 := by
      intro k
      simp only [factor]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki; subst hkj
        simp [Fin.sum_univ_four, phase4, Complex.I_mul_I]; norm_num
      · subst hki
        simp [hkj, Fin.sum_univ_four, phase4, Complex.I_mul_I]; norm_num
      · subst hkj
        simp [hki, Fin.sum_univ_four, phase4, Complex.I_mul_I]; norm_num
      · simp [hki, hkj]
    simp [hfac]
  · by_cases h2 : i = j ∧ a = b ∧ i ≠ a
    · rcases h2 with ⟨rfl, rfl, hne⟩
      simp only [h1, false_or, true_and, hne, ne_eq, not_false_eq_true, ↓reduceIte]
      have hfac : ∀ k : Fin m, ∑ c : Fin 4, factor k c = 4 := by
        intro k
        simp only [factor]
        by_cases hki : k = i
        · subst hki
          simp [hne, Fin.sum_univ_four, phase4, Complex.I_mul_I]; norm_num
        · by_cases hka : k = a
          · subst hka
            simp [hki, Fin.sum_univ_four, phase4, Complex.I_mul_I]; norm_num
          · simp [hki, hka]
      simp [hfac]
    · simp only [h1, h2, or_self, ↓reduceIte]
      refine Finset.prod_eq_zero (i := if i ≠ a ∧ i ≠ j then i else if a ≠ i ∧ a ≠ b then a else j)
        (Finset.mem_univ _) ?_
      by_cases hia : i = a
      · subst hia
        have hjb : j ≠ b := fun h => h1 ⟨rfl, h⟩
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        by_cases hji : j = i
        · subst hji
          simp [factor, hjb, Fin.sum_univ_four, phase4, Complex.I_mul_I]
        · simp [factor, hji, hjb, Fin.sum_univ_four, phase4]
      · by_cases hij : i = j
        · subst hij
          have hab : a ≠ b := fun h => h2 ⟨rfl, h, hia⟩
          simp only [hia, ne_eq, not_false_eq_true, not_true_eq_false, and_false, ↓reduceIte,
            Ne.symm hia, hab, and_self]
          simp [factor, Ne.symm hia, hab, Fin.sum_univ_four, phase4]
        · simp only [hia, hij, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          by_cases hib : i = b
          · subst hib
            simp [factor, hia, hij, Fin.sum_univ_four, phase4, Complex.I_mul_I]
          · simp [factor, hia, hij, hib, Fin.sum_univ_four, phase4]

/-- Explicit `4^m`-point finite phase-average proof that `I + 2 |ψ⟩⟨ψ| ∈ SEP_{m,n}`
    for every unit vector `|ψ⟩` (`m ≤ n`). -/
theorem vidal_tarrach_pure_sep {m n : ℕ} (hmn : m ≤ n) (ψ : Fin m × Fin n → ℂ)
    (hψ : ∑ p : Fin m × Fin n, ‖ψ p‖ ^ 2 = 1) :
    IsSeparable (1 + (2 : ℂ) • ketbra ψ) := by
  obtain ⟨U, V, s, hU, hV, _, hs0, hs_sum, hψ_eq⟩ := exists_schmidt_decomp hmn ψ
  rw [hψ] at hs_sum
  let ψ₀ : Fin m × Fin n → ℂ := fun p => if p.1.1 = p.2.1 then (s p.1 : ℂ) else 0
  have hUV_unit : kronProd U V ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ :=
    kronProd_mem_unitaryGroup hU hV
  have hUV_mul : kronProd U V * (kronProd U V)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hUV_unit
  have hconj : 1 + (2 : ℂ) • ketbra ψ =
      kronProd U V * (1 + (2 : ℂ) • ketbra ψ₀) * (kronProd U V)ᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUV_mul,
      Matrix.mul_smul, Matrix.smul_mul, ketbra_conj_unitary, ← hψ_eq]
  rw [hconj]
  refine isSeparable_conj_kronProd U V ?_
  let x : (Fin m → Fin 4) → Fin m → ℂ := fun ω i => phase4 (ω i) * (Real.sqrt (s i) : ℂ)
  let y : (Fin m → Fin 4) → Fin n → ℂ := fun ω a =>
    if h : a.1 < m then star (phase4 (ω ⟨a.1, h⟩)) * (Real.sqrt (s ⟨a.1, h⟩) : ℂ) else 0
  let c0 : ℝ := (1 : ℝ) / ((4 : ℝ) ^ m)
  have hc0 : 0 ≤ c0 := div_nonneg zero_le_one (pow_nonneg (by norm_num) m)
  let S : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    (c0 : ℂ) • ∑ ω : Fin m → Fin 4, ketbra (tensorVec (x ω) (y ω))
  have hS_sep : IsSeparable S :=
    isSeparable_smul_real hc0
      (isSeparable_sum Finset.univ _ fun ω _ => isSeparable_ketbra_tensorVec _ _)
  let diagCoeff : Fin m × Fin n → ℝ := fun p =>
    if h : p.2.1 < m then
      if p.1.1 = p.2.1 then 1 else 1 - 2 * s p.1 * s ⟨p.2.1, h⟩
    else 1
  have hdiag_nonneg : ∀ p : Fin m × Fin n, 0 ≤ diagCoeff p := by
    intro ⟨i, a⟩
    simp only [diagCoeff]
    split_ifs with ha heq
    · exact zero_le_one
    · have hne : i ≠ ⟨a.1, ha⟩ := fun h => heq (congrArg Fin.val h)
      have hsum2 : s i ^ 2 + s ⟨a.1, ha⟩ ^ 2 ≤ 1 := by
        rw [← hs_sum]
        calc s i ^ 2 + s ⟨a.1, ha⟩ ^ 2
            = ∑ k ∈ ({i, ⟨a.1, ha⟩} : Finset (Fin m)), s k ^ 2 := by
                rw [Finset.sum_pair hne]
          _ ≤ ∑ k : Fin m, s k ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      nlinarith [sq_nonneg (s i - s ⟨a.1, ha⟩)]
    · exact zero_le_one
  have hdecomp : 1 + (2 : ℂ) • ketbra ψ₀ =
      (2 : ℂ) • S + ∑ p : Fin m × Fin n,
        (diagCoeff p : ℂ) • ketbra (tensorVec (stdBasis p.1) (stdBasis p.2)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hdiag_entry : (∑ p : Fin m × Fin n,
        (diagCoeff p : ℂ) • ketbra (tensorVec (stdBasis p.1) (stdBasis p.2))) (i, a) (j, b) =
        if (i, a) = (j, b) then (diagCoeff (i, a) : ℂ) else 0 := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ketbra, vecOuter, tensorVec,
        stdBasis, Matrix.of_apply, star_mul]
      by_cases hij : (i, a) = (j, b)
      · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
        rw [if_pos rfl, Finset.sum_eq_single (i, a)]
        · simp
        · intro p _ hp
          by_cases h1 : i = p.1
          · have h2 : a ≠ p.2 := fun h => hp (Prod.ext h1.symm h.symm)
            simp [h1, h2]
          · simp [h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hij]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases h1 : i = p.1 ∧ a = p.2
        · have h2 : ¬(j = p.1 ∧ b = p.2) := fun h => hij (Prod.ext (h1.1.trans h.1.symm) (h1.2.trans h.2.symm))
          by_cases hj : j = p.1
          · have hb : b ≠ p.2 := fun h => h2 ⟨hj, h⟩
            simp [hb]
          · simp [hj]
        · by_cases hi : i = p.1
          · have ha : a ≠ p.2 := fun h => h1 ⟨hi, h⟩
            simp [ha]
          · simp [hi]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hdiag_entry]
    by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
    · have hS_entry : S (i, a) (j, b) =
          if (i.1 = a.1 ∧ j.1 = b.1) ∨ (i = j ∧ a = b ∧ i.1 ≠ a.1) then
            (Real.sqrt (s i) * Real.sqrt (s ⟨a.1, ha⟩) *
              Real.sqrt (s j) * Real.sqrt (s ⟨b.1, hb⟩) : ℂ)
          else 0 := by
        simp only [S, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ketbra, vecOuter,
          tensorVec, x, y, ha, hb, ↓reduceDIte, Matrix.of_apply, star_mul, Complex.star_def,
          map_mul, Complex.conj_conj, Complex.conj_ofReal]
        have hpull : ∑ ω : Fin m → Fin 4,
            phase4 (ω i) * (Real.sqrt (s i) : ℂ) *
              ((starRingEnd ℂ) (phase4 (ω ⟨a.1, ha⟩)) * (Real.sqrt (s ⟨a.1, ha⟩) : ℂ)) *
              (phase4 (ω ⟨b.1, hb⟩) * (Real.sqrt (s ⟨b.1, hb⟩) : ℂ) *
                ((Real.sqrt (s j) : ℂ) * (starRingEnd ℂ) (phase4 (ω j)))) =
            (Real.sqrt (s i) * Real.sqrt (s ⟨a.1, ha⟩) * Real.sqrt (s j) * Real.sqrt (s ⟨b.1, hb⟩) : ℂ) *
              ∑ ω : Fin m → Fin 4,
                phase4 (ω i) * star (phase4 (ω ⟨a.1, ha⟩)) * star (phase4 (ω j)) * phase4 (ω ⟨b.1, hb⟩) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          simp only [Complex.star_def]; ring
        rw [hpull, phase4_four_point_sum i ⟨a.1, ha⟩ j ⟨b.1, hb⟩]
        have hcond : ((i = ⟨a.1, ha⟩ ∧ j = ⟨b.1, hb⟩) ∨ (i = j ∧ (⟨a.1, ha⟩ : Fin m) = ⟨b.1, hb⟩ ∧ i ≠ ⟨a.1, ha⟩)) ↔
            ((i.1 = a.1 ∧ j.1 = b.1) ∨ (i = j ∧ a = b ∧ i.1 ≠ a.1)) := by
          simp [Fin.ext_iff]
        rw [if_congr hcond rfl rfl]
        split_ifs
        · have h4 : ((4 : ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
          simp only [c0, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_ofNat]
          field_simp [h4]
        · ring
      rw [hS_entry]
      simp only [ketbra, vecOuter, Matrix.of_apply, ψ₀, diagCoeff, ha, ↓reduceDIte]
      by_cases hia : i.1 = a.1 <;> by_cases hjb : j.1 = b.1 <;> by_cases hij : (i, a) = (j, b)
      · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
        simp only [hia, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        have hia' : (⟨a.1, ha⟩ : Fin m) = i := Fin.ext hia.symm
        rw [hia']
        have hsq : (Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ) = (s i : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs0 i)]
        calc 1 + 2 * ((s i : ℂ) * (s i : ℂ))
            = 2 * (((Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ)) *
                ((Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ))) + 1 := by rw [hsq]; ring
          _ = 2 * ((Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ) *
                (Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ)) + 1 := by ring
      · simp only [hia, hjb, hij, ↓reduceIte, true_and, true_or, Complex.star_def, Complex.conj_ofReal]
        have hia' : (⟨a.1, ha⟩ : Fin m) = i := Fin.ext hia.symm
        have hjb' : (⟨b.1, hb⟩ : Fin m) = j := Fin.ext hjb.symm
        rw [hia', hjb']
        have hsqi : (Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ) = (s i : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs0 i)]
        have hsqj : (Real.sqrt (s j) : ℂ) * (Real.sqrt (s j) : ℂ) = (s j : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs0 j)]
        calc 0 + 2 * ((s i : ℂ) * (s j : ℂ))
            = 2 * (((Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ)) *
                ((Real.sqrt (s j) : ℂ) * (Real.sqrt (s j) : ℂ))) + 0 := by rw [hsqi, hsqj]; ring
          _ = 2 * ((Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ) *
                (Real.sqrt (s j) : ℂ) * (Real.sqrt (s j) : ℂ)) + 0 := by ring
      · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩; exact absurd hia hjb
      · have hne_ab : ¬(i = j ∧ a = b) := fun h => hij (Prod.ext h.1 h.2)
        simp [hia, hjb, hij, hne_ab]
      · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩; exact absurd hjb hia
      · have hne_ab : ¬(i = j ∧ a = b) := fun h => hij (Prod.ext h.1 h.2)
        simp [hia, hjb, hij, hne_ab]
      · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
        simp only [hia, ↓reduceIte, ne_eq, not_false_eq_true, and_self, or_true]
        have hsqi : (Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ) = (s i : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs0 i)]
        have hsqa : (Real.sqrt (s ⟨a.1, ha⟩) : ℂ) * (Real.sqrt (s ⟨a.1, ha⟩) : ℂ) =
            (s ⟨a.1, ha⟩ : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs0 _)]
        push_cast
        calc (1 : ℂ) + 2 * (0 * star 0)
            = 2 * (((Real.sqrt (s i) : ℂ) * (Real.sqrt (s i) : ℂ)) *
                ((Real.sqrt (s ⟨a.1, ha⟩) : ℂ) * (Real.sqrt (s ⟨a.1, ha⟩) : ℂ))) +
                (1 - 2 * (s i : ℂ) * (s ⟨a.1, ha⟩ : ℂ)) := by rw [hsqi, hsqa]; ring
          _ = 2 * ((Real.sqrt (s i) : ℂ) * (Real.sqrt (s ⟨a.1, ha⟩) : ℂ) *
                (Real.sqrt (s i) : ℂ) * (Real.sqrt (s ⟨a.1, ha⟩) : ℂ)) +
                (1 - 2 * (s i : ℂ) * (s ⟨a.1, ha⟩ : ℂ)) := by ring
      · have hne_ab : ¬(i = j ∧ a = b) := fun h => hij (Prod.ext h.1 h.2)
        simp [hia, hjb, hij, hne_ab]
    · have hS0 : S (i, a) (j, b) = 0 := by
        simp [S, ketbra, vecOuter, tensorVec, y, hb]
      have hjb : j.1 ≠ b.1 := fun h => hb (h ▸ j.2)
      by_cases hij : (i, a) = (j, b)
      · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
        exact absurd ha hb
      · simp [hS0, ketbra, vecOuter, ψ₀, hjb, hij]
    · have hS0 : S (i, a) (j, b) = 0 := by
        simp [S, ketbra, vecOuter, tensorVec, y, ha]
      have hia : i.1 ≠ a.1 := fun h => ha (h ▸ i.2)
      by_cases hij : (i, a) = (j, b)
      · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
        exact absurd hb ha
      · simp [hS0, ketbra, vecOuter, ψ₀, hia, hij]
    · have hS0 : S (i, a) (j, b) = 0 := by
        simp [S, ketbra, vecOuter, tensorVec, y, ha]
      have hia : i.1 ≠ a.1 := fun h => ha (h ▸ i.2)
      by_cases hij : (i, a) = (j, b)
      · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
        simp [hS0, ketbra, vecOuter, ψ₀, hia, diagCoeff, ha]
      · simp [hS0, ketbra, vecOuter, ψ₀, hia, hij]
  rw [hdecomp]
  exact isSeparable_add (isSeparable_smul_real (by norm_num) hS_sep)
    (isSeparable_sum Finset.univ _ fun p _ =>
      isSeparable_smul_real (hdiag_nonneg p) (isSeparable_ketbra_tensorVec _ _))

/-- **Vidal–Tarrach Rank-One Witness Bound:** Every block-positive operator `W ∈ W_{m,n}`
    (`1 ≤ m ≤ n`) satisfies `μ_1^-(W) ≤ (1/2) Tr(W)`. -/
theorem vidal_tarrach_mu1_neg {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hW : IsBlockPositive W) :
    eigNegPart hW.1 ⟨0, by simp [Nat.mul_pos hm (lt_of_lt_of_le hm hmn)]⟩ ≤ W.trace.re / 2 := by
  have hpos : 0 < Fintype.card (Fin m × Fin n) := by
    simp [Nat.mul_pos hm (lt_of_lt_of_le hm hmn)]
  unfold eigNegPart
  rw [max_le_iff]
  refine ⟨by linarith [isBlockPositive_trace_nonneg hW], ?_⟩
  let e := Fintype.equivFin (Fin m × Fin n)
  let σ := Tuple.sort (hW.1.eigenvalues ∘ e.symm)
  let i₀ : Fin m × Fin n := e.symm (σ ⟨0, hpos⟩)
  let U : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    (hW.1.eigenvectorUnitary : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
  let ψ : Fin m × Fin n → ℂ := fun p => U p i₀
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hW.1.eigenvectorUnitary.2
  have hψ_norm : ∑ p : Fin m × Fin n, ‖ψ p‖ ^ 2 = 1 := by
    have h := congr_fun (congr_fun hUU i₀) i₀
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    have hre := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [ψ]
    rw [complex_star_mul_self]; norm_cast
  have hψ_quad : (W * ketbra ψ).trace.re = eigAsc hW.1 ⟨0, hpos⟩ := by
    rw [trace_mul_ketbra]
    have hspec : W = U * Matrix.diagonal (fun i => (hW.1.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hW.1.spectral_theorem
    have hUψ : Uᴴ.mulVec ψ = stdBasis i₀ := by
      ext j
      have h := congr_fun (congr_fun hUU j) i₀
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, ψ, stdBasis, Matrix.one_apply] using h
    have hvec : star ψ ᵥ* U = star (stdBasis i₀) := by
      ext j
      have h := congr_fun (congr_fun hUU i₀) j
      simp only [Matrix.vecMul, dotProduct, Pi.star_apply, stdBasis]
      have h' : ∑ p, star (U p i₀) * U p j = if i₀ = j then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      simpa [ψ, eq_comm] using h'
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec,
      ← Matrix.mulVec_mulVec, hUψ]
    simp [dotProduct, Matrix.mulVec_diagonal, stdBasis, eigAsc, i₀, e, σ]
  have hsep := vidal_tarrach_pure_sep hmn ψ hψ_norm
  have hnonneg := isBlockPositive_trace_mul_separable hW hsep
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, hψ_quad] at hnonneg
  linarith

end InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds
