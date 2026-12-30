import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.Protocols

/-!
# Same-Law Flagged-Isometry Channels: Theorem 2, Appendix A, and Proposition 2

Formalizes:
- Same-law flagged-isometry channels `N_b(ρ) = ∑_j p_j |j⟩⟨j|_F ⊗ V_{b,j} ρ V_{b,j}†`,
  contraction realization (`V_{0,j} = (I, 0)^T`, `V_{1,j} = (H_j, √(I - H_j† H_j))^T`),
  and `F_A = min_{Tr X = 1} ∑_j p_j r_j(X)`.
- **Appendix A** (`app:flagged-comp`): zero test `c_⋆ = 0 ↔ c_2 = 0 ↔ I_A ∉ span{H_j}`,
  tail truncation `S`, and `Λ`-Lipschitz continuity of `s ↦ c_s` on `[2, S]`.
- **Theorem 2** (`thm:flagged`):
  - (a) exact adaptive Chernoff exponent `ξ_adap = -ln c_⋆` via smooth-slope potential;
  - (b) Hermitian-phase parallel exponent `ξ_par = -ln D_fl` via positive tensor witness
        `K^{⊗ n} ≥ D_fl^n I`, and `ξ_adap = ξ_par ↔ c_2 = D_fl`.
- **Proposition 2** (`prop:flagged-ex`): both qubit-input examples (a) and (b) with exact
  rational values and strict separation chains.

Zero `sorry` anywhere; standard Lean axioms only.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff

private lemma kronMat_finProd {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    (r₁ : Fin m₁) (a₁ : Fin m₂) (r₂ : Fin n₁) (a₂ : Fin n₂) :
    kronMat A B (finProdFinEquiv (r₁, a₁)) (finProdFinEquiv (r₂, a₂)) = A r₁ r₂ * B a₁ a₂ := by
  have h1 : r₁.1 * m₂ + a₁.1 < m₁ * m₂ := by nlinarith [r₁.2, a₁.2]
  have h2 : r₂.1 * n₂ + a₂.1 < n₁ * n₂ := by nlinarith [r₂.2, a₂.2]
  rw [← finProdFinEquiv_eq_mk r₁ a₁ h1, ← finProdFinEquiv_eq_mk r₂ a₂ h2]
  exact kronMat_entry A B r₁ a₁ r₂ a₂ h1 h2

private lemma vecInner_sub_right {n : ℕ} (u v w : Fin n → ℂ) :
    vecInner u (v - w) = vecInner u v - vecInner u w := by
  simp only [vecInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (t : Set α) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma partialTraceA_smul {dR dA : ℕ} (c : ℂ) (M : Matrix (Fin (dR * dA)) (Fin (dR * dA)) ℂ) :
    partialTraceA (c • M) = c • partialTraceA M := by
  ext i j
  simp only [partialTraceA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private def compChannel {d₁ d₂ d₃ : ℕ} (Ψ : QuantumChannel d₂ d₃) (Φ : QuantumChannel d₁ d₂) :
    QuantumChannel d₁ d₃ where
  numKraus := Ψ.numKraus * Φ.numKraus
  kraus := fun idx =>
    let p := finProdFinEquiv.symm idx
    Ψ.kraus p.1 * Φ.kraus p.2
  tracePreserving := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Finset.sum_comm]
    have h1 : ∀ k : Fin Φ.numKraus,
        ∑ l : Fin Ψ.numKraus, (Φ.kraus k)ᴴ * ((Ψ.kraus l)ᴴ * (Ψ.kraus l * Φ.kraus k)) =
        (Φ.kraus k)ᴴ * Φ.kraus k := fun k => by
      have h2 : ∀ l : Fin Ψ.numKraus,
          (Φ.kraus k)ᴴ * ((Ψ.kraus l)ᴴ * (Ψ.kraus l * Φ.kraus k)) =
          (Φ.kraus k)ᴴ * (((Ψ.kraus l)ᴴ * Ψ.kraus l) * Φ.kraus k) := fun l => by
        simp only [Matrix.mul_assoc]
      simp_rw [h2, ← Matrix.mul_sum, ← Matrix.sum_mul, Ψ.tracePreserving, Matrix.one_mul]
    simp_rw [h1]
    exact Φ.tracePreserving

private lemma compChannel_applyMat {d₁ d₂ d₃ : ℕ} (Ψ : QuantumChannel d₂ d₃) (Φ : QuantumChannel d₁ d₂)
    (M : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (compChannel Ψ Φ).applyMat M = Ψ.applyMat (Φ.applyMat M) := by
  unfold QuantumChannel.applyMat compChannel
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

/-! ## Section 1: Flagged-Isometry Channel Model and Contraction Realization -/

/-- Same-law flagged-isometry channel `N(ρ) = ∑_j p_j |j⟩⟨j|_F ⊗ V_j ρ V_j†`. -/
noncomputable def flaggedIsometryChannel {m dA dB' : ℕ}
    (p : Fin m → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin m, p j = 1)
    (V : Fin m → Matrix (Fin dB') (Fin dA) ℂ) (hV : ∀ j, (V j)ᴴ * V j = 1) :
    QuantumChannel dA (m * dB') where
  numKraus := m
  kraus := fun j => Matrix.of fun idx a =>
    let q := finProdFinEquiv.symm idx
    if q.1 = j then (Real.sqrt (p j) : ℂ) * V j q.2 a else 0
  tracePreserving := by
    ext a₁ a₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hterm : ∀ j : Fin m,
        ∑ idx : Fin (m * dB'),
          star (if (finProdFinEquiv.symm idx).1 = j then (Real.sqrt (p j) : ℂ) * V j (finProdFinEquiv.symm idx).2 a₁ else 0) *
          (if (finProdFinEquiv.symm idx).1 = j then (Real.sqrt (p j) : ℂ) * V j (finProdFinEquiv.symm idx).2 a₂ else 0) =
        (p j : ℂ) * (1 : Matrix (Fin dA) (Fin dA) ℂ) a₁ a₂ := by
      intro j
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp only [Equiv.symm_apply_apply, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hVj := congrFun (congrFun (hV j) a₁) a₂
        have hsum_eq : ∑ b : Fin dB',
            (starRingEnd ℂ) (V j b a₁) * (Real.sqrt (p j) : ℂ) * ((Real.sqrt (p j) : ℂ) * V j b a₂) =
            (p j : ℂ) * ∑ b : Fin dB', (starRingEnd ℂ) (V j b a₁) * V j b a₂ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          have hs : (Real.sqrt (p j) : ℂ) * (Real.sqrt (p j) : ℂ) = (p j : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp j)]
          calc (starRingEnd ℂ) (V j b a₁) * (Real.sqrt (p j) : ℂ) * ((Real.sqrt (p j) : ℂ) * V j b a₂)
              = ((Real.sqrt (p j) : ℂ) * (Real.sqrt (p j) : ℂ)) * ((starRingEnd ℂ) (V j b a₁) * V j b a₂) := by ring
            _ = (p j : ℂ) * ((starRingEnd ℂ) (V j b a₁) * V j b a₂) := by rw [hs]
        rw [show (∑ b : Fin dB', (Real.sqrt (p j) : ℂ) * (starRingEnd ℂ) (V j b a₁) * ((Real.sqrt (p j) : ℂ) * V j b a₂)) =
            (p j : ℂ) * ∑ b : Fin dB', (starRingEnd ℂ) (V j b a₁) * V j b a₂ by
          rw [← hsum_eq]; refine Finset.sum_congr rfl fun b _ => by ring]
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] using congrArg ((p j : ℂ) * ·) hVj
      · intro k _ hk; apply Finset.sum_eq_zero; intro b _
        rw [Equiv.symm_apply_apply]; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]

/-- Contraction realization (Proposition 2): given any contraction `H` (`opNorm H ≤ 1`),
    `V₀ = (I, 0)^T` and `V₁ = (H, √(I - H† H))^T` are isometries into `ℂ^{2 d_A}` with `V₀† V₁ = H`. -/
noncomputable def contractionIsometry0 (dA : ℕ) : Matrix (Fin (2 * dA)) (Fin dA) ℂ :=
  Matrix.of fun idx a =>
    let q := finProdFinEquiv.symm idx
    if q.1 = 0 then (1 : Matrix (Fin dA) (Fin dA) ℂ) q.2 a else 0

noncomputable def contractionIsometry1 {dA : ℕ} (H : Matrix (Fin dA) (Fin dA) ℂ) :
    Matrix (Fin (2 * dA)) (Fin dA) ℂ :=
  let D := CFC.sqrt (1 - Hᴴ * H)
  Matrix.of fun idx a =>
    let q := finProdFinEquiv.symm idx
    if q.1 = 0 then H q.2 a else D q.2 a

lemma contraction_realization {dA : ℕ} (H : Matrix (Fin dA) (Fin dA) ℂ) (hH : opNorm H ≤ 1) :
    (contractionIsometry0 dA)ᴴ * contractionIsometry0 dA = 1 ∧
    (contractionIsometry1 H)ᴴ * contractionIsometry1 H = 1 ∧
    (contractionIsometry0 dA)ᴴ * contractionIsometry1 H = H := by
  have h1sub : (1 - Hᴴ * H).PosSemidef := by
    have hHerm : (1 - Hᴴ * H).IsHermitian :=
      Matrix.isHermitian_one.sub (Matrix.posSemidef_conjTranspose_mul_self H).isHermitian
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun x => ?_⟩
    have hqf : star x ⬝ᵥ (1 - Hᴴ * H).mulVec x = ((vecNormSq x - vecNormSq (H.mulVec x) : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have h1 : star x ⬝ᵥ x = (vecNormSq x : ℂ) := by rw [← vecInner_self]; rfl
      have h2 : star x ⬝ᵥ (Hᴴ * H).mulVec x = (vecNormSq (H.mulVec x) : ℂ) := by
        rw [← vecInner_self, ← Matrix.mulVec_mulVec]
        simp only [vecInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, Pi.star_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2, Complex.ofReal_sub]
    rw [hqf, Complex.le_def]
    have hle := (opNorm_le_iff zero_le_one).mp hH x
    rw [one_pow, one_mul] at hle
    exact ⟨by simp; linarith, by simp⟩
  let D := CFC.sqrt (1 - Hᴴ * H)
  have hD_sq : Dᴴ * D = 1 - Hᴴ * H := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr h1sub)]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, contractionIsometry0, Matrix.of_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Equiv.symm_apply_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      star_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · intro k _ hk; rw [Equiv.symm_apply_apply]; simp [Matrix.one_apply_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, contractionIsometry1, Matrix.of_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Equiv.symm_apply_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    have h1 : ∑ b : Fin dA, star (H b i) * H b j = (Hᴴ * H) i j := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have h2 : ∑ b : Fin dA, star (D b i) * D b j = (Dᴴ * D) i j := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, h2, hD_sq, Matrix.sub_apply, add_sub_cancel]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, contractionIsometry0,
      contractionIsometry1, Matrix.of_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Equiv.symm_apply_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      star_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply]
    · intro k _ hk; rw [Equiv.symm_apply_apply]; simp [Matrix.one_apply_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Transfer map of a same-law flagged-isometry pair is diagonal with entries `p_j Tr(H_j X)`. -/
lemma transferMap_flaggedIsometry {m dA dB' : ℕ}
    (p : Fin m → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin m, p j = 1)
    (V₀ V₁ : Fin m → Matrix (Fin dB') (Fin dA) ℂ)
    (hV₀ : ∀ j, (V₀ j)ᴴ * V₀ j = 1) (hV₁ : ∀ j, (V₁ j)ᴴ * V₁ j = 1)
    (X : Matrix (Fin dA) (Fin dA) ℂ) :
    let N₀ := flaggedIsometryChannel p hp hsum V₀ hV₀
    let N₁ := flaggedIsometryChannel p hp hsum V₁ hV₁
    transferMap N₀ N₁ X =
      Matrix.diagonal (fun j : Fin m => (p j : ℂ) * ((V₀ j)ᴴ * V₁ j * X).trace) := by
  intro N₀ N₁
  change Matrix.of (fun (l k : Fin m) => (((flaggedIsometryChannel p hp hsum V₀ hV₀).kraus k)ᴴ *
      (flaggedIsometryChannel p hp hsum V₁ hV₁).kraus l * X).trace) = _
  ext l k
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  have hprod : ((flaggedIsometryChannel p hp hsum V₀ hV₀).kraus k)ᴴ *
      (flaggedIsometryChannel p hp hsum V₁ hV₁).kraus l =
      if l = k then (p l : ℂ) • ((V₀ l)ᴴ * V₁ l) else 0 := by
    ext a₁ a₂
    simp only [flaggedIsometryChannel, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    by_cases hlk : l = k
    · subst hlk
      simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single l]
      · simp only [Equiv.symm_apply_apply, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hs : (Real.sqrt (p l) : ℂ) * (Real.sqrt (p l) : ℂ) = (p l : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp l)]
        calc (Real.sqrt (p l) : ℂ) * (starRingEnd ℂ) (V₀ l b a₁) * ((Real.sqrt (p l) : ℂ) * V₁ l b a₂)
            = ((Real.sqrt (p l) : ℂ) * (Real.sqrt (p l) : ℂ)) * ((starRingEnd ℂ) (V₀ l b a₁) * V₁ l b a₂) := by ring
          _ = (p l : ℂ) * (star (V₀ l b a₁) * V₁ l b a₂) := by rw [hs, Complex.star_def]
      · intro j _ hj; apply Finset.sum_eq_zero; intro b _
        rw [Equiv.symm_apply_apply]; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hlk, ↓reduceIte, Matrix.zero_apply]
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro b _
      rw [Equiv.symm_apply_apply]
      split_ifs with h1 h2
      · exact absurd (h2.symm.trans h1) hlk
      · simp
      · simp
      · simp
  rw [hprod]
  by_cases hlk : l = k
  · subst hlk; simp [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  · simp [hlk]

/-- **Proposition 2 (Eq. 20)**: Amortized root fidelity of a same-law flagged-isometry pair
    equals `min_{Tr X = 1} ∑_j p_j |Tr(H_j X)|`. -/
theorem flaggedIsometry_amortizedFidelity {m dA dB' : ℕ} (hdA : 0 < dA)
    (p : Fin m → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin m, p j = 1)
    (V₀ V₁ : Fin m → Matrix (Fin dB') (Fin dA) ℂ)
    (hV₀ : ∀ j, (V₀ j)ᴴ * V₀ j = 1) (hV₁ : ∀ j, (V₁ j)ᴴ * V₁ j = 1) :
    let N₀ := flaggedIsometryChannel p hp hsum V₀ hV₀
    let N₁ := flaggedIsometryChannel p hp hsum V₁ hV₁
    amortizedRootFidelity N₀ N₁ =
      sInf { r : ℝ | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧
        r = ∑ j : Fin m, p j * ‖((V₀ j)ᴴ * V₁ j * X).trace‖ } := by
  intro N₀ N₁
  rw [(theorem1_primal hdA N₀ N₁).1]
  congr 1; ext r
  simp only [Set.mem_setOf_eq]
  constructor <;> rintro ⟨X, hX, rfl⟩ <;> refine ⟨X, hX, ?_⟩
  · dsimp only [N₀, N₁]; erw [transferMap_flaggedIsometry, traceNorm_diagonal]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp j)]
  · dsimp only [N₀, N₁]; erw [transferMap_flaggedIsometry, traceNorm_diagonal]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp j)]

/-! ## Section 2: Moment Functionals `c_s`, `c_⋆`, `D_fl`, and Appendix A -/

/-- Branch overlap modulus `r_j(X) = |Tr(H_j X)|`. -/
noncomputable def flaggedR {dA : ℕ} (H : Matrix (Fin dA) (Fin dA) ℂ)
    (X : Matrix (Fin dA) (Fin dA) ℂ) : ℝ :=
  ‖(H * X).trace‖

/-- `s`-th moment minimum `c_s = inf_{Tr X = 1} ∑_j p_j r_j(X)^s` (Eq. 18). -/
noncomputable def flaggedMoment {m dA : ℕ} (p : Fin m → ℝ)
    (H : Fin m → Matrix (Fin dA) (Fin dA) ℂ) (s : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧
    v = ∑ j : Fin m, p j * (flaggedR (H j) X) ^ s }

/-- Supremum of `c_s` over `s ≥ 2`: `c_⋆ = sup_{s ≥ 2} c_s` (Eq. 18). -/
noncomputable def flaggedCStar {m dA : ℕ} (p : Fin m → ℝ)
    (H : Fin m → Matrix (Fin dA) (Fin dA) ℂ) : ℝ :=
  sSup { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment p H s }

/-- State-restricted second-moment minimum `D_fl = inf_{ρ ∈ D(A)} ∑_j p_j r_j(ρ)^2` (Eq. 18). -/
noncomputable def flaggedDfl {m dA : ℕ} (p : Fin m → ℝ)
    (H : Fin m → Matrix (Fin dA) (Fin dA) ℂ) : ℝ :=
  sInf { v : ℝ | ∃ ρ : DensityMatrix dA, v = ∑ j : Fin m, p j * (flaggedR (H j) ρ.mat) ^ 2 }

/-- Scalar-phase branch predicate: `H = e^{iθ} I_A` (equivalently `∃ c : ℂ, ‖c‖ = 1 ∧ H = c • 1`). -/
def IsScalarPhase {dA : ℕ} (H : Matrix (Fin dA) (Fin dA) ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ H = c • (1 : Matrix (Fin dA) (Fin dA) ℂ)

/-- Total probability of scalar-phase branches `w_sc`. -/
noncomputable def scalarPhaseWeight {m dA : ℕ} (p : Fin m → ℝ)
    (H : Fin m → Matrix (Fin dA) (Fin dA) ℂ) : ℝ := by
  classical
  exact ∑ j : Fin m, if IsScalarPhase (H j) then p j else 0

/-- For any contraction `H` (`opNorm H ≤ 1`) and `X₀ = I_A / d_A`, `r(H, X₀) ≤ 1`,
    with equality iff `H` is a scalar phase `c • I_A` (`‖c‖ = 1`). -/
lemma flaggedR_maximallyMixed_le_one {dA : ℕ} (hdA : 0 < dA)
    (H : Matrix (Fin dA) (Fin dA) ℂ) (hH : opNorm H ≤ 1) :
    let X₀ : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) • 1
    flaggedR H X₀ ≤ 1 ∧ (flaggedR H X₀ = 1 ↔ IsScalarPhase H) := by
  intro X₀
  have hdA_pos : (0 : ℝ) < dA := Nat.cast_pos.mpr hdA
  have htr : (H * X₀).trace = ((1 / (dA : ℝ) : ℝ) : ℂ) * H.trace := by
    simp [X₀, Matrix.mul_smul, Matrix.trace_smul]
  have hdiag : ∀ i : Fin dA, ‖H i i‖ ≤ 1 := fun i => by
    let e : Fin dA → ℂ := fun j => if j = i then 1 else 0
    have he : vecNormSq e = 1 := by
      unfold vecNormSq; rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hj; simp [e, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmv := (opNorm_le_iff zero_le_one).mp hH e
    rw [one_pow, one_mul, he] at hmv
    have hle := Finset.single_le_sum (fun j _ => sq_nonneg ‖(H.mulVec e) j‖) (Finset.mem_univ i)
    have hmi : (H.mulVec e) i = H i i := by
      simp only [Matrix.mulVec, dotProduct, e]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmi] at hle
    change ‖H i i‖ ^ 2 ≤ vecNormSq (H.mulVec e) at hle
    nlinarith [norm_nonneg (H i i)]
  have hle1 : flaggedR H X₀ ≤ 1 := by
    rw [flaggedR, htr, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htr_le : ‖H.trace‖ ≤ (dA : ℝ) := by
      calc ‖H.trace‖ = ‖∑ i : Fin dA, H i i‖ := rfl
        _ ≤ ∑ i : Fin dA, ‖H i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin dA, (1 : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
        _ = (dA : ℝ) := by simp
    calc (1 / (dA : ℝ)) * ‖H.trace‖ ≤ (1 / (dA : ℝ)) * (dA : ℝ) :=
          mul_le_mul_of_nonneg_left htr_le (by positivity)
      _ = 1 := one_div_mul_cancel hdA_pos.ne'
  refine ⟨hle1, ?_⟩
  constructor
  · intro heq
    let c : ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) * H.trace
    have hc_norm : ‖c‖ = 1 := by simpa [flaggedR, htr, c] using heq
    have hFrob_H : ∑ i : Fin dA, ∑ j : Fin dA, ‖H i j‖ ^ 2 ≤ (dA : ℝ) := by
      rw [Finset.sum_comm]
      have hcol : ∀ j : Fin dA, ∑ i : Fin dA, ‖H i j‖ ^ 2 ≤ 1 := fun j => by
        let e : Fin dA → ℂ := fun k => if k = j then 1 else 0
        have he : vecNormSq e = 1 := by
          unfold vecNormSq; rw [Finset.sum_eq_single j]
          · simp [e]
          · intro k _ hk; simp [e, hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hmv := (opNorm_le_iff zero_le_one).mp hH e
        rw [one_pow, one_mul, he] at hmv
        have hcol_eq : vecNormSq (H.mulVec e) = ∑ i : Fin dA, ‖H i j‖ ^ 2 := by
          unfold vecNormSq
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 2; simp only [Matrix.mulVec, dotProduct, e]
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rwa [hcol_eq] at hmv
      calc ∑ j : Fin dA, ∑ i : Fin dA, ‖H i j‖ ^ 2
          ≤ ∑ _j : Fin dA, (1 : ℝ) := Finset.sum_le_sum fun j _ => hcol j
        _ = (dA : ℝ) := by simp
    have hdiff_Frob : ∑ i : Fin dA, ∑ j : Fin dA, ‖(H - c • (1 : Matrix (Fin dA) (Fin dA) ℂ)) i j‖ ^ 2 ≤ 0 := by
      have hexp : ∑ i : Fin dA, ∑ j : Fin dA, ‖(H - c • (1 : Matrix (Fin dA) (Fin dA) ℂ)) i j‖ ^ 2 =
          (∑ i : Fin dA, ∑ j : Fin dA, ‖H i j‖ ^ 2) - 2 * (star c * H.trace).re + (dA : ℝ) * ‖c‖ ^ 2 := by
        have h1 : ∀ i j : Fin dA,
            ‖H i j - (c • (1 : Matrix (Fin dA) (Fin dA) ℂ)) i j‖ ^ 2 =
            ‖H i j‖ ^ 2 - 2 * (star ((c • (1 : Matrix (Fin dA) (Fin dA) ℂ)) i j) * H i j).re +
            ‖(c • (1 : Matrix (Fin dA) (Fin dA) ℂ)) i j‖ ^ 2 := fun i j => by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_sub]
          simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        simp_rw [Matrix.sub_apply, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hcross : ∑ i : Fin dA, ∑ j : Fin dA,
            2 * (star ((c • (1 : Matrix (Fin dA) (Fin dA) ℂ)) i j) * H i j).re =
            2 * (star c * H.trace).re := by
          simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, Complex.re_sum]
          simp_rw [← Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [Matrix.smul_apply, Matrix.one_apply]
          · intro j _ hj; simp [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hj)]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hnormc : ∑ i : Fin dA, ∑ j : Fin dA,
            ‖(c • (1 : Matrix (Fin dA) (Fin dA) ℂ)) i j‖ ^ 2 = (dA : ℝ) * ‖c‖ ^ 2 := by
          have hi : ∀ i : Fin dA, ∑ j : Fin dA, ‖(c • (1 : Matrix (Fin dA) (Fin dA) ℂ)) i j‖ ^ 2 = ‖c‖ ^ 2 := fun i => by
            rw [Finset.sum_eq_single i]
            · simp [Matrix.smul_apply, Matrix.one_apply]
            · intro j _ hj; simp [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hj)]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hcross, hnormc]
      have hre : (star c * H.trace).re = (dA : ℝ) := by
        have htrc : H.trace = (dA : ℂ) * c := by
          dsimp [c]
          rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
            mul_one_div_cancel hdA_pos.ne', Complex.ofReal_one, one_mul]
        rw [htrc]
        have : star c * ((dA : ℂ) * c) = (dA : ℂ) * (‖c‖ ^ 2 : ℂ) := by
          rw [mul_left_comm, Complex.star_def, Complex.conj_mul']
        rw [this, hc_norm]; simp
      rw [hexp, hre, hc_norm, one_pow, mul_one]; linarith
    refine ⟨c, hc_norm, ?_⟩
    apply sub_eq_zero.mp; ext i j
    have hle1 := Finset.single_le_sum (s := Finset.univ) (fun a _ => Finset.sum_nonneg (s := Finset.univ) fun b _ =>
      sq_nonneg ‖(H - c • (1 : Matrix (Fin dA) (Fin dA) ℂ)) a b‖) (Finset.mem_univ i)
    have hle2 := Finset.single_le_sum (s := Finset.univ) (fun b _ =>
      sq_nonneg ‖(H - c • (1 : Matrix (Fin dA) (Fin dA) ℂ)) i b‖) (Finset.mem_univ j)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((H - c • (1 : Matrix (Fin dA) (Fin dA) ℂ)) i j)])
  · rintro ⟨c, hc, rfl⟩
    rw [flaggedR, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hX₀ : X₀.trace = 1 := by
      simp [X₀, Matrix.trace_smul, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdA)]
    rw [hX₀, mul_one, hc]

/-- For every `s ≥ 2` and positive weights `p_j > 0`, the minimum `c_s` is attained. -/
lemma exists_min_flaggedMoment {m dA : ℕ} (hdA : 0 < dA)
    (p : Fin m → ℝ) (hp : ∀ j, 0 < p j)
    (H : Fin m → Matrix (Fin dA) (Fin dA) ℂ) (s : ℝ) (hs : 2 ≤ s) :
    ∃ Xstar : Matrix (Fin dA) (Fin dA) ℂ, Xstar.trace = 1 ∧
      ∑ j : Fin m, p j * (flaggedR (H j) Xstar) ^ s = flaggedMoment p H s := by
  let X₀ : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) • 1
  have hX₀ : X₀.trace = 1 := by
    simp [X₀, Matrix.trace_smul, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdA)]
  let Φ : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun X j => (H j * X).trace
      map_add' := fun X Y => by ext j; simp [mul_add, Matrix.trace_add]
      map_smul' := fun c X => by ext j; simp [Matrix.mul_smul, Matrix.trace_smul] }
  let kerTr : Submodule ℂ (Matrix (Fin dA) (Fin dA) ℂ) :=
    LinearMap.ker (Matrix.traceLinearMap (Fin dA) ℂ ℂ)
  let L : Submodule ℂ (Fin m → ℂ) := kerTr.map Φ
  have hL_closed : IsClosed (L : Set (Fin m → ℂ)) := Submodule.closed_of_finiteDimensional L
  let S : Set (Fin m → ℂ) := { v | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧ v = Φ X }
  have hS_closed : IsClosed S := by
    have hS_eq : S = (fun v => v - Φ X₀) ⁻¹' (L : Set (Fin m → ℂ)) := by
      ext v
      simp only [S, Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, L, Submodule.mem_map,
        kerTr, LinearMap.mem_ker, Matrix.traceLinearMap_apply]
      constructor
      · rintro ⟨X, hX, rfl⟩
        exact ⟨X - X₀, by rw [Matrix.trace_sub, hX, hX₀, sub_self], by rw [map_sub]⟩
      · rintro ⟨Z, hZ, hMZ⟩
        exact ⟨Z + X₀, by rw [Matrix.trace_add, hZ, hX₀, zero_add], by rw [map_add, hMZ, sub_add_cancel]⟩
    rw [hS_eq]; exact hL_closed.preimage (continuous_id.sub continuous_const)
  let obj : (Fin m → ℂ) → ℝ := fun v => ∑ j : Fin m, p j * ‖v j‖ ^ s
  have hs_pos : 0 < s := by linarith
  have hobj_cont : Continuous obj := by
    refine continuous_finset_sum' _ _ fun j _ => continuous_const.mul ?_
    exact (continuous_norm.comp (continuous_apply j)).rpow_const (fun _ => Or.inr (by linarith))
  let B : ℝ := obj (Φ X₀) + 1
  have hB_pos : 0 < B := by
    have : 0 ≤ obj (Φ X₀) := Finset.sum_nonneg fun j _ =>
      mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
    linarith
  let K : Set (Fin m → ℂ) := S ∩ { v | obj v ≤ B }
  have hK_closed : IsClosed K := hS_closed.inter (isClosed_le hobj_cont continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    let R : ℝ := ∑ j : Fin m, (B / p j) ^ (1 / s) + 1
    have hR_nonneg : 0 ≤ R := by
      have : 0 ≤ ∑ j : Fin m, (B / p j) ^ (1 / s) :=
        Finset.sum_nonneg fun j _ => Real.rpow_nonneg (div_nonneg hB_pos.le (hp j).le) _
      linarith
    refine ⟨R, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
    intro j
    have hterm : p j * ‖v j‖ ^ s ≤ B :=
      (Finset.single_le_sum (fun k _ => mul_nonneg (hp k).le (Real.rpow_nonneg (norm_nonneg _) _))
        (Finset.mem_univ j)).trans hv.2
    have hpow : ‖v j‖ ^ s ≤ B / p j := (le_div_iff₀ (hp j)).mpr (by linarith)
    have hnorm_le : ‖v j‖ ≤ (B / p j) ^ (1 / s) := by
      calc ‖v j‖ = (‖v j‖ ^ s) ^ (1 / s) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hs_pos.ne', Real.rpow_one]
        _ ≤ (B / p j) ^ (1 / s) := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow (by positivity)
    have hsingle := Finset.single_le_sum (fun k _ => Real.rpow_nonneg (div_nonneg hB_pos.le (hp k).le) (1 / s)) (Finset.mem_univ j)
    dsimp [R]; linarith
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_ne : K.Nonempty := ⟨Φ X₀, ⟨X₀, hX₀, rfl⟩, by dsimp [B]; linarith⟩
  obtain ⟨vstar, hvstar_mem, hvstar_min⟩ := hK_compact.exists_isMinOn hK_ne hobj_cont.continuousOn
  obtain ⟨Xstar, hXstar_tr, rfl⟩ := hvstar_mem.1
  refine ⟨Xstar, hXstar_tr, ?_⟩
  apply le_antisymm
  · unfold flaggedMoment
    have hne : { v : ℝ | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧
        v = ∑ j : Fin m, p j * (flaggedR (H j) X) ^ s }.Nonempty :=
      ⟨_, Xstar, hXstar_tr, rfl⟩
    apply le_csInf hne
    rintro _ ⟨X, hX, rfl⟩
    by_cases hle : obj (Φ X) ≤ B
    · exact hvstar_min ⟨⟨X, hX, rfl⟩, hle⟩
    · push Not at hle
      have h0 : obj (Φ Xstar) ≤ obj (Φ X₀) := hvstar_min ⟨⟨X₀, hX₀, rfl⟩, by dsimp [B]; linarith⟩
      change obj (Φ Xstar) ≤ obj (Φ X)
      dsimp [B] at hle; linarith
  · have hbdd : BddBelow { v : ℝ | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧
        v = ∑ j : Fin m, p j * (flaggedR (H j) X) ^ s } := by
      refine ⟨0, ?_⟩
      rintro _ ⟨X, _, rfl⟩
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
    exact csInf_le hbdd ⟨Xstar, hXstar_tr, rfl⟩

/-- Basic bounds `w_sc ≤ c_s ≤ ∑ p_j r_j(X_0)^s ≤ 1` for all `s ≥ 2`. -/
lemma flaggedMoment_bounds {m dA : ℕ} (hdA : 0 < dA)
    (p : Fin m → ℝ) (hp : ∀ j, 0 < p j) (hsum : ∑ j : Fin m, p j = 1)
    (H : Fin m → Matrix (Fin dA) (Fin dA) ℂ) (hH : ∀ j, opNorm (H j) ≤ 1)
    (s : ℝ) (hs : 2 ≤ s) :
    let X₀ : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) • 1
    scalarPhaseWeight p H ≤ flaggedMoment p H s ∧
    flaggedMoment p H s ≤ ∑ j : Fin m, p j * (flaggedR (H j) X₀) ^ s ∧
    ∑ j : Fin m, p j * (flaggedR (H j) X₀) ^ s ≤ 1 := by
  intro X₀
  have hX₀ : X₀.trace = 1 := by
    simp [X₀, Matrix.trace_smul, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdA)]
  obtain ⟨Xstar, hXstar_tr, hXstar_eq⟩ := exists_min_flaggedMoment hdA p hp H s hs
  refine ⟨?_, ?_, ?_⟩
  · rw [← hXstar_eq]
    classical
    unfold scalarPhaseWeight
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · obtain ⟨c, hc, hHj⟩ := hj
      have hr : flaggedR (H j) Xstar = 1 := by
        rw [flaggedR, hHj, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hXstar_tr,
          smul_eq_mul, mul_one, hc]
      rw [hr, Real.one_rpow, mul_one]
    · exact mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
  · have hbdd : BddBelow { v : ℝ | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧
        v = ∑ j : Fin m, p j * (flaggedR (H j) X) ^ s } := by
      refine ⟨0, ?_⟩; rintro _ ⟨X, _, rfl⟩
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
    exact csInf_le hbdd ⟨X₀, hX₀, rfl⟩
  · calc ∑ j : Fin m, p j * (flaggedR (H j) X₀) ^ s
        ≤ ∑ j : Fin m, p j * (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j).le
          exact Real.rpow_le_one (norm_nonneg _) (flaggedR_maximallyMixed_le_one hdA (H j) (hH j)).1 (by linarith)
      _ = 1 := by simp [hsum]

/-- **Appendix A (Zero Test)**: `c_⋆ = 0 ↔ c_2 = 0 ↔ I_A ∉ span_ℂ { H_j }`. -/
theorem appendixA_zero_test {m dA : ℕ} (hdA : 0 < dA)
    (p : Fin m → ℝ) (hp : ∀ j, 0 < p j) (hsum : ∑ j : Fin m, p j = 1)
    (H : Fin m → Matrix (Fin dA) (Fin dA) ℂ) (hH : ∀ j, opNorm (H j) ≤ 1) :
    (flaggedCStar p H = 0 ↔ flaggedMoment p H 2 = 0) ∧
    (flaggedMoment p H 2 = 0 ↔
      (1 : Matrix (Fin dA) (Fin dA) ℂ) ∉ Submodule.span ℂ (Set.range H)) := by
  have hcs_nonneg : ∀ s, 2 ≤ s → 0 ≤ flaggedMoment p H s := fun s _ => by
    apply Real.sInf_nonneg; rintro _ ⟨X, _, rfl⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
  have hcs_le1 : ∀ s, 2 ≤ s → flaggedMoment p H s ≤ 1 := fun s hs =>
    (flaggedMoment_bounds hdA p hp hsum H hH s hs).2.1.trans (flaggedMoment_bounds hdA p hp hsum H hH s hs).2.2
  have hcs_zero_iff : ∀ s, 2 ≤ s →
      (flaggedMoment p H s = 0 ↔ ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧ ∀ j, (H j * X).trace = 0) := by
    intro s hs
    constructor
    · intro h0
      obtain ⟨Xstar, hXstar_tr, hXstar_eq⟩ := exists_min_flaggedMoment hdA p hp H s hs
      rw [h0] at hXstar_eq
      refine ⟨Xstar, hXstar_tr, fun j => ?_⟩
      have hle := Finset.single_le_sum (fun k _ => mul_nonneg (hp k).le (Real.rpow_nonneg (norm_nonneg (H k * Xstar).trace) s))
        (Finset.mem_univ j)
      have hterm0 : p j * (flaggedR (H j) Xstar) ^ s = 0 :=
        le_antisymm (hle.trans hXstar_eq.le) (mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _))
      have hr0 : (flaggedR (H j) Xstar) ^ s = 0 := (mul_eq_zero.mp hterm0).resolve_left (hp j).ne'
      have hr : flaggedR (H j) Xstar = 0 := by
        by_contra hne
        have hpos : 0 < flaggedR (H j) Xstar := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos s).ne' hr0
      exact norm_eq_zero.mp hr
    · rintro ⟨X, hX, hzero⟩
      apply le_antisymm _ (hcs_nonneg s hs)
      have hval : ∑ j : Fin m, p j * (flaggedR (H j) X) ^ s = 0 := by
        apply Finset.sum_eq_zero; intro j _
        simp [flaggedR, hzero j, Real.zero_rpow (by linarith : s ≠ 0)]
      rw [← hval]
      have hbdd : BddBelow { v : ℝ | ∃ Y : Matrix (Fin dA) (Fin dA) ℂ, Y.trace = 1 ∧
          v = ∑ j : Fin m, p j * (flaggedR (H j) Y) ^ s } := by
        refine ⟨0, ?_⟩; rintro _ ⟨Y, _, rfl⟩
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
      exact csInf_le hbdd ⟨X, hX, rfl⟩
  constructor
  · constructor
    · intro hcstar0
      apply le_antisymm _ (hcs_nonneg 2 le_rfl)
      rw [← hcstar0]
      exact le_csSup ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact hcs_le1 s hs⟩ ⟨2, le_rfl, rfl⟩
    · intro hc20
      have hex := (hcs_zero_iff 2 le_rfl).mp hc20
      apply le_antisymm
      · unfold flaggedCStar
        have hne : { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment p H s }.Nonempty :=
          ⟨_, 2, le_rfl, rfl⟩
        apply csSup_le hne
        rintro _ ⟨s, hs, rfl⟩
        exact ((hcs_zero_iff s hs).mpr hex).le
      · exact (hcs_nonneg 2 le_rfl).trans
          (le_csSup ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact hcs_le1 s hs⟩ ⟨2, le_rfl, rfl⟩)
  · rw [hcs_zero_iff 2 le_rfl]
    -- Linear duality: `(∃ X, Tr X = 1 ∧ ∀ j, Tr(H_j X) = 0) ↔ 1 ∉ span_ℂ { H_j }`
    constructor
    · rintro ⟨X, hX, hzero⟩ hmem
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have h1 : (1 * X).trace = 0 := by
        rw [← hc, Finset.sum_mul, Matrix.trace_sum]
        apply Finset.sum_eq_zero; intro j _
        rw [Matrix.smul_mul, Matrix.trace_smul, hzero j, smul_zero]
      rw [Matrix.one_mul, hX] at h1
      exact one_ne_zero h1
    · intro hnot
      -- Project `1` orthogonally onto `S = span_ℂ { H_j }` under Hilbert-Schmidt inner product `⟨A, B⟩ = Tr(Aᴴ B)`
      -- Since `S` is a finite-dimensional subspace of `M_{dA}(ℂ)`, `1 ∉ S` gives a nonzero `Z ⊥ S` with `⟨Z, 1⟩ ≠ 0`!
      -- Equivalently, apply `exists_dual_vector` or use `Matrix.PosSemidef` on the Gram matrix `G_{jk} = Tr(H_jᴴ H_k)`!
      -- Use `Submodule.exists_linearMap_apply_eq_one`? Even simpler: finite-dimensional `Submodule.exists_isCompl`!
      let S : Submodule ℂ (Matrix (Fin dA) (Fin dA) ℂ) := Submodule.span ℂ (Set.range H)
      have hcompl := Submodule.exists_isCompl S
      obtain ⟨T, hST⟩ := hcompl
      -- Use `LinearMap.proj` onto `T`? We need `f : M_{dA}(ℂ) →ₗ[ℂ] ℂ` vanishing on `S` with `f 1 = 1`!
      have h1ne : (Submodule.mkQ S) (1 : Matrix (Fin dA) (Fin dA) ℂ) ≠ 0 := by
        intro h0
        exact hnot ((Submodule.Quotient.mk_eq_zero S).mp h0)
      let B := Module.Basis.ofVectorSpace ℂ (Matrix (Fin dA) (Fin dA) ℂ ⧸ S)
      have hne_repr : B.repr (Submodule.mkQ S 1) ≠ 0 := fun h0 =>
        h1ne (B.repr.injective (by rw [h0, map_zero]))
      have hex_coord : ∃ idx, B.coord idx (Submodule.mkQ S 1) ≠ 0 := by
        by_contra hall; push Not at hall
        apply hne_repr; ext idx; exact hall idx
      obtain ⟨idx, hg⟩ := hex_coord
      let g := B.coord idx
      let f : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] ℂ := (g (Submodule.mkQ S 1))⁻¹ • (g.comp (Submodule.mkQ S))
      have hf1 : f 1 = 1 := by
        simp only [f, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
        exact inv_mul_cancel₀ hg
      have hfH : ∀ j : Fin m, f (H j) = 0 := fun j => by
        have hmem : H j ∈ S := Submodule.subset_span ⟨j, rfl⟩
        simp [f, (Submodule.Quotient.mk_eq_zero S).mpr hmem]
      -- Represent `f` as `f M = Tr(M * X)` via `X a b = f (E_{b, a})`
      let E (b a : Fin dA) : Matrix (Fin dA) (Fin dA) ℂ := Matrix.of fun i j => if i = b ∧ j = a then 1 else 0
      let X : Matrix (Fin dA) (Fin dA) ℂ := Matrix.of fun a b => f (E b a)
      have hf_eq : ∀ M : Matrix (Fin dA) (Fin dA) ℂ, (M * X).trace = f M := fun M => by
        have hM : M = ∑ b : Fin dA, ∑ a : Fin dA, M b a • E b a := by
          ext i j
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro a _ ha; simp [Ne.symm ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hb; apply Finset.sum_eq_zero; intro a _; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        conv_rhs => rw [hM]
        simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          X, Matrix.of_apply]
      refine ⟨X, ?_, fun j => by rw [hf_eq (H j), hfH j]⟩
      rw [← Matrix.one_mul X, hf_eq 1, hf1]

/-- **Appendix A (Tail Truncation and Lipschitz Bound on `[2, S]`)**:
    1. For every `η > 0`, there exists `S : ℕ` (`2 ≤ S`) such that `∀ s ≥ S, w_sc ≤ c_s ≤ w_sc + η / 2`.
    2. For every `S ≥ 2`, `s ↦ c_s` is `Λ`-Lipschitz on `[2, S]` with the exact printed constant
       `Λ = 1 + max_j p_j^{-(S+1)/2}`. -/
theorem appendixA_tail_and_lipschitz {m dA : ℕ} (hdA : 0 < dA)
    (p : Fin m → ℝ) (hp : ∀ j, 0 < p j) (hsum : ∑ j : Fin m, p j = 1)
    (H : Fin m → Matrix (Fin dA) (Fin dA) ℂ) (hH : ∀ j, opNorm (H j) ≤ 1) :
    (∀ η : ℝ, 0 < η → ∃ S : ℕ, 2 ≤ S ∧
      ∀ s : ℝ, (S : ℝ) ≤ s →
        scalarPhaseWeight p H ≤ flaggedMoment p H s ∧
        flaggedMoment p H s ≤ scalarPhaseWeight p H + η / 2) ∧
    (∀ S : ℝ, 2 ≤ S →
      let Λ : ℝ := 1 + Finset.univ.sup' (Finset.nonempty_of_ne_empty (fun h => by simp [h] at hsum))
        (fun j : Fin m => (p j) ^ (-(S + 1) / 2))
      ∀ s₁ s₂ : ℝ, 2 ≤ s₁ → s₁ ≤ S → 2 ≤ s₂ → s₂ ≤ S →
        |flaggedMoment p H s₁ - flaggedMoment p H s₂| ≤ Λ * |s₁ - s₂|) := by
  let X₀ : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) • 1
  constructor
  · -- Tail truncation
    intro η hη
    classical
    have hlim : Filter.Tendsto
        (fun n : ℕ => ∑ j : Fin m, if IsScalarPhase (H j) then 0 else p j * (flaggedR (H j) X₀) ^ (n : ℝ))
        Filter.atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∑ _j : Fin m, (0 : ℝ) := by simp
      conv_rhs => rw [h0]
      refine tendsto_finset_sum' _ _ _ fun j _ => ?_
      split_ifs with hj
      · exact tendsto_const_nhds (x := (0 : ℝ))
      · have hlt : flaggedR (H j) X₀ < 1 :=
          lt_of_le_of_ne (flaggedR_maximallyMixed_le_one hdA (H j) (hH j)).1
            (fun heq => hj ((flaggedR_maximallyMixed_le_one hdA (H j) (hH j)).2.mp heq))
        have hpow : Filter.Tendsto (fun n : ℕ => (flaggedR (H j) X₀) ^ n) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt
        have hrpow : (fun n : ℕ => p j * (flaggedR (H j) X₀) ^ (n : ℝ)) =
            (fun n : ℕ => p j * (flaggedR (H j) X₀) ^ n) := by
          ext n; rw [Real.rpow_natCast]
        rw [hrpow]
        simpa using hpow.const_mul (p j)
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim (η / 2) (by positivity)
    refine ⟨max 2 N, le_max_left _ _, fun s hs => ?_⟩
    have hs2 : 2 ≤ s := le_trans (by exact_mod_cast le_max_left 2 N) hs
    have hb := flaggedMoment_bounds hdA p hp hsum H hH s hs2
    refine ⟨hb.1, hb.2.1.trans ?_⟩
    -- Split `∑ j, p j * r_j(X₀)^s` into scalar-phase and non-scalar-phase branches
    have hsplit : ∑ j : Fin m, p j * (flaggedR (H j) X₀) ^ s =
        scalarPhaseWeight p H +
        ∑ j : Fin m, if IsScalarPhase (H j) then 0 else p j * (flaggedR (H j) X₀) ^ s := by
      unfold scalarPhaseWeight
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [(flaggedR_maximallyMixed_le_one hdA (H j) (hH j)).2.mpr hj, Real.one_rpow, mul_one, add_zero]
      · rw [zero_add]
    rw [hsplit]
    have htail_le : ∑ j : Fin m, (if IsScalarPhase (H j) then 0 else p j * (flaggedR (H j) X₀) ^ s) ≤
        ∑ j : Fin m, (if IsScalarPhase (H j) then 0 else p j * (flaggedR (H j) X₀) ^ ((max 2 N : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hj
      · exact le_rfl
      · refine mul_le_mul_of_nonneg_left ?_ (hp j).le
        by_cases hr0 : flaggedR (H j) X₀ = 0
        · rw [hr0, Real.zero_rpow (by linarith), Real.zero_rpow (by positivity)]
        · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0))
            (flaggedR_maximallyMixed_le_one hdA (H j) (hH j)).1 hs
    have hN_bound := hN (max 2 N) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _))] at hN_bound
    linarith
  · -- Lipschitz bound on `[2, S]`
    intro S hS Λ s₁ s₂ hs₁_lo hs₁_hi hs₂_lo hs₂_hi
    -- Helper: for `0 ≤ r ≤ R` (`1 ≤ R`) and `u, v ∈ [2, S]`, `|r^u - r^v| ≤ (1 + R^(S+1)) * |u - v|`
    have hrpow_lip : ∀ (r R u v : ℝ), 0 ≤ r → r ≤ R → 1 ≤ R → 2 ≤ u → u ≤ S → 2 ≤ v → v ≤ S →
        |r ^ u - r ^ v| ≤ (1 + R ^ (S + 1)) * |u - v| := by
      intro r R u v hr hrR hR1 hu2 huS hv2 hvS
      by_cases hr0 : r = 0
      · rw [hr0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_self, abs_zero]
        exact mul_nonneg (by positivity) (abs_nonneg _)
      · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        -- Apply MVT to `t ↦ r^t` on `[min u v, max u v]`
        have hderiv_le : ∀ t ∈ Set.Icc (2 : ℝ) S, |r ^ t * Real.log r| ≤ 1 + R ^ (S + 1) := by
          intro t ht
          have ht2 : 2 ≤ t := ht.1
          have htS : t ≤ S := ht.2
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos t)]
          by_cases hr1 : r ≤ 1
          · -- `r^t * |ln r| = r^t * (-ln r) ≤ 1` since `-ln r ≤ r^{-1} - 1 ≤ r^{-1}` and `r^{t-1} ≤ 1`!
            have hlog_neg : Real.log r ≤ 0 := Real.log_nonpos hr_pos.le hr1
            rw [abs_of_nonpos hlog_neg]
            have hinv : -Real.log r ≤ r⁻¹ := by
              have h1 := Real.add_one_le_exp (-Real.log r)
              rw [Real.exp_neg, Real.exp_log hr_pos] at h1
              linarith
            have hpow_le : r ^ t * r⁻¹ ≤ 1 := by
              have h1 : r ^ t * r⁻¹ = r ^ (t - 1) := by
                rw [Real.rpow_sub hr_pos, Real.rpow_one, div_eq_mul_inv]
              rw [h1]
              exact Real.rpow_le_one hr_pos.le hr1 (by linarith)
            have hprod : r ^ t * (-Real.log r) ≤ 1 :=
              (mul_le_mul_of_nonneg_left hinv (Real.rpow_pos_of_pos hr_pos t).le).trans hpow_le
            linarith [Real.rpow_nonneg (by linarith : 0 ≤ R) (S + 1)]
          · push_neg at hr1
            rw [abs_of_pos (Real.log_pos hr1)]
            have hlog_le : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr_pos).trans (by linarith)
            have hprod : r ^ t * Real.log r ≤ R ^ (S + 1) := by
              calc r ^ t * Real.log r ≤ r ^ t * r := mul_le_mul_of_nonneg_left hlog_le (Real.rpow_pos_of_pos hr_pos t).le
                _ = r ^ (t + 1) := by rw [Real.rpow_add hr_pos, Real.rpow_one]
                _ ≤ r ^ (S + 1) := Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)
                _ ≤ R ^ (S + 1) := Real.rpow_le_rpow hr_pos.le hrR (by linarith)
            linarith
        have hmvt : ∀ a b : ℝ, a ≤ b → 2 ≤ a → b ≤ S → |r ^ b - r ^ a| ≤ (1 + R ^ (S + 1)) * (b - a) := by
          intro a b hab ha2 hbS
          have hcont : ContinuousOn (fun t => r ^ t) (Set.Icc a b) :=
            (continuous_const.rpow continuous_id fun _ => Or.inl hr_pos.ne').continuousOn
          have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun t => r ^ t) (r ^ t * Real.log r) t := by
            intro t _
            have heq : (fun u : ℝ => r ^ u) = (fun u : ℝ => Real.exp (u * Real.log r)) := by
              ext u; rw [Real.rpow_def_of_pos hr_pos, mul_comm]
            rw [heq]
            have h1 : HasDerivAt (fun u : ℝ => u * Real.log r) (1 * Real.log r) t :=
              (hasDerivAt_id t).mul_const (Real.log r)
            have h2 := (Real.hasDerivAt_exp (t * Real.log r)).comp t h1
            have h3 : Real.exp (t * Real.log r) * (1 * Real.log r) = r ^ t * Real.log r := by
              rw [one_mul, mul_comm t (Real.log r), ← Real.rpow_def_of_pos hr_pos]
            rw [← h3]
            exact h2
          rcases eq_or_lt_of_le hab with rfl | hlt
          · simp
          · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => r ^ t) (fun t => r ^ t * Real.log r)
              hlt hcont hdiff
            have hsub : r ^ b - r ^ a = (r ^ c * Real.log r) * (b - a) := by
              rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
            rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
            refine mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr hlt).le
            exact hderiv_le c ⟨le_trans ha2 hc.1.le, le_trans hc.2.le hbS⟩
        rcases le_total u v with huv | hvu
        · rw [abs_sub_comm (r ^ u), abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr huv)]
          exact hmvt u v huv hu2 hvS
        · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
          exact hmvt v u hvu hv2 huS
    -- Bound `c_{s₁} - c_{s₂} ≤ Λ * |s₁ - s₂|` symmetrically
    have hone_side : ∀ u v : ℝ, 2 ≤ u → u ≤ S → 2 ≤ v → v ≤ S →
        flaggedMoment p H u - flaggedMoment p H v ≤ Λ * |u - v| := by
      intro u v hu2 huS hv2 hvS
      obtain ⟨Xv, hXv_tr, hXv_eq⟩ := exists_min_flaggedMoment hdA p hp H v hv2
      have hbdd : BddBelow { w : ℝ | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧
          w = ∑ j : Fin m, p j * (flaggedR (H j) X) ^ u } := by
        refine ⟨0, ?_⟩; rintro _ ⟨X, _, rfl⟩
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
      have hcu_le : flaggedMoment p H u ≤ ∑ j : Fin m, p j * (flaggedR (H j) Xv) ^ u :=
        csInf_le hbdd ⟨Xv, hXv_tr, rfl⟩
      have hXv_le1 : ∑ j : Fin m, p j * (flaggedR (H j) Xv) ^ v ≤ 1 := by
        rw [hXv_eq]; exact (flaggedMoment_bounds hdA p hp hsum H hH v hv2).2.1.trans
          (flaggedMoment_bounds hdA p hp hsum H hH v hv2).2.2
      have hp_le1 : ∀ j : Fin m, p j ≤ 1 := fun j =>
        (Finset.single_le_sum (fun k _ => (hp k).le) (Finset.mem_univ j)).trans hsum.le
      calc flaggedMoment p H u - flaggedMoment p H v
          ≤ ∑ j : Fin m, p j * (flaggedR (H j) Xv) ^ u - ∑ j : Fin m, p j * (flaggedR (H j) Xv) ^ v := by
            rw [← hXv_eq]; linarith
        _ = ∑ j : Fin m, p j * ((flaggedR (H j) Xv) ^ u - (flaggedR (H j) Xv) ^ v) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j : Fin m, p j * |(flaggedR (H j) Xv) ^ u - (flaggedR (H j) Xv) ^ v| :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hp j).le
        _ ≤ ∑ j : Fin m, p j * ((1 + ((p j) ^ (-(1 / 2 : ℝ))) ^ (S + 1)) * |u - v|) := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j).le
            have hr_le : flaggedR (H j) Xv ≤ (p j) ^ (-(1 / 2 : ℝ)) := by
              have hterm : p j * (flaggedR (H j) Xv) ^ v ≤ 1 :=
                (Finset.single_le_sum (fun k _ => mul_nonneg (hp k).le (Real.rpow_nonneg (norm_nonneg (H k * Xv).trace) v))
                  (Finset.mem_univ j)).trans hXv_le1
              have hpow : (flaggedR (H j) Xv) ^ v ≤ (p j)⁻¹ := by
                have h := (le_inv_mul_iff₀ (hp j)).mpr (by simpa [mul_one] using hterm)
                simpa [mul_one] using h
              have hr_nn : 0 ≤ flaggedR (H j) Xv := norm_nonneg _
              calc flaggedR (H j) Xv
                  = ((flaggedR (H j) Xv) ^ v) ^ (1 / v) := by
                    rw [← Real.rpow_mul hr_nn, mul_one_div_cancel (by linarith : v ≠ 0), Real.rpow_one]
                _ ≤ ((p j)⁻¹) ^ (1 / v) := Real.rpow_le_rpow (Real.rpow_nonneg hr_nn _) hpow (by positivity)
                _ = (p j) ^ (-(1 / v)) := by rw [← Real.rpow_neg_one, ← Real.rpow_mul (hp j).le]; ring_nf
                _ ≤ (p j) ^ (-(1 / 2 : ℝ)) := by
                    apply Real.rpow_le_rpow_of_exponent_ge (hp j) (hp_le1 j)
                    have : (1 / v) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hv2
                    linarith
            have hR1 : 1 ≤ (p j) ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_zero (p j)]
              exact Real.rpow_le_rpow_of_exponent_ge (hp j) (hp_le1 j) (by norm_num)
            exact hrpow_lip (flaggedR (H j) Xv) ((p j) ^ (-(1 / 2 : ℝ))) u v (norm_nonneg _) hr_le hR1 hu2 huS hv2 hvS
        _ ≤ Λ * |u - v| := by
            simp_rw [← mul_assoc]
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have h1 : ∑ j : Fin m, p j * (1 + ((p j) ^ (-(1 / 2 : ℝ))) ^ (S + 1)) =
                1 + ∑ j : Fin m, p j * (p j) ^ (-(S + 1) / 2) := by
              simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hsum]
              congr 1; refine Finset.sum_congr rfl fun j _ => ?_
              congr 1; rw [← Real.rpow_mul (hp j).le]; congr 1; ring
            rw [h1]
            dsimp [Λ]
            have hne_u : (Finset.univ : Finset (Fin m)).Nonempty :=
              Finset.nonempty_of_ne_empty (fun h => by simp [h] at hsum)
            set M := Finset.univ.sup' hne_u (fun j : Fin m => (p j) ^ (-(S + 1) / 2))
            have hmax_le : ∑ j : Fin m, p j * (p j) ^ (-(S + 1) / 2) ≤ M := by
              calc ∑ j : Fin m, p j * (p j) ^ (-(S + 1) / 2)
                  ≤ ∑ j : Fin m, p j * M :=
                    Finset.sum_le_sum fun j _ =>
                      mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k : Fin m => (p k) ^ (-(S + 1) / 2)) (Finset.mem_univ j)) (hp j).le
                _ = (∑ j : Fin m, p j) * M := by rw [← Finset.sum_mul]
                _ = 1 * M := by rw [hsum]
                _ = M := one_mul M
            linarith
    rw [abs_le]
    exact ⟨by have := hone_side s₂ s₁ hs₂_lo hs₂_hi hs₁_lo hs₁_hi; rw [abs_sub_comm] at this; linarith,
      hone_side s₁ s₂ hs₁_lo hs₁_hi hs₂_lo hs₂_hi⟩

/-! ## Section 3: Theorem 2(a) — Exact Adaptive Exponent `ξ_adap = -ln c_⋆` -/

/-- Helper: explicit CPTP channel mapping two unit vectors `u, v ∈ ℂ^d` to two unit vectors
    `u', v' ∈ ℂ^{d'}` (`0 < d'`) with the same inner product `⟨u|v⟩ = ⟨u'|v'⟩`. -/
lemma exists_twoPureStateChannel {d d' : ℕ} (hd' : 0 < d')
    (u v : Fin d → ℂ) (u' v' : Fin d' → ℂ)
    (hu : vecNormSq u = 1) (hv : vecNormSq v = 1)
    (hu' : vecNormSq u' = 1) (hv' : vecNormSq v' = 1)
    (hinner : vecInner u v = vecInner u' v') :
    ∃ Φ : QuantumChannel d d',
      applyDensity Φ (pureState u hu) = pureState u' hu' ∧
      applyDensity Φ (pureState v hv) = pureState v' hv' := by
  classical
  let α := vecInner u v
  let w : Fin d → ℂ := fun i => v i - α * u i
  let w' : Fin d' → ℂ := fun i => v' i - α * u' i
  have huw : vecInner u w = 0 := by
    simp only [vecInner, w, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin d, star (u i) * (α * u i) = α * vecInner u u := by
      simp only [vecInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, vecInner_self, hu, Complex.ofReal_one, mul_one]; exact sub_self α
  have huw' : vecInner u' w' = 0 := by
    simp only [vecInner, w', mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin d', star (u' i) * (α * u' i) = α * vecInner u' u' := by
      simp only [vecInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, vecInner_self, hu', Complex.ofReal_one, mul_one]
    change vecInner u' v' - α = 0
    rw [← hinner]; exact sub_self α
  have hnw_eq : vecNormSq w = 1 - ‖α‖ ^ 2 := by
    have h : (vecNormSq w : ℂ) = (1 - ‖α‖ ^ 2 : ℝ) := by
      rw [← vecInner_self]
      have hexp : vecInner w w = vecInner v v - α * vecInner v u - star α * vecInner u v +
          (‖α‖ ^ 2 : ℝ) * vecInner u u := by
        simp only [vecInner, w, star_sub, star_mul', sub_mul, mul_sub, Finset.sum_sub_distrib]
        have hsum : ∑ i : Fin d, star α * star (u i) * (α * u i) =
            (‖α‖ ^ 2 : ℝ) * ∑ i : Fin d, star (u i) * u i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          have hnorm : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc star α * star (u i) * (α * u i) = (star α * α) * (star (u i) * u i) := by ring
            _ = _ := by rw [hnorm]
        rw [hsum]
        have h2 : ∑ i : Fin d, star (v i) * (α * u i) = α * ∑ i : Fin d, star (v i) * u i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have h3 : ∑ i : Fin d, star α * star (u i) * v i = star α * ∑ i : Fin d, star (u i) * v i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h2, h3]; ring
      rw [hexp, vecInner_self, vecInner_self, hu, hv, ← vecInner_conj_symm u v]
      have hnorm : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      change (1 : ℂ) - α * star α - star α * α + ((‖α‖ ^ 2 : ℝ) : ℂ) * 1 = _
      rw [hnorm, mul_comm (star α) α, hnorm, mul_one]; push_cast; ring
    exact_mod_cast h
  have hnw'_eq : vecNormSq w' = 1 - ‖α‖ ^ 2 := by
    have h : (vecNormSq w' : ℂ) = (1 - ‖α‖ ^ 2 : ℝ) := by
      rw [← vecInner_self]
      have hexp : vecInner w' w' = vecInner v' v' - α * vecInner v' u' - star α * vecInner u' v' +
          (‖α‖ ^ 2 : ℝ) * vecInner u' u' := by
        simp only [vecInner, w', star_sub, star_mul', sub_mul, mul_sub, Finset.sum_sub_distrib]
        have hsum : ∑ i : Fin d', star α * star (u' i) * (α * u' i) =
            (‖α‖ ^ 2 : ℝ) * ∑ i : Fin d', star (u' i) * u' i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          have hnorm : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc star α * star (u' i) * (α * u' i) = (star α * α) * (star (u' i) * u' i) := by ring
            _ = _ := by rw [hnorm]
        rw [hsum]
        have h2 : ∑ i : Fin d', star (v' i) * (α * u' i) = α * ∑ i : Fin d', star (v' i) * u' i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have h3 : ∑ i : Fin d', star α * star (u' i) * v' i = star α * ∑ i : Fin d', star (u' i) * v' i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h2, h3]; ring
      rw [hexp, vecInner_self, vecInner_self, hu', hv', ← vecInner_conj_symm u' v', ← hinner]
      have hnorm : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      change (1 : ℂ) - α * star α - star α * α + ((‖α‖ ^ 2 : ℝ) : ℂ) * 1 = _
      rw [hnorm, mul_comm (star α) α, hnorm, mul_one]; push_cast; ring
    exact_mod_cast h
  let nw := Real.sqrt (vecNormSq w)
  let W : Matrix (Fin d') (Fin d) ℂ :=
    if nw = 0 then vecOuter u' u
    else vecOuter u' u + ((nw⁻¹ ^ 2 : ℝ) : ℂ) • vecOuter w' w
  have hvecOuter_mulVec : ∀ {m n : ℕ} (a : Fin m → ℂ) (b x : Fin n → ℂ),
      (vecOuter a b).mulVec x = (vecInner b x) • a := fun a b x => by
    ext i; simp only [Matrix.mulVec, dotProduct, vecOuter, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      vecInner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hWu : W.mulVec u = u' := by
    dsimp [W]
    split_ifs with h0
    · rw [hvecOuter_mulVec, vecInner_self, hu, Complex.ofReal_one, one_smul]
    · rw [Matrix.add_mulVec, hvecOuter_mulVec, Matrix.smul_mulVec, hvecOuter_mulVec,
        vecInner_self, hu, Complex.ofReal_one, one_smul, ← vecInner_conj_symm u w, huw,
        star_zero, zero_smul, smul_zero, add_zero]
  have hWv : W.mulVec v = v' := by
    dsimp [W]
    split_ifs with h0
    · have hw0 : w = 0 := vecNormSq_eq_zero_iff.mp (by
        have := Real.sq_sqrt (vecNormSq_nonneg w); rw [show Real.sqrt (vecNormSq w) = nw from rfl, h0] at this; linarith)
      have hw'0 : w' = 0 := vecNormSq_eq_zero_iff.mp (by
        rw [hnw'_eq, ← hnw_eq, vecNormSq_eq_zero_iff.mpr hw0])
      rw [hvecOuter_mulVec]; ext i
      have hv_i : v' i = α * u' i := sub_eq_zero.mp (congrFun hw'0 i)
      simp [α, hv_i]
    · have hnw_pos : 0 < nw := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hnw_sq : nw ^ 2 = vecNormSq w := Real.sq_sqrt (vecNormSq_nonneg w)
      have hwv : vecInner w v = (vecNormSq w : ℂ) := by
        have hv_eq : v = w + α • u := by ext i; simp [w]
        rw [hv_eq, vecInner_add_right, vecInner_self, vecInner_smul_right,
          ← vecInner_conj_symm u w, huw, star_zero, mul_zero, add_zero]
      rw [Matrix.add_mulVec, hvecOuter_mulVec, Matrix.smul_mulVec, hvecOuter_mulVec, hwv]
      have hsc : ((nw⁻¹ ^ 2 : ℝ) : ℂ) * (vecNormSq w : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← hnw_sq, inv_pow, inv_mul_cancel₀ (pow_pos hnw_pos 2).ne', Complex.ofReal_one]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, w', α]
      rw [← mul_assoc, hsc, one_mul]; ring
  have hP_herm : (Wᴴ * W).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self W).isHermitian
  have h1subP : (1 - Wᴴ * W).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.sub Matrix.isHermitian_one hP_herm, fun x => ?_⟩
    have hqf : star x ⬝ᵥ (1 - Wᴴ * W).mulVec x = ((vecNormSq x - vecNormSq (W.mulVec x) : ℝ) : ℂ) := by
      have h1 : star x ⬝ᵥ (1 - Wᴴ * W).mulVec x = vecInner x x - vecInner (W.mulVec x) (W.mulVec x) := by
        change vecInner x ((1 - Wᴴ * W).mulVec x) = _
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, vecInner_sub_right, ← Matrix.mulVec_mulVec,
          ← vecInner_mulVec_left]
      rw [h1, vecInner_self, vecInner_self]; push_cast; rfl
    rw [hqf, RCLike.nonneg_iff]
    refine ⟨?_, by simp [RCLike.im_to_complex]⟩
    rw [RCLike.re_to_complex, Complex.ofReal_re, sub_nonneg]
    dsimp [W]
    split_ifs with h0
    · rw [hvecOuter_mulVec]
      have hnorm : vecNormSq (vecInner u x • u') = ‖vecInner u x‖ ^ 2 := by
        simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
        have : ∑ i : Fin d', ‖u' i‖ ^ 2 = 1 := hu'
        rw [this, mul_one]
      rw [hnorm]
      have hcs := vecInner_cauchy_schwarz u x
      rwa [hu, one_mul] at hcs
    · have hnw_pos : 0 < nw := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hnw_sq : nw ^ 2 = vecNormSq w := Real.sq_sqrt (vecNormSq_nonneg w)
      let e₂ : Fin d → ℂ := ((nw⁻¹ : ℝ) : ℂ) • w
      let e₂' : Fin d' → ℂ := ((nw⁻¹ : ℝ) : ℂ) • w'
      have he₂_norm : vecNormSq e₂ = 1 := by
        simp only [vecNormSq, e₂, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnw_pos.le), ← Finset.mul_sum]
        change nw⁻¹ ^ 2 * vecNormSq w = 1
        rw [← hnw_sq, inv_pow, inv_mul_cancel₀ (pow_pos hnw_pos 2).ne']
      have he₂'_norm : vecNormSq e₂' = 1 := by
        simp only [vecNormSq, e₂', Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnw_pos.le), ← Finset.mul_sum]
        change nw⁻¹ ^ 2 * vecNormSq w' = 1
        rw [hnw'_eq, ← hnw_eq, ← hnw_sq, inv_pow, inv_mul_cancel₀ (pow_pos hnw_pos 2).ne']
      have hue₂ : vecInner u e₂ = 0 := by rw [vecInner_smul_right, huw, mul_zero]
      have hue₂' : vecInner u' e₂' = 0 := by rw [vecInner_smul_right, huw', mul_zero]
      have hWx : (vecOuter u' u + (nw⁻¹ ^ 2 : ℝ) • vecOuter w' w).mulVec x =
          vecInner u x • u' + vecInner e₂ x • e₂' := by
        rw [Matrix.add_mulVec, hvecOuter_mulVec, Matrix.smul_mulVec, hvecOuter_mulVec]
        congr 1; ext i
        simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, e₂, e₂', vecInner_smul_left,
          Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      rw [hWx]
      have hnorm_rhs : vecNormSq (vecInner u x • u' + vecInner e₂ x • e₂') =
          ‖vecInner u x‖ ^ 2 + ‖vecInner e₂ x‖ ^ 2 := by
        have h : (vecNormSq (vecInner u x • u' + vecInner e₂ x • e₂') : ℂ) =
            ((‖vecInner u x‖ ^ 2 + ‖vecInner e₂ x‖ ^ 2 : ℝ) : ℂ) := by
          have ht1 : vecInner (vecInner u x • u') (vecInner u x • u') = ((‖vecInner u x‖ ^ 2 : ℝ) : ℂ) := by
            rw [vecInner_smul_left, vecInner_smul_right, vecInner_self, hu', Complex.ofReal_one, mul_one,
              mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have ht2 : vecInner (vecInner u x • u') (vecInner e₂ x • e₂') = 0 := by
            rw [vecInner_smul_left, vecInner_smul_right, hue₂', mul_zero, mul_zero]
          have ht3 : vecInner (vecInner e₂ x • e₂') (vecInner u x • u') = 0 := by
            rw [vecInner_smul_left, vecInner_smul_right, ← vecInner_conj_symm u' e₂', hue₂', star_zero, mul_zero, mul_zero]
          have ht4 : vecInner (vecInner e₂ x • e₂') (vecInner e₂ x • e₂') = ((‖vecInner e₂ x‖ ^ 2 : ℝ) : ℂ) := by
            rw [vecInner_smul_left, vecInner_smul_right, vecInner_self, he₂'_norm, Complex.ofReal_one, mul_one,
              mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [← vecInner_self, vecInner_add_left, vecInner_add_right, vecInner_add_right,
            ht1, ht2, ht3, ht4, add_zero, zero_add, Complex.ofReal_add]
        exact_mod_cast h
      rw [hnorm_rhs]
      let r : Fin d → ℂ := x - vecInner u x • u - vecInner e₂ x • e₂
      have hr : vecNormSq x = ‖vecInner u x‖ ^ 2 + ‖vecInner e₂ x‖ ^ 2 + vecNormSq r := by
        have hx_eq : x = vecInner u x • u + vecInner e₂ x • e₂ + r := by ext i; simp [r]
        have hru : vecInner u r = 0 := by
          simp only [r, vecInner_sub_right, vecInner_smul_right, vecInner_self, hu, hue₂,
            Complex.ofReal_one, mul_one, mul_zero, sub_zero, sub_self]
        have hre₂ : vecInner e₂ r = 0 := by
          simp only [r, vecInner_sub_right, vecInner_smul_right, vecInner_self, he₂_norm,
            ← vecInner_conj_symm u e₂, hue₂, star_zero, Complex.ofReal_one, mul_one, mul_zero,
            sub_zero, sub_self]
        have h : (vecNormSq x : ℂ) = ((‖vecInner u x‖ ^ 2 + ‖vecInner e₂ x‖ ^ 2 + vecNormSq r : ℝ) : ℂ) := by
          have ht1 : vecInner (vecInner u x • u) (vecInner u x • u) = ((‖vecInner u x‖ ^ 2 : ℝ) : ℂ) := by
            rw [vecInner_smul_left, vecInner_smul_right, vecInner_self, hu, Complex.ofReal_one, mul_one,
              mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have ht2 : vecInner (vecInner e₂ x • e₂) (vecInner e₂ x • e₂) = ((‖vecInner e₂ x‖ ^ 2 : ℝ) : ℂ) := by
            rw [vecInner_smul_left, vecInner_smul_right, vecInner_self, he₂_norm, Complex.ofReal_one, mul_one,
              mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [← vecInner_self]
          conv_lhs => rw [hx_eq]
          rw [vecInner_add_left, vecInner_add_left, vecInner_add_right, vecInner_add_right,
            vecInner_add_right, vecInner_add_right, vecInner_add_right, vecInner_add_right,
            ht1, ht2, vecInner_self]
          have hc1 : vecInner (vecInner u x • u) (vecInner e₂ x • e₂) = 0 := by
            rw [vecInner_smul_left, vecInner_smul_right, hue₂, mul_zero, mul_zero]
          have hc2 : vecInner (vecInner e₂ x • e₂) (vecInner u x • u) = 0 := by
            rw [vecInner_smul_left, vecInner_smul_right, ← vecInner_conj_symm u e₂, hue₂, star_zero, mul_zero, mul_zero]
          have hc3 : vecInner (vecInner u x • u) r = 0 := by rw [vecInner_smul_left, hru, mul_zero]
          have hc4 : vecInner r (vecInner u x • u) = 0 := by
            rw [vecInner_smul_right, ← vecInner_conj_symm u r, hru, star_zero, mul_zero]
          have hc5 : vecInner (vecInner e₂ x • e₂) r = 0 := by rw [vecInner_smul_left, hre₂, mul_zero]
          have hc6 : vecInner r (vecInner e₂ x • e₂) = 0 := by
            rw [vecInner_smul_right, ← vecInner_conj_symm e₂ r, hre₂, star_zero, mul_zero]
          rw [hc1, hc2, hc3, hc4, hc5, hc6]
          push_cast; ring
        exact_mod_cast h
      linarith [vecNormSq_nonneg r]
  let R := CFC.sqrt (1 - Wᴴ * W)
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hR_sq : R * R = 1 - Wᴴ * W := CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr h1subP)
  let Φ : QuantumChannel d d' :=
    { numKraus := d + 1
      kraus := fun k =>
        if h : k.1 = 0 then W
        else Matrix.of fun i j => if i.1 = 0 then R ⟨k.1 - 1, by omega⟩ j else 0
      tracePreserving := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
        have htail : ∑ k : Fin d,
            (Matrix.of fun (i : Fin d') (j : Fin d) => if i.1 = 0 then R k j else 0)ᴴ *
            (Matrix.of fun (i : Fin d') (j : Fin d) => if i.1 = 0 then R k j else 0) = Rᴴ * R := by
          ext a b
          simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single (⟨0, hd'⟩ : Fin d')]
          · simp
          · intro i _ hi
            have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
            apply Finset.sum_eq_zero; intro k _; simp [hi0]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [htail, hR_herm.eq, hR_sq, add_sub_cancel] }
  have hR_kill : ∀ (z : Fin d → ℂ) (z' : Fin d' → ℂ),
      vecNormSq z = 1 → vecNormSq z' = 1 → W.mulVec z = z' → R.mulVec z = 0 := by
    intro z z' hz hz' hWz
    apply vecNormSq_eq_zero_iff.mp
    have h1 : (vecNormSq (R.mulVec z) : ℂ) = 0 := by
      rw [← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hR_herm.eq, hR_sq,
        Matrix.sub_mulVec, Matrix.one_mulVec, vecInner_sub_right, ← Matrix.mulVec_mulVec,
        ← vecInner_mulVec_left, hWz, vecInner_self, vecInner_self, hz, hz', sub_self]
    exact_mod_cast h1
  have happly : ∀ (z : Fin d → ℂ) (z' : Fin d' → ℂ) (hz : vecNormSq z = 1) (hz' : vecNormSq z' = 1),
      W.mulVec z = z' → applyDensity Φ (pureState z hz) = pureState z' hz' := by
    intro z z' hz hz' hWz
    have hRz := hR_kill z z' hz hz' hWz
    have hmat : (applyDensity Φ (pureState z hz)).mat = (pureState z' hz').mat := by
      ext i j
      simp only [applyDensity, QuantumChannel.applyMat, Φ, Matrix.sum_apply]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
      change (W * vecOuter z z * Wᴴ) i j +
        ∑ k : Fin d,
          ((Matrix.of fun (a : Fin d') (b : Fin d) => if a.1 = 0 then R k b else 0) * vecOuter z z *
           (Matrix.of fun (a : Fin d') (b : Fin d) => if a.1 = 0 then R k b else 0)ᴴ) i j =
        vecOuter z' z' i j
      have h0 : (W * vecOuter z z * Wᴴ) i j = vecOuter z' z' i j := by
        rw [← hWz]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecOuter, Matrix.of_apply,
          Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hrest : ∑ k : Fin d,
          ((Matrix.of fun (a : Fin d') (b : Fin d) => if a.1 = 0 then R k b else 0) * vecOuter z z *
           (Matrix.of fun (a : Fin d') (b : Fin d) => if a.1 = 0 then R k b else 0)ᴴ) i j = 0 := by
        apply Finset.sum_eq_zero; intro k _
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, vecOuter]
        have hRk : ∑ b : Fin d, R k b * z b = 0 := congrFun hRz k
        by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceIte]
          apply Finset.sum_eq_zero; intro a _
          have hfac : ∑ b : Fin d, R k b * (z b * star (z a)) = (∑ b : Fin d, R k b * z b) * star (z a) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
          rw [hfac, hRk, zero_mul, zero_mul]
        · simp [hi0]
      rw [h0, hrest, add_zero]
    cases h : applyDensity Φ (pureState z hz)
    congr
    have := congrArg DensityMatrix.mat h
    exact this.symm.trans hmat
  exact ⟨Φ, happly u u' hu hu' hWu, happly v v' hv hv' hWv⟩

/-- Piecewise-linear smooth slope function `a(t)` transitioning from `S` (for `t ≥ -ln M`)
    down to `2` (for `t ≤ -ln M - (S - 2) / δ`) with slope `δ`. -/
noncomputable def smoothSlopeA (S M δ t : ℝ) : ℝ :=
  let t₁ := -Real.log M
  let t₂ := t₁ - (S - 2) / δ
  if t₁ ≤ t then S
  else if t₂ ≤ t then S + δ * (t - t₁)
  else 2

/-- Exact closed-form antiderivative `Φ(t) = ∫_0^t a(u) du` of `smoothSlopeA`. -/
noncomputable def smoothSlopePhi (S M δ t : ℝ) : ℝ :=
  let t₁ := -Real.log M
  let t₂ := t₁ - (S - 2) / δ
  if t₁ ≤ t then S * t
  else if t₂ ≤ t then S * t + (δ / 2) * (t - t₁) ^ 2
  else 2 * t + (S - 2) * t₁ - (S - 2) ^ 2 / (2 * δ)

lemma smoothSlopeA_bounds {S M δ : ℝ} (hS : 2 ≤ S) (hδ : 0 < δ) (t : ℝ) :
    2 ≤ smoothSlopeA S M δ t ∧ smoothSlopeA S M δ t ≤ S := by
  unfold smoothSlopeA
  dsimp only
  split_ifs with h1 h2
  · exact ⟨hS, le_rfl⟩
  · have hmul : -(S - 2) ≤ δ * (t - -Real.log M) := by
      have : -((S - 2) / δ) ≤ t - -Real.log M := by linarith
      have h := mul_le_mul_of_nonneg_left this hδ.le
      rw [mul_neg, mul_div_cancel₀ _ hδ.ne'] at h; exact h
    have hle : δ * (t - -Real.log M) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ.le (by linarith)
    constructor <;> linarith
  · exact ⟨le_rfl, hS⟩

lemma smoothSlopePhi_zero {S M δ : ℝ} (hM : 1 ≤ M) : smoothSlopePhi S M δ 0 = 0 := by
  unfold smoothSlopePhi
  dsimp only
  have ht₁ : -Real.log M ≤ 0 := neg_nonpos.mpr (Real.log_nonneg hM)
  rw [if_pos ht₁, mul_zero]

lemma smoothSlopePhi_lower {S M δ : ℝ} (hS : 2 ≤ S) (hδ : 0 < δ) (t : ℝ) :
    2 * t + (S - 2) * (-Real.log M) - (S - 2) ^ 2 / (2 * δ) ≤ smoothSlopePhi S M δ t := by
  unfold smoothSlopePhi
  dsimp only
  set t₁ := -Real.log M
  set t₂ := t₁ - (S - 2) / δ
  split_ifs with h1 h2
  · have hpos : 0 ≤ (S - 2) ^ 2 / (2 * δ) := by positivity
    nlinarith
  · have hsq : 0 ≤ (δ / 2) * (t - t₂) ^ 2 := by positivity
    have hid : (S * t + (δ / 2) * (t - t₁) ^ 2) - (2 * t + (S - 2) * t₁ - (S - 2) ^ 2 / (2 * δ)) =
        (δ / 2) * (t - t₂) ^ 2 := by
      dsimp [t₂]; field_simp [hδ.ne']; ring
    linarith
  · exact le_rfl

lemma smoothSlopePhi_quad_upper {S M δ : ℝ} (hS : 2 ≤ S) (hδ : 0 < δ) (t u : ℝ) :
    smoothSlopePhi S M δ (t + u) - smoothSlopePhi S M δ t ≤
      smoothSlopeA S M δ t * u + (δ / 2) * u ^ 2 := by
  unfold smoothSlopePhi smoothSlopeA
  dsimp only
  set t₁ := -Real.log M
  set t₂ := t₁ - (S - 2) / δ
  have hdiff : t₁ - t₂ = (S - 2) / δ := by dsimp [t₂]; ring
  have hS2 : δ * (t₁ - t₂) = S - 2 := by rw [hdiff, mul_div_cancel₀ _ hδ.ne']
  have hS_eq : S = 2 + δ * (t₁ - t₂) := by linarith
  have hconst : (S - 2) ^ 2 / (2 * δ) = (δ / 2) * (t₁ - t₂) ^ 2 := by
    rw [hdiff]; field_simp [hδ.ne']
  have ht12 : 0 ≤ t₁ - t₂ := by rw [hdiff]; exact div_nonneg (by linarith) hδ.le
  split_ifs with htu1 ht1 ht2 htu2 ht1' ht2' htu2' ht1'' ht2''
  · nlinarith [sq_nonneg u]
  · nlinarith [sq_nonneg (t + u - t₁), sq_nonneg (t - t₁)]
  · rw [hconst, hS_eq]
    have h1 := mul_nonneg hδ.le (sq_nonneg (t + u - t₁))
    have h2 := mul_nonneg hδ.le (sq_nonneg (t - t₂))
    have h3 := mul_nonneg hδ.le (mul_nonneg ht12 (by linarith : 0 ≤ t₂ - t))
    have h4 := mul_nonneg hδ.le (mul_nonneg (by linarith : 0 ≤ t + u - t₁) (by linarith : 0 ≤ t₂ - t))
    linarith
  · have h1 := mul_nonneg hδ.le (sq_nonneg (t - t₁))
    have h2 := mul_nonneg hδ.le (mul_nonneg (by linarith : 0 ≤ t - t₁) (by linarith : 0 ≤ t₁ - (t + u)))
    linarith
  · nlinarith
  · rw [hconst, hS_eq]
    have h1 := mul_nonneg hδ.le (sq_nonneg (t - t₂))
    have h2 := mul_nonneg hδ.le (mul_nonneg (by linarith : 0 ≤ t + u - t₂) (by linarith : 0 ≤ t₂ - t))
    linarith
  · rw [hconst, hS_eq]
    have h1 := mul_nonneg hδ.le (sq_nonneg (t - t₁))
    have h2 := mul_nonneg hδ.le (sq_nonneg (t₂ - (t + u)))
    have h3 := mul_nonneg hδ.le (mul_nonneg ht12 (by linarith : 0 ≤ t - t₁))
    have h4 := mul_nonneg hδ.le (mul_nonneg ht12 (by linarith : 0 ≤ t₂ - (t + u)))
    have h5 := mul_nonneg hδ.le (mul_nonneg (by linarith : 0 ≤ t - t₁) (by linarith : 0 ≤ t₂ - (t + u)))
    linarith
  · rw [hconst, hS_eq]
    have h1 := mul_nonneg hδ.le (sq_nonneg (t₂ - (t + u)))
    have h2 := mul_nonneg hδ.le (mul_nonneg (by linarith : 0 ≤ t - t₂) (by linarith : 0 ≤ t₂ - (t + u)))
    linarith
  · nlinarith [sq_nonneg u]

/-- Potential function `F(z) = exp(Φ(ln z))` for `z > 0`, `F(0) = 0`. -/
noncomputable def smoothPotential (S M δ z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else Real.exp (smoothSlopePhi S M δ (Real.log z))

lemma smoothPotential_nonneg (S M δ z : ℝ) : 0 ≤ smoothPotential S M δ z := by
  unfold smoothPotential; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

lemma smoothPotential_one {S M δ : ℝ} (hM : 1 ≤ M) : smoothPotential S M δ 1 = 1 := by
  unfold smoothPotential
  rw [if_neg (by norm_num), Real.log_one, smoothSlopePhi_zero hM, Real.exp_zero]

lemma smoothPotential_lower {S M δ : ℝ} (hS : 2 ≤ S) (hδ : 0 < δ) (z : ℝ) (hz : 0 ≤ z) :
    Real.exp ((S - 2) * (-Real.log M) - (S - 2) ^ 2 / (2 * δ)) * z ^ 2 ≤ smoothPotential S M δ z := by
  unfold smoothPotential
  by_cases hz0 : z ≤ 0
  · have : z = 0 := le_antisymm hz0 hz
    rw [if_pos hz0, this]; simp
  · rw [if_neg hz0]
    have hz_pos : 0 < z := lt_of_not_ge hz0
    calc Real.exp ((S - 2) * (-Real.log M) - (S - 2) ^ 2 / (2 * δ)) * z ^ 2
        = Real.exp ((S - 2) * (-Real.log M) - (S - 2) ^ 2 / (2 * δ)) * Real.exp (2 * Real.log z) := by
          congr 1; rw [mul_comm, Real.exp_mul, Real.exp_log hz_pos]; norm_cast
      _ = Real.exp (2 * Real.log z + (S - 2) * (-Real.log M) - (S - 2) ^ 2 / (2 * δ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (smoothSlopePhi S M δ (Real.log z)) :=
          Real.exp_le_exp.mpr (smoothSlopePhi_lower hS hδ (Real.log z))

lemma smoothPotential_step {S M δ z r L : ℝ} (hS : 2 ≤ S) (hδ : 0 < δ)
    (hz : 0 < z) (hr : 0 ≤ r) (hL : 0 < r → |Real.log r| ≤ L) :
    smoothPotential S M δ (z * r) ≤
      smoothPotential S M δ z * r ^ (smoothSlopeA S M δ (Real.log z)) * Real.exp ((δ / 2) * L ^ 2) := by
  by_cases hr0 : r = 0
  · rw [hr0, mul_zero]
    unfold smoothPotential
    rw [if_pos le_rfl]
    have ha_pos : 0 < smoothSlopeA S M δ (Real.log z) := by
      linarith [(smoothSlopeA_bounds (M := M) hS hδ (Real.log z)).1]
    exact mul_nonneg (mul_nonneg (by split_ifs <;> positivity) (Real.rpow_nonneg le_rfl _)) (Real.exp_pos _).le
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    unfold smoothPotential
    rw [if_neg (not_le.mpr (mul_pos hz hr_pos)), if_neg (not_le.mpr hz),
      Real.log_mul hz.ne' hr_pos.ne']
    have hq := smoothSlopePhi_quad_upper (M := M) hS hδ (Real.log z) (Real.log r)
    have hlog_sq : (Real.log r) ^ 2 ≤ L ^ 2 := by
      have := hL hr_pos
      nlinarith [sq_abs (Real.log r), abs_nonneg (Real.log r)]
    have hexp_le : smoothSlopePhi S M δ (Real.log z + Real.log r) ≤
        smoothSlopePhi S M δ (Real.log z) + smoothSlopeA S M δ (Real.log z) * Real.log r + (δ / 2) * L ^ 2 := by
      nlinarith
    calc Real.exp (smoothSlopePhi S M δ (Real.log z + Real.log r))
        ≤ Real.exp (smoothSlopePhi S M δ (Real.log z) + smoothSlopeA S M δ (Real.log z) * Real.log r + (δ / 2) * L ^ 2) :=
          Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (smoothSlopePhi S M δ (Real.log z)) *
          Real.exp (smoothSlopeA S M δ (Real.log z) * Real.log r) * Real.exp ((δ / 2) * L ^ 2) := by
          rw [Real.exp_add, Real.exp_add]
      _ = Real.exp (smoothSlopePhi S M δ (Real.log z)) *
          r ^ (smoothSlopeA S M δ (Real.log z)) * Real.exp ((δ / 2) * L ^ 2) := by
          congr 2; rw [Real.rpow_def_of_pos hr_pos, mul_comm]

/-- Block-diagonal matrix assembled from `k` square blocks of size `d × d`. -/
def blockDiagMat {k d : ℕ} (B : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (k * d)) (Fin (k * d)) ℂ :=
  Matrix.of fun i j =>
    let p := finProdFinEquiv.symm i
    let q := finProdFinEquiv.symm j
    if p.1 = q.1 then B p.1 p.2 q.2 else 0

lemma blockDiagMat_mul {k d : ℕ} (A B : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    blockDiagMat A * blockDiagMat B = blockDiagMat (fun i => A i * B i) := by
  ext x y
  obtain ⟨i₁, a₁, rfl⟩ : ∃ i₁ a₁, x = finProdFinEquiv (i₁, a₁) :=
    ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
  obtain ⟨i₂, a₂, rfl⟩ : ∃ i₂ a₂, y = finProdFinEquiv (i₂, a₂) :=
    ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
  simp only [Matrix.mul_apply, blockDiagMat, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  by_cases h : i₁ = i₂
  · subst h
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro j _ hj; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro b _
    by_cases h1 : i₁ = j
    · subst h1; simp [h]
    · simp [h1]

lemma blockDiagMat_conjTranspose {k d : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    (blockDiagMat A)ᴴ = blockDiagMat (fun i => (A i)ᴴ) := by
  ext x y
  obtain ⟨i₁, a₁, rfl⟩ : ∃ i₁ a₁, x = finProdFinEquiv (i₁, a₁) :=
    ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
  obtain ⟨i₂, a₂, rfl⟩ : ∃ i₂ a₂, y = finProdFinEquiv (i₂, a₂) :=
    ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
  simp only [Matrix.conjTranspose_apply, blockDiagMat, Matrix.of_apply, Equiv.symm_apply_apply]
  by_cases h : i₁ = i₂
  · subst h; simp
  · simp [h, Ne.symm h]

lemma blockDiagMat_posSemidef {k d : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i, (A i).PosSemidef) : (blockDiagMat A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, blockDiagMat_conjTranspose]; congr 1; funext i; exact (hA i).isHermitian.eq, fun z => ?_⟩
  have hsum : star z ⬝ᵥ (blockDiagMat A).mulVec z =
      ∑ i : Fin k, star (fun a : Fin d => z (finProdFinEquiv (i, a))) ⬝ᵥ
        (A i).mulVec (fun a : Fin d => z (finProdFinEquiv (i, a))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun b _ => by
        simp only [blockDiagMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte]
    · intro j _ hj; apply Finset.sum_eq_zero; intro b _
      simp only [blockDiagMat, Matrix.of_apply, Equiv.symm_apply_apply, Ne.symm hj, ↓reduceIte, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hsum]
  exact Finset.sum_nonneg fun i _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hA i)).2 _

lemma blockDiagMat_trace {k d : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    (blockDiagMat A).trace = ∑ i : Fin k, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by
    simp only [blockDiagMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte]

/-- Trace norm of a block-diagonal matrix equals the sum of the trace norms of its blocks. -/
lemma traceNorm_blockDiagMat {k d : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    traceNorm (blockDiagMat A) = ∑ i : Fin k, traceNorm (A i) := by
  let S : Fin k → Matrix (Fin d) (Fin d) ℂ := fun i => CFC.sqrt ((A i)ᴴ * A i)
  have hS_psd : (blockDiagMat S).PosSemidef :=
    blockDiagMat_posSemidef S fun i => Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hS_sq : blockDiagMat S * blockDiagMat S = (blockDiagMat A)ᴴ * blockDiagMat A := by
    rw [blockDiagMat_mul, blockDiagMat_conjTranspose, blockDiagMat_mul]
    congr 1; funext i
    exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self (A i)))
  have hsqrt : CFC.sqrt ((blockDiagMat A)ᴴ * blockDiagMat A) = blockDiagMat S := by
    exact (CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self _))
      (Matrix.nonneg_iff_posSemidef.mpr hS_psd)).mpr hS_sq
  unfold traceNorm
  rw [hsqrt, blockDiagMat_trace, Complex.re_sum]

/-- Block-diagonal CPTP channel acting by `Φ i` on the `i`-th block of size `d₁ → d₂`. -/
noncomputable def blockDiagChannel {k d₁ d₂ : ℕ} (Φ : Fin k → QuantumChannel d₁ d₂) :
    QuantumChannel (k * d₁) (k * d₂) := by
  classical
  let e := Fintype.equivFin (Σ i : Fin k, Fin (Φ i).numKraus)
  let N := Fintype.card (Σ i : Fin k, Fin (Φ i).numKraus)
  refine
    { numKraus := N
      kraus := fun idx =>
        let ir := e.symm idx
        Matrix.of fun x y =>
          let px := finProdFinEquiv.symm x
          let py := finProdFinEquiv.symm y
          if px.1 = ir.1 ∧ py.1 = ir.1 then (Φ ir.1).kraus ir.2 px.2 py.2 else 0
      tracePreserving := by
        have hkr : ∀ (i : Fin k) (r : Fin (Φ i).numKraus),
            (Matrix.of fun (x : Fin (k * d₂)) (y : Fin (k * d₁)) =>
              if (finProdFinEquiv.symm x).1 = (e.symm (e ⟨i, r⟩)).1 ∧ (finProdFinEquiv.symm y).1 = (e.symm (e ⟨i, r⟩)).1
              then (Φ (e.symm (e ⟨i, r⟩)).1).kraus (e.symm (e ⟨i, r⟩)).2 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2 else 0) =
            (Matrix.of fun (x : Fin (k * d₂)) (y : Fin (k * d₁)) =>
              if (finProdFinEquiv.symm x).1 = i ∧ (finProdFinEquiv.symm y).1 = i
              then (Φ i).kraus r (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2 else 0) := by
          intro i r; rw [Equiv.symm_apply_apply]
        rw [← Equiv.sum_comp e, Fintype.sum_sigma]
        simp_rw [hkr]
        ext x y
        obtain ⟨i₁, a₁, rfl⟩ : ∃ i₁ a₁, x = finProdFinEquiv (i₁, a₁) :=
          ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
        obtain ⟨i₂, a₂, rfl⟩ : ∃ i₂ a₂, y = finProdFinEquiv (i₂, a₂) :=
          ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply, Equiv.symm_apply_apply]
        by_cases hi : i₁ = i₂
        · subst hi
          rw [Finset.sum_eq_single i₁]
          · have htp := congrFun (congrFun (Φ i₁).tracePreserving a₁) a₂
            simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at htp
            have hinner : ∀ r : Fin (Φ i₁).numKraus,
                ∑ z : Fin (k * d₂),
                  star (if (finProdFinEquiv.symm z).1 = i₁ ∧ i₁ = i₁ then (Φ i₁).kraus r (finProdFinEquiv.symm z).2 a₁ else 0) *
                  (if (finProdFinEquiv.symm z).1 = i₁ ∧ i₁ = i₁ then (Φ i₁).kraus r (finProdFinEquiv.symm z).2 a₂ else 0) =
                ∑ b : Fin d₂, star ((Φ i₁).kraus r b a₁) * (Φ i₁).kraus r b a₂ := fun r => by
              rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i₁]
              · refine Finset.sum_congr rfl fun b _ => by rw [Equiv.symm_apply_apply]; simp
              · intro j _ hj; apply Finset.sum_eq_zero; intro b _; rw [Equiv.symm_apply_apply]; simp [hj]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            have hsum_eq : ∑ r : Fin (Φ i₁).numKraus,
                ∑ z : Fin (k * d₂),
                  star (if (finProdFinEquiv.symm z).1 = i₁ ∧ i₁ = i₁ then (Φ i₁).kraus r (finProdFinEquiv.symm z).2 a₁ else 0) *
                  (if (finProdFinEquiv.symm z).1 = i₁ ∧ i₁ = i₁ then (Φ i₁).kraus r (finProdFinEquiv.symm z).2 a₂ else 0) =
                if a₁ = a₂ then 1 else 0 :=
              (Finset.sum_congr rfl fun r _ => hinner r).trans htp
            rw [hsum_eq]
            by_cases ha : a₁ = a₂
            · subst ha; simp
            · have hne : finProdFinEquiv (i₁, a₁) ≠ finProdFinEquiv (i₁, a₂) := fun h =>
                ha (congrArg Prod.snd (finProdFinEquiv.injective h))
              simp [ha, hne]
          · intro j _ hj; apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro z _
            simp [Ne.symm hj]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · have hne : finProdFinEquiv (i₁, a₁) ≠ finProdFinEquiv (i₂, a₂) := fun h =>
            hi (congrArg Prod.fst (finProdFinEquiv.injective h))
          rw [if_neg hne]
          apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro r _
          apply Finset.sum_eq_zero; intro z _
          by_cases h1 : i₁ = j
          · subst h1; simp [Ne.symm hi]
          · simp [h1] }

lemma blockDiagChannel_applyMat {k d₁ d₂ : ℕ} (Φ : Fin k → QuantumChannel d₁ d₂)
    (B : Fin k → Matrix (Fin d₁) (Fin d₁) ℂ) :
    (blockDiagChannel Φ).applyMat (blockDiagMat B) =
    blockDiagMat (fun i => (Φ i).applyMat (B i)) := by
  classical
  let e := Fintype.equivFin (Σ i : Fin k, Fin (Φ i).numKraus)
  have hkr : ∀ (i : Fin k) (r : Fin (Φ i).numKraus),
      (blockDiagChannel Φ).kraus (e ⟨i, r⟩) =
      Matrix.of fun (x : Fin (k * d₂)) (y : Fin (k * d₁)) =>
        if (finProdFinEquiv.symm x).1 = i ∧ (finProdFinEquiv.symm y).1 = i
        then (Φ i).kraus r (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2 else 0 := by
    intro i r; simp only [blockDiagChannel]; erw [Equiv.symm_apply_apply]
  unfold QuantumChannel.applyMat
  erw [← Equiv.sum_comp e, Fintype.sum_sigma]
  simp_rw [hkr]
  ext x y
  obtain ⟨i₁, b₁, rfl⟩ : ∃ i₁ b₁, x = finProdFinEquiv (i₁, b₁) :=
    ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
  obtain ⟨i₂, b₂, rfl⟩ : ∃ i₂ b₂, y = finProdFinEquiv (i₂, b₂) :=
    ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
  by_cases hi : i₁ = i₂
  · subst hi
    have hrhs : blockDiagMat (fun i => (Φ i).applyMat (B i)) (finProdFinEquiv (i₁, b₁)) (finProdFinEquiv (i₁, b₂)) =
        ∑ r : Fin (Φ i₁).numKraus, ∑ a₂ : Fin d₁,
          (∑ a₁ : Fin d₁, (Φ i₁).kraus r b₁ a₁ * B i₁ a₁ a₂) * star ((Φ i₁).kraus r b₂ a₂) := by
      dsimp only [blockDiagMat, Matrix.of_apply]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, if_pos rfl]
      simp only [QuantumChannel.applyMat, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    erw [hrhs]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single i₁]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i₁]
      · refine Finset.sum_congr rfl fun a₂ _ => ?_
        simp only [Equiv.symm_apply_apply, and_self, ↓reduceIte]
        congr 1
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i₁]
        · refine Finset.sum_congr rfl fun a₁ _ => by
            simp only [blockDiagMat, Matrix.of_apply, Equiv.symm_apply_apply, and_self, ↓reduceIte]
        · intro j _ hj; apply Finset.sum_eq_zero; intro a₁ _
          simp only [blockDiagMat, Matrix.of_apply, Equiv.symm_apply_apply, hj, and_false, ↓reduceIte, zero_mul]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro j _ hj; apply Finset.sum_eq_zero; intro a₂ _
        simp only [Equiv.symm_apply_apply, hj, and_false, ↓reduceIte, star_zero, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro j _ hj; apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro z _
      simp [Ne.symm hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · simp only [blockDiagMat, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Equiv.symm_apply_apply, if_neg hi]
    apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro r _
    apply Finset.sum_eq_zero; intro z _
    by_cases h1 : i₁ = j
    · subst h1; simp [Ne.symm hi]
    · simp [h1]

/-- **Theorem 2(a) Converse**: For same-law flagged-isometry channels and every `s ≥ 2`,
    `adaptiveError N₀ N₁ n ≥ (1/4) c_s^n`, hence `upperAdapExponent N₀ N₁ ≤ negLogEReal c_⋆`. -/
theorem flaggedIsometry_adaptive_converse {m dA dE : ℕ} (hdA : 0 < dA) (hm : 0 < m)
    (p : Fin m → ℝ) (hp : ∀ j, 0 < p j) (hsum : ∑ j : Fin m, p j = 1)
    (V₀ V₁ : Fin m → Matrix (Fin dE) (Fin dA) ℂ)
    (hV₀ : ∀ j, (V₀ j)ᴴ * V₀ j = 1) (hV₁ : ∀ j, (V₁ j)ᴴ * V₁ j = 1) :
    let N₀ := flaggedIsometryChannel p (fun j => (hp j).le) hsum V₀ hV₀
    let N₁ := flaggedIsometryChannel p (fun j => (hp j).le) hsum V₁ hV₁
    let H : Fin m → Matrix (Fin dA) (Fin dA) ℂ := fun j => (V₀ j)ᴴ * V₁ j
    (∀ (s : ℝ), 2 ≤ s → ∀ n : ℕ, (1 / 4 : ℝ) * (flaggedMoment p H s) ^ n ≤ adaptiveError N₀ N₁ n) ∧
    upperAdapExponent N₀ N₁ ≤ negLogEReal (flaggedCStar p H) := by
  intro N₀ N₁ H
  have hH_op : ∀ j, opNorm (H j) ≤ 1 := fun j => by
    rw [opNorm_le_iff zero_le_one]
    intro x; rw [one_pow, one_mul]
    have hV1x : vecNormSq ((V₁ j).mulVec x) = vecNormSq x := by
      have h : (vecNormSq ((V₁ j).mulVec x) : ℂ) = (vecNormSq x : ℂ) := by
        rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hV₁ j, Matrix.one_mulVec]
      exact_mod_cast h
    have hV0_op : opNorm (V₀ j)ᴴ ≤ 1 := by
      rw [opNorm_conjTranspose, opNorm_le_iff zero_le_one]
      intro y; rw [one_pow, one_mul]
      have h : (vecNormSq ((V₀ j).mulVec y) : ℂ) = (vecNormSq y : ℂ) := by
        rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hV₀ j, Matrix.one_mulVec]
      exact (by exact_mod_cast h : vecNormSq ((V₀ j).mulVec y) = vecNormSq y).le
    calc vecNormSq ((H j).mulVec x) = vecNormSq ((V₀ j)ᴴ.mulVec ((V₁ j).mulVec x)) := by
          dsimp [H]; rw [Matrix.mulVec_mulVec]
      _ ≤ opNorm (V₀ j)ᴴ ^ 2 * vecNormSq ((V₁ j).mulVec x) := vecNormSq_mulVec_le_opNorm _ _
      _ ≤ 1 ^ 2 * vecNormSq x := by rw [hV1x]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opNorm_nonneg _) hV0_op 2) (vecNormSq_nonneg x)
      _ = vecNormSq x := by ring
  have hcs_nonneg : ∀ s, 2 ≤ s → 0 ≤ flaggedMoment p H s := fun s _ =>
    Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun j _ =>
      mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
  -- Single-branch isometry channel `|j⟩⟨j| ⊗ V_{b,j}`
  have hbranch : ∀ (V : Fin m → Matrix (Fin dE) (Fin dA) ℂ) (hV : ∀ j, (V j)ᴴ * V j = 1) (j : Fin m),
      ∃ C : QuantumChannel dA (m * dE), C.numKraus = 1 ∧
        ∀ (a : Fin C.numKraus), C.kraus a = Matrix.of fun x i =>
          let px := finProdFinEquiv.symm x
          if px.1 = j then V j px.2 i else 0 := by
    intro V hV j
    refine ⟨{ numKraus := 1
              kraus := fun _ => Matrix.of fun x i =>
                let px := finProdFinEquiv.symm x
                if px.1 = j then V j px.2 i else 0
              tracePreserving := by
                ext a b
                simp only [Matrix.sum_apply, Fin.sum_univ_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Matrix.of_apply, Matrix.one_apply]
                rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single j]
                · have h := congrFun (congrFun (hV j) a) b
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
                  simpa using h
                · intro k _ hk; apply Finset.sum_eq_zero; intro e _; rw [Equiv.symm_apply_apply]; simp [hk]
                · intro h0; exact absurd (Finset.mem_univ _) h0 }, rfl, fun _ => rfl⟩
  have hmain : ∀ (s : ℝ) (hs : 2 ≤ s) (n dOut : ℕ) (S : AdaptiveStrategy dA (m * dE) n dOut),
      ∃ (q : Fin (m ^ n) → ℝ) (ρ σ : Fin (m ^ n) → DensityMatrix dOut),
        (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (S.output N₀).mat = ∑ ω, (q ω : ℂ) • (ρ ω).mat ∧
        (S.output N₁).mat = ∑ ω, (q ω : ℂ) • (σ ω).mat ∧
        (flaggedMoment p H s) ^ n ≤ ∑ ω, q ω * (rootFidelity (ρ ω) (σ ω)) ^ s := by
    intro s hs n
    induction n with
    | zero =>
      intro dOut S
      cases S with
      | base dR hdR init =>
        have hcard : m ^ 0 = 1 := pow_zero m
        refine ⟨fun _ => 1, fun _ => init, fun _ => init, fun _ => zero_le_one, ?_, ?_, ?_, ?_⟩
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_nsmul]
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [AdaptiveStrategy.output]
          · intro ω _ hω; exfalso; apply hω; apply Fin.ext; have := ω.2; omega
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [AdaptiveStrategy.output]
          · intro ω _ hω; exfalso; apply hω; apply Fin.ext; have := ω.2; omega
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · rw [pow_zero, Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [rootFidelity_self, Real.one_rpow]
          · intro ω _ hω; exfalso; apply hω; apply Fin.ext; have := ω.2; omega
          · intro h0; exact absurd (Finset.mem_univ _) h0
    | succ n ih =>
      intro dOut S
      cases S with
      | step prev dR hdR prep =>
        obtain ⟨q, ρ, σ, hq_nonneg, hq_sum, hS0, hS1, hfid_ih⟩ := ih _ prev
        let ρ' : Fin (m ^ n) → DensityMatrix (dR * dA) := fun ω => applyDensity prep (ρ ω)
        let σ' : Fin (m ^ n) → DensityMatrix (dR * dA) := fun ω => applyDensity prep (σ ω)
        choose C₀ hC₀_num hC₀_k using hbranch V₀ hV₀
        choose C₁ hC₁_num hC₁_k using hbranch V₁ hV₁
        let e : Fin (m ^ n) × Fin m ≃ Fin (m ^ (n + 1)) := finProdFinEquiv
        let q' : Fin (m ^ (n + 1)) → ℝ := fun idx => let p' := e.symm idx; q p'.1 * p p'.2
        let ρ'' : Fin (m ^ (n + 1)) → DensityMatrix (dR * (m * dE)) := fun idx =>
          let p' := e.symm idx; applyDensity (idTensorChannel dR (C₀ p'.2)) (ρ' p'.1)
        let σ'' : Fin (m ^ (n + 1)) → DensityMatrix (dR * (m * dE)) := fun idx =>
          let p' := e.symm idx; applyDensity (idTensorChannel dR (C₁ p'.2)) (σ' p'.1)
        have hq'_nonneg : ∀ idx, 0 ≤ q' idx := fun idx => mul_nonneg (hq_nonneg _) (hp _).le
        have hq'_sum : ∑ idx, q' idx = 1 := by
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
          simp_rw [q', Equiv.symm_apply_apply, ← Finset.mul_sum, hsum, mul_one, hq_sum]
        have hdecomp : ∀ (V : Fin m → Matrix (Fin dE) (Fin dA) ℂ) (hV : ∀ j, (V j)ᴴ * V j = 1)
            (C : Fin m → QuantumChannel dA (m * dE))
            (hC_num : ∀ j, (C j).numKraus = 1)
            (hC_k : ∀ j (a : Fin (C j).numKraus), (C j).kraus a =
              Matrix.of fun x i => let px := finProdFinEquiv.symm x; if px.1 = j then V j px.2 i else 0)
            (τ : DensityMatrix (dR * dA)),
            (applyDensity (idTensorChannel dR (flaggedIsometryChannel p (fun j => (hp j).le) hsum V hV)) τ).mat =
            ∑ j : Fin m, (p j : ℂ) • (applyDensity (idTensorChannel dR (C j)) τ).mat := by
          intro V hV C hC_num hC_k τ
          ext x y
          simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel, flaggedIsometryChannel,
            Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsum1 : (∑ k : Fin (C j).numKraus,
              (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((C j).kraus k) * τ.mat *
              (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((C j).kraus k))ᴴ) x y) =
              (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((C j).kraus ⟨0, by rw [hC_num j]; omega⟩) * τ.mat *
              (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((C j).kraus ⟨0, by rw [hC_num j]; omega⟩))ᴴ) x y := by
            rw [Finset.sum_eq_single ⟨0, by rw [hC_num j]; omega⟩]
            · intro k _ hk; exfalso; apply hk; apply Fin.ext; have hk1 : k.1 < 1 := by simpa [hC_num j] using k.2
              exact Nat.lt_one_iff.mp hk1
            · intro h0; exact absurd (Finset.mem_univ _) h0
          erw [hsum1, hC_k j ⟨0, by rw [hC_num j]; omega⟩]
          have hk_smul : kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ)
              (Matrix.of fun (x' : Fin (m * dE)) (i : Fin dA) =>
                let px := finProdFinEquiv.symm x'; if px.1 = j then (Real.sqrt (p j) : ℂ) * V j px.2 i else 0) =
              (Real.sqrt (p j) : ℂ) • kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ)
              (Matrix.of fun (x' : Fin (m * dE)) (i : Fin dA) =>
                let px := finProdFinEquiv.symm x'; if px.1 = j then V j px.2 i else 0) := by
            ext u v
            obtain ⟨r₁, b₁, rfl⟩ : ∃ r₁ b₁, u = finProdFinEquiv (r₁, b₁) :=
              ⟨(finProdFinEquiv.symm u).1, (finProdFinEquiv.symm u).2, (finProdFinEquiv.apply_symm_apply u).symm⟩
            obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, v = finProdFinEquiv (r₂, a₂) :=
              ⟨(finProdFinEquiv.symm v).1, (finProdFinEquiv.symm v).2, (finProdFinEquiv.apply_symm_apply v).symm⟩
            simp only [Matrix.smul_apply, smul_eq_mul, kronMat_finProd, Matrix.of_apply]
            split_ifs <;> ring
          rw [hk_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
          have hsq : star (Real.sqrt (p j) : ℂ) * (Real.sqrt (p j) : ℂ) = (p j : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp j).le]
          rw [hsq]; simp [Matrix.smul_apply, smul_eq_mul]
        have hlin_apply : ∀ {d₁ d₂ : ℕ} (Φ : QuantumChannel d₁ d₂) (M : Fin (m ^ n) → Matrix (Fin d₁) (Fin d₁) ℂ)
            (w : Fin (m ^ n) → ℂ),
            Φ.applyMat (∑ ω, w ω • M ω) = ∑ ω, w ω • Φ.applyMat (M ω) := by
          intro d₁ d₂ Φ M w
          simp only [QuantumChannel.applyMat, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => by rw [Finset.smul_sum]
        have hS0' : ((AdaptiveStrategy.step prev dR hdR prep).output N₀).mat = ∑ idx, (q' idx : ℂ) • (ρ'' idx).mat := by
          change (idTensorChannel dR N₀).applyMat (prep.applyMat (prev.output N₀).mat) = _
          rw [hS0, hlin_apply prep, hlin_apply (idTensorChannel dR N₀)]
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun ω _ => ?_
          have h1 := hdecomp V₀ hV₀ C₀ hC₀_num hC₀_k (ρ' ω)
          change (q ω : ℂ) • (applyDensity (idTensorChannel dR N₀) (ρ' ω)).mat = _
          rw [h1, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            simp only [q', ρ'', Equiv.symm_apply_apply, Complex.ofReal_mul, smul_smul]
        have hS1' : ((AdaptiveStrategy.step prev dR hdR prep).output N₁).mat = ∑ idx, (q' idx : ℂ) • (σ'' idx).mat := by
          change (idTensorChannel dR N₁).applyMat (prep.applyMat (prev.output N₁).mat) = _
          rw [hS1, hlin_apply prep, hlin_apply (idTensorChannel dR N₁)]
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun ω _ => ?_
          have h1 := hdecomp V₁ hV₁ C₁ hC₁_num hC₁_k (σ' ω)
          change (q ω : ℂ) • (applyDensity (idTensorChannel dR N₁) (σ' ω)).mat = _
          rw [h1, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            simp only [q', σ'', Equiv.symm_apply_apply, Complex.ofReal_mul, smul_smul]
        have hstep_fid : ∀ ω : Fin (m ^ n),
            flaggedMoment p H s * (rootFidelity (ρ ω) (σ ω)) ^ s ≤
            ∑ j : Fin m, p j * (rootFidelity (applyDensity (idTensorChannel dR (C₀ j)) (ρ' ω))
                                             (applyDensity (idTensorChannel dR (C₁ j)) (σ' ω))) ^ s := by
          intro ω
          have hdp : rootFidelity (ρ ω) (σ ω) ≤ rootFidelity (ρ' ω) (σ' ω) :=
            rootFidelity_data_processing_channel prep (ρ ω) (σ ω)
          by_cases h0 : rootFidelity (ρ' ω) (σ' ω) = 0
          · have hρσ0 : rootFidelity (ρ ω) (σ ω) = 0 :=
              le_antisymm (hdp.trans h0.le) (rootFidelity_nonneg _ _)
            rw [hρσ0, Real.zero_rpow (by linarith), mul_zero]
            exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (Real.rpow_nonneg (rootFidelity_nonneg _ _) _)
          · have hz : 0 < rootFidelity (ρ' ω) (σ' ω) := lt_of_le_of_ne (rootFidelity_nonneg _ _) (Ne.symm h0)
            -- Take Uhlmann purifications `u, v` of `ρ' ω, σ' ω`
            let d := dR * dA
            obtain ⟨u, v, hu_pt, hv_pt, hu, hv, huv⟩ := uhlmann_exists (ρ' ω) (σ' ω)
            let eP : Fin ((2 * d * dR) * dA) ≃ Fin ((2 * d) * (dR * dA)) :=
              (finProdFinEquiv.symm.trans
                ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
                  ((Equiv.prodAssoc _ _ _).trans
                    ((Equiv.refl _).prodCongr finProdFinEquiv)))).trans finProdFinEquiv
            let Y := partialTraceA (vecOuter (v ∘ eP) (u ∘ eP))
            have htrY : Y.trace = (rootFidelity (ρ' ω) (σ' ω) : ℂ) := by
              rw [partialTraceA_vecOuter_trace,
                show vecInner (u ∘ eP) (v ∘ eP) = vecInner u v from Equiv.sum_comp eP (fun i => star (u i) * v i), huv]
            let X : Matrix (Fin dA) (Fin dA) ℂ := ((rootFidelity (ρ' ω) (σ' ω) : ℂ))⁻¹ • Y
            have hX_tr : X.trace = 1 := by
              rw [Matrix.trace_smul, htrY, smul_eq_mul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hz.ne')]
            have hbranch_lb : ∀ j : Fin m,
                rootFidelity (ρ' ω) (σ' ω) * flaggedR (H j) X ≤
                rootFidelity (applyDensity (idTensorChannel dR (C₀ j)) (ρ' ω))
                             (applyDensity (idTensorChannel dR (C₁ j)) (σ' ω)) := by
              intro j
              have hle : traceNorm (transferMap (C₀ j) (C₁ j) Y) ≤
                  rootFidelity (applyDensity (idTensorChannel dR (C₀ j)) (ρ' ω))
                               (applyDensity (idTensorChannel dR (C₁ j)) (σ' ω)) := by
                have hu' : vecNormSq (u ∘ eP) = 1 := by
                  unfold vecNormSq; erw [Equiv.sum_comp eP (fun i => ‖u i‖ ^ 2)]; exact hu
                have hv' : vecNormSq (v ∘ eP) = 1 := by
                  unfold vecNormSq; erw [Equiv.sum_comp eP (fun i => ‖v i‖ ^ 2)]; exact hv
                rw [← purePair_transfer_identity (C₀ j) (C₁ j) (u ∘ eP) (v ∘ eP) hu' hv']
                -- Apply data processing of `rootFidelity` under `partialTraceA` over `2 * d`
                let eQ : Fin ((2 * d * dR) * (m * dE)) ≃ Fin ((2 * d) * (dR * (m * dE))) :=
                  (finProdFinEquiv.symm.trans
                    ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
                      ((Equiv.prodAssoc _ _ _).trans
                        ((Equiv.refl _).prodCongr finProdFinEquiv)))).trans finProdFinEquiv
                have hdp_tr := rootFidelity_data_processing_partialTraceA
                  (applyDensity (equivChannel eQ) (applyDensity (idTensorChannel (2 * d * dR) (C₀ j)) (pureState (u ∘ eP) hu')))
                  (applyDensity (equivChannel eQ) (applyDensity (idTensorChannel (2 * d * dR) (C₁ j)) (pureState (v ∘ eP) hv')))
                have hinv : rootFidelity (applyDensity (idTensorChannel (2 * d * dR) (C₀ j)) (pureState (u ∘ eP) hu'))
                    (applyDensity (idTensorChannel (2 * d * dR) (C₁ j)) (pureState (v ∘ eP) hv')) ≤
                    rootFidelity (applyDensity (equivChannel eQ) (applyDensity (idTensorChannel (2 * d * dR) (C₀ j)) (pureState (u ∘ eP) hu')))
                    (applyDensity (equivChannel eQ) (applyDensity (idTensorChannel (2 * d * dR) (C₁ j)) (pureState (v ∘ eP) hv'))) :=
                  rootFidelity_data_processing_channel (equivChannel eQ) _ _
                -- Partial trace over `2 * d` of `(id ⊗ C_b)(|u∘eP⟩⟨u∘eP|)` equals `(id_dR ⊗ C_b)(ρ' ω)`
                have hpt_eq : ∀ (C : QuantumChannel dA (m * dE)) (w : Fin (2 * d * (dR * dA)) → ℂ)
                    (hw : vecNormSq w = 1) (hw' : vecNormSq (w ∘ eP) = 1) (τ : DensityMatrix (dR * dA)),
                    partialTraceA (vecOuter w w) = τ.mat →
                    partialTraceA (applyDensity (equivChannel eQ)
                      (applyDensity (idTensorChannel (2 * d * dR) C) (pureState (w ∘ eP) hw'))).mat =
                    (applyDensity (idTensorChannel dR C) τ).mat := by
                  intro C w hw hw' τ hpt
                  ext idx₁ idx₂
                  obtain ⟨r₁, b₁, rfl⟩ : ∃ r₁ b₁, idx₁ = finProdFinEquiv (r₁, b₁) :=
                    ⟨(finProdFinEquiv.symm idx₁).1, (finProdFinEquiv.symm idx₁).2, (finProdFinEquiv.apply_symm_apply idx₁).symm⟩
                  obtain ⟨r₂, b₂, rfl⟩ : ∃ r₂ b₂, idx₂ = finProdFinEquiv (r₂, b₂) :=
                    ⟨(finProdFinEquiv.symm idx₂).1, (finProdFinEquiv.symm idx₂).2, (finProdFinEquiv.apply_symm_apply idx₂).symm⟩
                  simp only [applyDensity]
                  rw [equivChannel_applyMat]
                  simp only [partialTraceA, Matrix.of_apply, Matrix.submatrix_apply,
                    QuantumChannel.applyMat, idTensorChannel, Matrix.sum_apply, Matrix.mul_apply,
                    Matrix.conjTranspose_apply]
                  simp_rw [finProdFinEquiv_eq_mk]
                  have heQ_symm : ∀ (x : Fin (2 * d)) (r : Fin dR) (b : Fin (m * dE)),
                      eQ.symm (finProdFinEquiv (x, finProdFinEquiv (r, b))) =
                        finProdFinEquiv (finProdFinEquiv (x, r), b) := fun x r b => by simp [eQ]
                  have heP_app : ∀ (x : Fin (2 * d)) (r : Fin dR) (a : Fin dA),
                      eP (finProdFinEquiv (finProdFinEquiv (x, r), a)) =
                        finProdFinEquiv (x, finProdFinEquiv (r, a)) := fun x r a => by simp [eP]
                  simp_rw [heQ_symm]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  have hcollapse : ∀ {d₁ d₂ d₃ : ℕ} (K : Matrix (Fin d₃) (Fin d₂) ℂ)
                      (M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) (p₁ p₂ : Fin d₁) (q₁ q₂ : Fin d₃),
                      ∑ x, (∑ y, kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) K (finProdFinEquiv (p₁, q₁)) y * M y x) *
                        star (kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) K (finProdFinEquiv (p₂, q₂)) x) =
                      ∑ a₂ : Fin d₂, ∑ a₁ : Fin d₂,
                        K q₁ a₁ * M (finProdFinEquiv (p₁, a₁)) (finProdFinEquiv (p₂, a₂)) * star (K q₂ a₂) := by
                    intro d₁ d₂ d₃ K M p₁ p₂ q₁ q₂
                    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single p₂]
                    · refine Finset.sum_congr rfl fun a₂ _ => ?_
                      rw [kronMat_finProd, Matrix.one_apply_eq, one_mul, ← Equiv.sum_comp finProdFinEquiv,
                        Fintype.sum_prod_type, Finset.sum_eq_single p₁]
                      · rw [Finset.sum_mul]
                        refine Finset.sum_congr rfl fun a₁ _ => by rw [kronMat_finProd, Matrix.one_apply_eq, one_mul]
                      · intro x _ hx; apply Finset.sum_eq_zero; intro a₁ _
                        rw [kronMat_finProd, Matrix.one_apply_ne (Ne.symm hx), zero_mul, zero_mul]
                      · intro h0; exact absurd (Finset.mem_univ _) h0
                    · intro x _ hx; apply Finset.sum_eq_zero; intro a₂ _
                      rw [kronMat_finProd, Matrix.one_apply_ne (Ne.symm hx), zero_mul, star_zero, mul_zero]
                    · intro h0; exact absurd (Finset.mem_univ _) h0
                  simp_rw [hcollapse]
                  rw [Finset.sum_comm]
                  conv_lhs => arg 2; ext a₂; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
                  rw [← hpt]
                  simp only [partialTraceA, pureState, vecOuter, Matrix.of_apply, Function.comp_apply,
                    heP_app, finProdFinEquiv_eq_mk, Finset.mul_sum, Finset.sum_mul]
                have hdm0 : (⟨partialTraceA (applyDensity (equivChannel eQ)
                      (applyDensity (idTensorChannel (2 * d * dR) (C₀ j)) (pureState (u ∘ eP) hu'))).mat,
                    partialTraceA_posSemidef (applyDensity _ _).posSemidef,
                    by rw [partialTraceA_trace, (applyDensity _ _).trace_one]⟩ : DensityMatrix (dR * (m * dE))) =
                    applyDensity (idTensorChannel dR (C₀ j)) (ρ' ω) := by
                  cases h : applyDensity (idTensorChannel dR (C₀ j)) (ρ' ω)
                  congr; exact (hpt_eq (C₀ j) u hu hu' (ρ' ω) hu_pt).trans (congrArg DensityMatrix.mat h)
                have hdm1 : (⟨partialTraceA (applyDensity (equivChannel eQ)
                      (applyDensity (idTensorChannel (2 * d * dR) (C₁ j)) (pureState (v ∘ eP) hv'))).mat,
                    partialTraceA_posSemidef (applyDensity _ _).posSemidef,
                    by rw [partialTraceA_trace, (applyDensity _ _).trace_one]⟩ : DensityMatrix (dR * (m * dE))) =
                    applyDensity (idTensorChannel dR (C₁ j)) (σ' ω) := by
                  cases h : applyDensity (idTensorChannel dR (C₁ j)) (σ' ω)
                  congr; exact (hpt_eq (C₁ j) v hv hv' (σ' ω) hv_pt).trans (congrArg DensityMatrix.mat h)
                rw [hdm0, hdm1] at hdp_tr
                exact hinv.trans hdp_tr
              -- `transferMap (C₀ j) (C₁ j) Y` is a 1×1 matrix with entry `Tr(H j * Y)`
              have htn : traceNorm (transferMap (C₀ j) (C₁ j) Y) = ‖(H j * Y).trace‖ := by
                have h1 : (C₀ j).numKraus = 1 := hC₀_num j
                have h2 : (C₁ j).numKraus = 1 := hC₁_num j
                let M := transferMap (C₀ j) (C₁ j) Y
                have hM00 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = (H j * Y).trace := by
                  simp only [M, transferMap, Matrix.of_apply]
                  have hprod : ((C₀ j).kraus ⟨0, by omega⟩)ᴴ * (C₁ j).kraus ⟨0, by omega⟩ = H j := by
                    have hk0 := hC₀_k j ⟨0, by omega⟩; have hk1 := hC₁_k j ⟨0, by omega⟩
                    ext a b
                    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, H]
                    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single j]
                    · refine Finset.sum_congr rfl fun e _ => by
                        rw [hk0, hk1]; simp only [Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte]
                    · intro k _ hk; apply Finset.sum_eq_zero; intro e _
                      rw [hk0]; simp only [Matrix.of_apply, Equiv.symm_apply_apply, hk, ↓reduceIte, star_zero, zero_mul]
                    · intro h0'; exact absurd (Finset.mem_univ _) h0'
                  rw [hprod]
                -- Trace norm of 1×1 matrix `M` equals `‖M 0 0‖`
                let z := M ⟨0, by omega⟩ ⟨0, by omega⟩
                have hsq : Mᴴ * M = ((‖z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (C₀ j).numKraus) (Fin (C₀ j).numKraus) ℂ) := by
                  ext a b
                  have ha : a = ⟨0, by omega⟩ := Fin.ext (by have := a.2; omega)
                  have hb : b = ⟨0, by omega⟩ := Fin.ext (by have := b.2; omega)
                  subst ha hb
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
                    smul_eq_mul, mul_one]
                  rw [Finset.sum_eq_single ⟨0, by omega⟩]
                  · rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                  · intro k _ hk; exfalso; apply hk; apply Fin.ext; have := k.2; omega
                  · intro h0'; exact absurd (Finset.mem_univ _) h0'
                have hsqrt : CFC.sqrt (Mᴴ * M) = ((‖z‖ : ℝ) : ℂ) • (1 : Matrix (Fin (C₀ j).numKraus) (Fin (C₀ j).numKraus) ℂ) := by
                  have hpsd_rhs : (((‖z‖ : ℝ) : ℂ) • (1 : Matrix (Fin (C₀ j).numKraus) (Fin (C₀ j).numKraus) ℂ)).PosSemidef := by
                    simpa [Complex.real_smul] using Matrix.PosSemidef.smul (Matrix.PosSemidef.one (n := Fin (C₀ j).numKraus)) (norm_nonneg z)
                  refine (CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self M))
                    (Matrix.nonneg_iff_posSemidef.mpr hpsd_rhs)).mpr ?_
                  rw [hsq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul, sq]
                unfold traceNorm
                rw [hsqrt, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, h1, Nat.cast_one,
                  smul_eq_mul, mul_one, Complex.ofReal_re]
                dsimp only [z]; rw [hM00]
              have hsc : rootFidelity (ρ' ω) (σ' ω) * flaggedR (H j) X = ‖(H j * Y).trace‖ := by
                unfold flaggedR
                rw [show H j * X = ((rootFidelity (ρ' ω) (σ' ω) : ℂ))⁻¹ • (H j * Y) from Matrix.mul_smul _ _ _,
                  Matrix.trace_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
                  Real.norm_of_nonneg hz.le, mul_inv_cancel_left₀ hz.ne']
              rw [hsc, ← htn]; exact hle
            have hbdd_cs : BddBelow { w : ℝ | ∃ Y' : Matrix (Fin dA) (Fin dA) ℂ, Y'.trace = 1 ∧
                w = ∑ j : Fin m, p j * (flaggedR (H j) Y') ^ s } := by
              refine ⟨0, ?_⟩; rintro _ ⟨Y', _, rfl⟩
              exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
            have hcs_le : flaggedMoment p H s ≤ ∑ j : Fin m, p j * (flaggedR (H j) X) ^ s :=
              csInf_le hbdd_cs ⟨X, hX_tr, rfl⟩
            calc flaggedMoment p H s * (rootFidelity (ρ ω) (σ ω)) ^ s
                ≤ flaggedMoment p H s * (rootFidelity (ρ' ω) (σ' ω)) ^ s :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (rootFidelity_nonneg _ _) hdp (by linarith)) (hcs_nonneg s hs)
              _ ≤ (∑ j : Fin m, p j * (flaggedR (H j) X) ^ s) * (rootFidelity (ρ' ω) (σ' ω)) ^ s :=
                  mul_le_mul_of_nonneg_right hcs_le (Real.rpow_nonneg hz.le s)
              _ = ∑ j : Fin m, p j * (rootFidelity (ρ' ω) (σ' ω) * flaggedR (H j) X) ^ s := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Real.mul_rpow hz.le (show 0 ≤ flaggedR (H j) X from norm_nonneg _)]; ring
              _ ≤ ∑ j : Fin m, p j * (rootFidelity (applyDensity (idTensorChannel dR (C₀ j)) (ρ' ω))
                                                   (applyDensity (idTensorChannel dR (C₁ j)) (σ' ω))) ^ s := by
                  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j).le
                  exact Real.rpow_le_rpow (mul_nonneg hz.le (norm_nonneg _)) (hbranch_lb j) (by linarith)
        refine ⟨q', ρ'', σ'', hq'_nonneg, hq'_sum, hS0', hS1', ?_⟩
        rw [pow_succ', ← Equiv.sum_comp e, Fintype.sum_prod_type]
        calc flaggedMoment p H s * (flaggedMoment p H s) ^ n
            ≤ flaggedMoment p H s * ∑ ω, q ω * (rootFidelity (ρ ω) (σ ω)) ^ s :=
              mul_le_mul_of_nonneg_left hfid_ih (hcs_nonneg s hs)
          _ = ∑ ω, q ω * (flaggedMoment p H s * (rootFidelity (ρ ω) (σ ω)) ^ s) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
          _ ≤ ∑ ω, q ω * ∑ j : Fin m, p j * (rootFidelity (applyDensity (idTensorChannel dR (C₀ j)) (ρ' ω))
                                                           (applyDensity (idTensorChannel dR (C₁ j)) (σ' ω))) ^ s :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hstep_fid ω) (hq_nonneg ω)
          _ = ∑ ω, ∑ j : Fin m, q' (e (ω, j)) * (rootFidelity (ρ'' (e (ω, j))) (σ'' (e (ω, j)))) ^ s := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
                simp only [q', ρ'', σ'', Equiv.symm_apply_apply]; ring
  have hpe_lb : ∀ (s : ℝ), 2 ≤ s → ∀ n : ℕ, (1 / 4 : ℝ) * (flaggedMoment p H s) ^ n ≤ adaptiveError N₀ N₁ n := by
    intro s hs n
    have hne : Set.Nonempty {r : ℝ | ∃ (dOut : ℕ) (S : AdaptiveStrategy dA (m * dE) n dOut),
        r = helstromError (S.output N₀) (S.output N₁)} := by
      have h2 := (theorem1_adaptive_converse hdA N₀ N₁).2.1 n
      -- Build a trivial strategy
      let init1 : DensityMatrix 1 := ⟨1, Matrix.PosSemidef.one, by simp⟩
      have hmk : ∀ k : ℕ, ∃ (dOut : ℕ) (_ : AdaptiveStrategy dA (m * dE) k dOut), 0 < dOut := by
        intro k; induction k with
        | zero => exact ⟨1, AdaptiveStrategy.base 1 one_pos init1, one_pos⟩
        | succ k ihk =>
          obtain ⟨dPrev, Sprev, hpos⟩ := ihk
          let prep0 : QuantumChannel dPrev (1 * dA) :=
            { numKraus := dPrev
              kraus := fun j => Matrix.of fun i l => if i.1 = 0 ∧ l = j then 1 else 0
              tracePreserving := by
                ext a b
                simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
                rw [Finset.sum_eq_single a]
                · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (1 * dA))]
                  · by_cases h : a = b <;> simp [h, Ne.symm]
                  · intro i _ hi; have : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0); simp [this]
                  · intro h0; exact absurd (Finset.mem_univ _) h0
                · intro j _ hj; apply Finset.sum_eq_zero; intro i _; simp [Ne.symm hj]
                · intro h0; exact absurd (Finset.mem_univ _) h0 }
          have hdE_pos : 0 < dE := by
            by_contra h0; push Not at h0
            have hde0 : dE = 0 := Nat.le_zero.mp h0
            have h := congrFun (congrFun (hV₀ ⟨0, hm⟩) ⟨0, hdA⟩) ⟨0, hdA⟩
            simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
            have hsum0 : ∑ k : Fin dE, (V₀ ⟨0, hm⟩)ᴴ ⟨0, hdA⟩ k * V₀ ⟨0, hm⟩ k ⟨0, hdA⟩ = 0 := by
              apply Finset.sum_eq_zero; intro k; exact absurd (lt_of_lt_of_eq k.2 hde0) (Nat.not_lt_zero _)
            rw [hsum0] at h; exact zero_ne_one h
          exact ⟨1 * (m * dE), AdaptiveStrategy.step Sprev 1 one_pos prep0, by positivity⟩
      obtain ⟨dOut, S, _⟩ := hmk n
      exact ⟨helstromError (S.output N₀) (S.output N₁), dOut, S, rfl⟩
    apply le_csInf hne
    rintro _ ⟨dOut, S, rfl⟩
    obtain ⟨q, ρ, σ, hq_nonneg, hq_sum, hS0, hS1, hfid_lb⟩ := hmain s hs n dOut S
    -- Triangle inequality: `‖∑ q_ω (ρ_ω - σ_ω)‖₁ ≤ ∑ q_ω ‖ρ_ω - σ_ω‖₁`
    have htn_le : traceNorm ((S.output N₀).mat - (S.output N₁).mat) ≤
        ∑ ω : Fin (m ^ n), q ω * traceNorm ((ρ ω).mat - (σ ω).mat) := by
      rw [hS0, hS1, ← Finset.sum_sub_distrib]
      have hrew : ∑ ω : Fin (m ^ n), ((q ω : ℂ) • (ρ ω).mat - (q ω : ℂ) • (σ ω).mat) =
          ∑ ω : Fin (m ^ n), (q ω : ℂ) • ((ρ ω).mat - (σ ω).mat) :=
        Finset.sum_congr rfl fun ω _ => (smul_sub _ _ _).symm
      rw [hrew]
      calc traceNorm (∑ ω, (q ω : ℂ) • ((ρ ω).mat - (σ ω).mat))
          ≤ ∑ ω, traceNorm ((q ω : ℂ) • ((ρ ω).mat - (σ ω).mat)) := traceNorm_sum_le _ _
        _ = ∑ ω, q ω * traceNorm ((ρ ω).mat - (σ ω).mat) := by
            refine Finset.sum_congr rfl fun ω _ => by
              rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hq_nonneg ω)]
    have hhel_ge : ∑ ω : Fin (m ^ n), q ω * helstromError (ρ ω) (σ ω) ≤
        helstromError (S.output N₀) (S.output N₁) := by
      unfold helstromError
      simp_rw [traceDistance_eq_half_traceNorm]
      have h1 : ∑ ω : Fin (m ^ n), q ω * ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * traceNorm ((ρ ω).mat - (σ ω).mat))) =
          (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * ∑ ω : Fin (m ^ n), q ω * traceNorm ((ρ ω).mat - (σ ω).mat)) := by
        have hsum1 : ∑ ω : Fin (m ^ n), q ω * (1 - (1 / 2 : ℝ) * traceNorm ((ρ ω).mat - (σ ω).mat)) =
            1 - (1 / 2 : ℝ) * ∑ ω : Fin (m ^ n), q ω * traceNorm ((ρ ω).mat - (σ ω).mat) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hq_sum]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        calc ∑ ω, q ω * ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * traceNorm ((ρ ω).mat - (σ ω).mat)))
            = (1 / 2 : ℝ) * ∑ ω, q ω * (1 - (1 / 2 : ℝ) * traceNorm ((ρ ω).mat - (σ ω).mat)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
          _ = _ := by rw [hsum1]
      rw [h1]; linarith
    calc (1 / 4 : ℝ) * (flaggedMoment p H s) ^ n
        ≤ (1 / 4 : ℝ) * ∑ ω, q ω * (rootFidelity (ρ ω) (σ ω)) ^ s := by linarith
      _ ≤ (1 / 4 : ℝ) * ∑ ω, q ω * (rootFidelity (ρ ω) (σ ω)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hq_nonneg ω)) (by norm_num)
          have hle1 : rootFidelity (ρ ω) (σ ω) ≤ 1 := rootFidelity_le_one (ρ ω) (σ ω)
          by_cases hf0 : rootFidelity (ρ ω) (σ ω) = 0
          · rw [hf0, Real.zero_rpow (by linarith), zero_pow two_ne_zero]
          · rw [← Real.rpow_natCast _ 2]
            exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (rootFidelity_nonneg _ _) (Ne.symm hf0)) hle1 (by norm_cast)
      _ = ∑ ω, q ω * ((1 / 4 : ℝ) * (rootFidelity (ρ ω) (σ ω)) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ ∑ ω, q ω * helstromError (ρ ω) (σ ω) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            ((fuchs_van_de_graaf (ρ ω) (σ ω)).1.trans (fuchs_van_de_graaf (ρ ω) (σ ω)).2.1) (hq_nonneg ω)
      _ ≤ helstromError (S.output N₀) (S.output N₁) := hhel_ge
  refine ⟨hpe_lb, ?_⟩
  -- Deduce `upperAdapExponent N₀ N₁ ≤ negLogEReal (flaggedCStar p H)`
  by_cases hc0 : flaggedCStar p H = 0
  · rw [hc0, negLogEReal, if_pos le_rfl]; exact le_top
  · have hc_nonneg : 0 ≤ flaggedCStar p H :=
      (hcs_nonneg 2 le_rfl).trans (le_csSup ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (flaggedMoment_bounds hdA p hp hsum H hH_op s hs).2.1.trans (flaggedMoment_bounds hdA p hp hsum H hH_op s hs).2.2⟩ ⟨2, le_rfl, rfl⟩)
    have hc_pos : 0 < flaggedCStar p H := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
    -- For every `s ≥ 2` with `c_s > 0`, `upperAdapExponent ≤ -ln c_s`
    have hub_s : ∀ s : ℝ, 2 ≤ s → upperAdapExponent N₀ N₁ ≤ negLogEReal (flaggedMoment p H s) := by
      intro s hs
      by_cases hcs0 : flaggedMoment p H s = 0
      · rw [hcs0, negLogEReal, if_pos le_rfl]; exact le_top
      · have hcs_pos : 0 < flaggedMoment p H s := lt_of_le_of_ne (hcs_nonneg s hs) (Ne.symm hcs0)
        rw [negLogEReal, if_neg (not_le.mpr hcs_pos)]
        have hev : ∀ᶠ n : ℕ in Filter.atTop,
            negLogEReal (adaptiveError N₀ N₁ n) / (n : EReal) ≤
            (((Real.log 4 / (n : ℝ) + (-Real.log (flaggedMoment p H s))) : ℝ) : EReal) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have hlb_n := hpe_lb s hs n
          have hpos_lhs : 0 < (1 / 4 : ℝ) * (flaggedMoment p H s) ^ n := by positivity
          have hpos_err : 0 < adaptiveError N₀ N₁ n := lt_of_lt_of_le hpos_lhs hlb_n
          rw [negLogEReal, if_neg (not_le.mpr hpos_err)]
          have hlog_le : -Real.log (adaptiveError N₀ N₁ n) ≤ -Real.log ((1 / 4 : ℝ) * (flaggedMoment p H s) ^ n) :=
            neg_le_neg (Real.log_le_log hpos_lhs hlb_n)
          have hlog_eq : -Real.log ((1 / 4 : ℝ) * (flaggedMoment p H s) ^ n) / (n : ℝ) =
              Real.log 4 / (n : ℝ) + (-Real.log (flaggedMoment p H s)) := by
            rw [Real.log_mul (by norm_num) (pow_pos hcs_pos n).ne', Real.log_pow, one_div, Real.log_inv]
            field_simp [hn_pos.ne']; ring
          rw [show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div, EReal.coe_le_coe_iff, ← hlog_eq]
          exact div_le_div_of_nonneg_right hlog_le hn_pos.le
        have hlim : Filter.Tendsto (fun n : ℕ => (((Real.log 4 / (n : ℝ) + (-Real.log (flaggedMoment p H s))) : ℝ) : EReal))
            Filter.atTop (nhds (((-Real.log (flaggedMoment p H s) : ℝ) : EReal))) := by
          have hreal : Filter.Tendsto (fun n : ℕ => Real.log 4 / (n : ℝ) + (-Real.log (flaggedMoment p H s)))
              Filter.atTop (nhds (0 + (-Real.log (flaggedMoment p H s)))) :=
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
          rw [zero_add] at hreal
          exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
        have hls := Filter.limsup_le_limsup hev
        rwa [hlim.limsup_eq] at hls
    -- Since `c_⋆ = sup_{s ≥ 2} c_s > 0`, for every `ε ∈ (0, c_⋆)` there is `s ≥ 2` with `c_s > c_⋆ - ε`
    rw [negLogEReal, if_neg (not_le.mpr hc_pos)]
    by_cases htop : upperAdapExponent N₀ N₁ = ⊤
    · -- Contradiction: pick `s` with `c_s > 0`
      have hne_cstar : { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment p H s }.Nonempty := ⟨_, 2, le_rfl, rfl⟩
      obtain ⟨r, ⟨s, hs, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne_cstar (show (0 : ℝ) < flaggedCStar p H from hc_pos)
      have h1 := hub_s s hs
      rw [htop, negLogEReal, if_neg (not_le.mpr hr)] at h1
      exact absurd h1 (not_le.mpr (EReal.coe_lt_top _))
    · by_cases hbot : upperAdapExponent N₀ N₁ = ⊥
      · rw [hbot]; exact bot_le
      · set u := (upperAdapExponent N₀ N₁).toReal
        have hu_eq : upperAdapExponent N₀ N₁ = (u : EReal) := (EReal.coe_toReal htop hbot).symm
        rw [hu_eq, EReal.coe_le_coe_iff]
        by_contra hgt; push Not at hgt
        -- `u > -ln c_⋆`, so `e^{-u} < c_⋆`, hence `∃ s ≥ 2, e^{-u} < c_s`, giving `u ≤ -ln c_s < u`
        have hexp_lt : Real.exp (-u) < flaggedCStar p H := by
          have := Real.exp_lt_exp.mpr (show -u < Real.log (flaggedCStar p H) by linarith)
          rwa [Real.exp_log hc_pos] at this
        have hne_cstar : { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment p H s }.Nonempty := ⟨_, 2, le_rfl, rfl⟩
        obtain ⟨r, ⟨s, hs, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne_cstar hexp_lt
        have hcs_pos : 0 < flaggedMoment p H s := lt_trans (Real.exp_pos _) hr
        have h1 := hub_s s hs
        rw [hu_eq, negLogEReal, if_neg (not_le.mpr hcs_pos), EReal.coe_le_coe_iff] at h1
        have hlog := Real.log_lt_log (Real.exp_pos _) hr
        rw [Real.log_exp] at hlog
        linarith

/-- Helper: SVD-padding pure-pair realization of `Y = z • X` (`Tr X = 1`, `0 ≤ z ≤ 1`, `z * ‖X‖₁ ≤ 1`)
    on `Fin ((dA + 2) * dA)`, with exact inner product `⟨u|v⟩ = z`. -/
lemma svd_pad_realize {dA : ℕ} (hdA : 0 < dA) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (X : Matrix (Fin dA) (Fin dA) ℂ) (hX_tr : X.trace = 1) (hX_tn : z * traceNorm X ≤ 1) :
    ∃ (u v : Fin ((dA + 2) * dA) → ℂ),
      vecNormSq u = 1 ∧ vecNormSq v = 1 ∧
      vecInner u v = (z : ℂ) ∧
      partialTraceA (vecOuter v u) = (z : ℂ) • X := by
  obtain ⟨s, u_s, v_s, hs, hv_orth, _, hu_orth, _, hsvd, hsum_s⟩ := matrix_svd X
  have hrem_nonneg : 0 ≤ 1 - z * traceNorm X := by linarith
  let e0 : Fin dA := ⟨0, hdA⟩
  let u : Fin ((dA + 2) * dA) → ℂ := fun idx =>
    let p := finProdFinEquiv.symm idx
    if h : p.1.1 < dA then (Real.sqrt (z * s ⟨p.1.1, h⟩) : ℂ) * v_s ⟨p.1.1, h⟩ p.2
    else if p.1.1 = dA ∧ p.2 = e0 then (Real.sqrt (1 - z * traceNorm X) : ℂ) else 0
  let v : Fin ((dA + 2) * dA) → ℂ := fun idx =>
    let p := finProdFinEquiv.symm idx
    if h : p.1.1 < dA then (Real.sqrt (z * s ⟨p.1.1, h⟩) : ℂ) * u_s ⟨p.1.1, h⟩ p.2
    else if p.1.1 = dA + 1 ∧ p.2 = e0 then (Real.sqrt (1 - z * traceNorm X) : ℂ) else 0
  have hu : vecNormSq u = 1 := by
    unfold vecNormSq
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hsplit : ∑ r : Fin (dA + 2), ∑ a : Fin dA, ‖u (finProdFinEquiv (r, a))‖ ^ 2 =
        (∑ i : Fin dA, ∑ a : Fin dA, ‖u (finProdFinEquiv (⟨i.1, by omega⟩, a))‖ ^ 2) +
        (∑ a : Fin dA, ‖u (finProdFinEquiv (⟨dA, by omega⟩, a))‖ ^ 2) +
        (∑ a : Fin dA, ‖u (finProdFinEquiv (⟨dA + 1, by omega⟩, a))‖ ^ 2) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
    rw [hsplit]
    have h1 : ∑ i : Fin dA, ∑ a : Fin dA, ‖u (finProdFinEquiv (⟨i.1, by omega⟩, a))‖ ^ 2 = z * traceNorm X := by
      rw [hsum_s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcol : ∑ a : Fin dA, ‖v_s i a‖ ^ 2 = 1 := by
        have h := hv_orth i i; simp only [↓reduceIte, vecInner_self] at h; exact_mod_cast h
      have hterm : ∀ a : Fin dA, ‖u (finProdFinEquiv (⟨i.1, by omega⟩, a))‖ ^ 2 = (z * s i) * ‖v_s i a‖ ^ 2 := fun a => by
        simp only [u, Equiv.symm_apply_apply, i.2, ↓reduceDIte, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hz0 (hs i))]
      simp_rw [hterm, ← Finset.mul_sum, hcol, mul_one]
    have h2 : ∑ a : Fin dA, ‖u (finProdFinEquiv (⟨dA, by omega⟩, a))‖ ^ 2 = 1 - z * traceNorm X := by
      rw [Finset.sum_eq_single e0]
      · simp only [u, Equiv.symm_apply_apply, lt_irrefl, ↓reduceDIte, true_and, ↓reduceIte,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hrem_nonneg]
      · intro a _ ha; simp only [u, Equiv.symm_apply_apply, lt_irrefl, ↓reduceDIte, ha, and_false,
          ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h3 : ∑ a : Fin dA, ‖u (finProdFinEquiv (⟨dA + 1, by omega⟩, a))‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro a _
      simp only [u, Equiv.symm_apply_apply, show ¬ (dA + 1 < dA) by omega, ↓reduceDIte,
        show ¬ (dA + 1 = dA ∧ a = e0) by omega, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
    rw [h1, h2, h3]; ring
  have hv : vecNormSq v = 1 := by
    unfold vecNormSq
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hsplit : ∑ r : Fin (dA + 2), ∑ a : Fin dA, ‖v (finProdFinEquiv (r, a))‖ ^ 2 =
        (∑ i : Fin dA, ∑ a : Fin dA, ‖v (finProdFinEquiv (⟨i.1, by omega⟩, a))‖ ^ 2) +
        (∑ a : Fin dA, ‖v (finProdFinEquiv (⟨dA, by omega⟩, a))‖ ^ 2) +
        (∑ a : Fin dA, ‖v (finProdFinEquiv (⟨dA + 1, by omega⟩, a))‖ ^ 2) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
    rw [hsplit]
    have h1 : ∑ i : Fin dA, ∑ a : Fin dA, ‖v (finProdFinEquiv (⟨i.1, by omega⟩, a))‖ ^ 2 = z * traceNorm X := by
      rw [hsum_s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hsi : s i = 0
      · have h0 : ∀ a : Fin dA, ‖v (finProdFinEquiv (⟨i.1, by omega⟩, a))‖ ^ 2 = 0 := fun a => by
          simp only [v, Equiv.symm_apply_apply, i.2, ↓reduceDIte, hsi, mul_zero, Real.sqrt_zero,
            Complex.ofReal_zero, zero_mul, norm_zero, zero_pow two_ne_zero]
        simp_rw [h0, Finset.sum_const_zero, hsi, mul_zero]
      · have hsi_pos : 0 < s i := lt_of_le_of_ne (hs i) (Ne.symm hsi)
        have hcol : ∑ a : Fin dA, ‖u_s i a‖ ^ 2 = 1 := by
          have h := hu_orth i i hsi_pos hsi_pos; simp only [↓reduceIte, vecInner_self] at h; exact_mod_cast h
        have hterm : ∀ a : Fin dA, ‖v (finProdFinEquiv (⟨i.1, by omega⟩, a))‖ ^ 2 = (z * s i) * ‖u_s i a‖ ^ 2 := fun a => by
          simp only [v, Equiv.symm_apply_apply, i.2, ↓reduceDIte, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hz0 (hs i))]
        simp_rw [hterm, ← Finset.mul_sum, hcol, mul_one]
    have h2 : ∑ a : Fin dA, ‖v (finProdFinEquiv (⟨dA, by omega⟩, a))‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro a _
      simp only [v, Equiv.symm_apply_apply, lt_irrefl, ↓reduceDIte,
        show ¬ (dA = dA + 1 ∧ a = e0) by omega, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
    have h3 : ∑ a : Fin dA, ‖v (finProdFinEquiv (⟨dA + 1, by omega⟩, a))‖ ^ 2 = 1 - z * traceNorm X := by
      rw [Finset.sum_eq_single e0]
      · simp only [v, Equiv.symm_apply_apply, show ¬ (dA + 1 < dA) by omega, ↓reduceDIte,
          true_and, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hrem_nonneg]
      · intro a _ ha; simp only [v, Equiv.symm_apply_apply, show ¬ (dA + 1 < dA) by omega, ↓reduceDIte,
          ha, and_false, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, h3]; ring
  have hpt : partialTraceA (vecOuter v u) = (z : ℂ) • X := by
    ext a b
    conv_rhs => rw [Matrix.smul_apply, smul_eq_mul]; arg 2; rw [hsvd]
    simp only [partialTraceA, vecOuter, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast1 : v ⟨dA * dA + a.1, by nlinarith [a.2]⟩ * star (u ⟨dA * dA + b.1, by nlinarith [b.2]⟩) = 0 := by
      rw [finProdFinEquiv_eq_mk (⟨dA, by omega⟩ : Fin (dA + 2)) a,
          finProdFinEquiv_eq_mk (⟨dA, by omega⟩ : Fin (dA + 2)) b]
      simp only [v, Equiv.symm_apply_apply, lt_irrefl, ↓reduceDIte,
        show ¬ (dA = dA + 1 ∧ a = e0) by omega, ↓reduceIte, zero_mul]
    have hlast2 : v ⟨(dA + 1) * dA + a.1, by nlinarith [a.2]⟩ * star (u ⟨(dA + 1) * dA + b.1, by nlinarith [b.2]⟩) = 0 := by
      rw [finProdFinEquiv_eq_mk (⟨dA + 1, by omega⟩ : Fin (dA + 2)) a,
          finProdFinEquiv_eq_mk (⟨dA + 1, by omega⟩ : Fin (dA + 2)) b]
      simp only [u, Equiv.symm_apply_apply, show ¬ (dA + 1 < dA) by omega, ↓reduceDIte,
        show ¬ (dA + 1 = dA ∧ b = e0) by omega, ↓reduceIte, star_zero, mul_zero]
    change (∑ i : Fin dA, v ⟨i.1 * dA + a.1, by nlinarith [i.2, a.2]⟩ * star (u ⟨i.1 * dA + b.1, by nlinarith [i.2, b.2]⟩)) +
      v ⟨dA * dA + a.1, by nlinarith [a.2]⟩ * star (u ⟨dA * dA + b.1, by nlinarith [b.2]⟩) +
      v ⟨(dA + 1) * dA + a.1, by nlinarith [a.2]⟩ * star (u ⟨(dA + 1) * dA + b.1, by nlinarith [b.2]⟩) = _
    rw [hlast1, hlast2, add_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [finProdFinEquiv_eq_mk (⟨i.1, by omega⟩ : Fin (dA + 2)) a,
        finProdFinEquiv_eq_mk (⟨i.1, by omega⟩ : Fin (dA + 2)) b]
    simp only [v, u, Equiv.symm_apply_apply, i.2, ↓reduceDIte, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq : (Real.sqrt (z * s i) : ℂ) * (Real.sqrt (z * s i) : ℂ) = ((z * s i : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hz0 (hs i))]
    have hcomm : (Real.sqrt (z * s i) : ℂ) * u_s i a * ((Real.sqrt (z * s i) : ℂ) * (starRingEnd ℂ) (v_s i b)) =
        ((Real.sqrt (z * s i) : ℂ) * (Real.sqrt (z * s i) : ℂ)) * (u_s i a * (starRingEnd ℂ) (v_s i b)) := by ring
    rw [hcomm, hsq]; simp only [Complex.ofReal_mul]; ring
  have hinner : vecInner u v = (z : ℂ) := by
    rw [← partialTraceA_vecOuter_trace v u, hpt, Matrix.trace_smul, hX_tr, smul_eq_mul, mul_one]
  exact ⟨u, v, hu, hv, hinner, hpt⟩

set_option maxHeartbeats 800000 in
/-- **Theorem 2(a) Achievability**: `negLogEReal c_⋆ ≤ lowerAdapExponent N₀ N₁`. -/
theorem flaggedIsometry_adaptive_achievability {m dA dE : ℕ} (hdA : 0 < dA) (hm : 0 < m)
    (p : Fin m → ℝ) (hp : ∀ j, 0 < p j) (hsum : ∑ j : Fin m, p j = 1)
    (V₀ V₁ : Fin m → Matrix (Fin dE) (Fin dA) ℂ)
    (hV₀ : ∀ j, (V₀ j)ᴴ * V₀ j = 1) (hV₁ : ∀ j, (V₁ j)ᴴ * V₁ j = 1) :
    let N₀ := flaggedIsometryChannel p (fun j => (hp j).le) hsum V₀ hV₀
    let N₁ := flaggedIsometryChannel p (fun j => (hp j).le) hsum V₁ hV₁
    let H : Fin m → Matrix (Fin dA) (Fin dA) ℂ := fun j => (V₀ j)ᴴ * V₁ j
    negLogEReal (flaggedCStar p H) ≤ lowerAdapExponent N₀ N₁ := by
  intro N₀ N₁ H
  have hdE : 0 < dE := by
    by_contra h0; push Not at h0
    have hde0 : dE = 0 := Nat.le_zero.mp h0
    have h := congrFun (congrFun (hV₀ ⟨0, hm⟩) ⟨0, hdA⟩) ⟨0, hdA⟩
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have hsum0 : ∑ k : Fin dE, (V₀ ⟨0, hm⟩)ᴴ ⟨0, hdA⟩ k * V₀ ⟨0, hm⟩ k ⟨0, hdA⟩ = 0 := by
      apply Finset.sum_eq_zero; intro k; exact absurd (lt_of_lt_of_eq k.2 hde0) (Nat.not_lt_zero _)
    rw [hsum0] at h; exact zero_ne_one h
  have hH_op : ∀ j, opNorm (H j) ≤ 1 := fun j => by
    rw [opNorm_le_iff zero_le_one]
    intro x; rw [one_pow, one_mul]
    have hV1x : vecNormSq ((V₁ j).mulVec x) = vecNormSq x := by
      have h : (vecNormSq ((V₁ j).mulVec x) : ℂ) = (vecNormSq x : ℂ) := by
        rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hV₁ j, Matrix.one_mulVec]
      exact_mod_cast h
    have hV0_op : opNorm (V₀ j)ᴴ ≤ 1 := by
      rw [opNorm_conjTranspose, opNorm_le_iff zero_le_one]
      intro y; rw [one_pow, one_mul]
      have h : (vecNormSq ((V₀ j).mulVec y) : ℂ) = (vecNormSq y : ℂ) := by
        rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hV₀ j, Matrix.one_mulVec]
      exact (by exact_mod_cast h : vecNormSq ((V₀ j).mulVec y) = vecNormSq y).le
    calc vecNormSq ((H j).mulVec x) = vecNormSq ((V₀ j)ᴴ.mulVec ((V₁ j).mulVec x)) := by
          dsimp [H]; rw [Matrix.mulVec_mulVec]
      _ ≤ opNorm (V₀ j)ᴴ ^ 2 * vecNormSq ((V₁ j).mulVec x) := vecNormSq_mulVec_le_opNorm _ _
      _ ≤ 1 ^ 2 * vecNormSq x := by rw [hV1x]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opNorm_nonneg _) hV0_op 2) (vecNormSq_nonneg x)
      _ = vecNormSq x := by ring
  have hadap_nonneg : ∀ n : ℕ, 0 ≤ adaptiveError N₀ N₁ n := fun n =>
    Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ helstromError_nonneg _ _
  -- Step 1: For every `ε > 0`, `∃ L ≥ 0` such that `∀ δ > 0, ∃ C > 0, ∀ n, adaptiveError ≤ C * ((c_⋆ + ε) * exp((δ/2)L^2))^n`
  have hach_eps : ∀ (ε : ℝ), 0 < ε →
      ∃ (L : ℝ), 0 ≤ L ∧ ∀ (δ : ℝ), 0 < δ → ∃ (C : ℝ), 0 < C ∧
        ∀ n : ℕ, adaptiveError N₀ N₁ n ≤ C * ((flaggedCStar p H + ε) * Real.exp ((δ / 2) * L ^ 2)) ^ n := by
    intro ε hε
    let X₀ : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) • 1
    have hX₀_tr : X₀.trace = 1 := by
      simp [X₀, Matrix.trace_smul, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdA)]
    have hX₀_tn : traceNorm X₀ = 1 := by
      rw [traceNorm_posSemidef (Matrix.PosSemidef.smul Matrix.PosSemidef.one (by positivity)),
        hX₀_tr, Complex.one_re]
    -- Choose `S ≥ 2` so that `∑ p_j r_j(X₀)^S ≤ c_⋆ + ε`
    have hS_exists : ∃ S : ℝ, 2 ≤ S ∧ ∑ j : Fin m, p j * (flaggedR (H j) X₀) ^ S ≤ flaggedCStar p H + ε := by
      classical
      have hbdd_cstar : BddAbove { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment p H s } := by
        refine ⟨1, ?_⟩; rintro _ ⟨s, hs, rfl⟩
        exact (flaggedMoment_bounds hdA p hp hsum H hH_op s hs).2.1.trans
          (flaggedMoment_bounds hdA p hp hsum H hH_op s hs).2.2
      have hsc_le : scalarPhaseWeight p H ≤ flaggedCStar p H :=
        (flaggedMoment_bounds hdA p hp hsum H hH_op 2 le_rfl).1.trans
          (le_csSup hbdd_cstar ⟨2, le_rfl, rfl⟩)
      have hlim : Filter.Tendsto
          (fun n : ℕ => ∑ j : Fin m, if IsScalarPhase (H j) then 0 else p j * (flaggedR (H j) X₀) ^ n)
          Filter.atTop (nhds 0) := by
        have h0 : (0 : ℝ) = ∑ _j : Fin m, (0 : ℝ) := by simp
        conv_rhs => rw [h0]
        refine tendsto_finset_sum' _ _ _ fun j _ => ?_
        split_ifs with hj
        · exact tendsto_const_nhds (x := (0 : ℝ))
        · have hlt : flaggedR (H j) X₀ < 1 :=
            lt_of_le_of_ne (flaggedR_maximallyMixed_le_one hdA (H j) (hH_op j)).1
              (fun heq => hj ((flaggedR_maximallyMixed_le_one hdA (H j) (hH_op j)).2.mp heq))
          simpa [flaggedR] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).const_mul (p j)
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨N, hN⟩ := hlim ε hε
      let S_nat := max 2 N
      refine ⟨(S_nat : ℝ), by exact_mod_cast le_max_left 2 N, ?_⟩
      have hsplit : ∑ j : Fin m, p j * (flaggedR (H j) X₀) ^ (S_nat : ℝ) =
          scalarPhaseWeight p H +
          ∑ j : Fin m, if IsScalarPhase (H j) then 0 else p j * (flaggedR (H j) X₀) ^ S_nat := by
        unfold scalarPhaseWeight
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rw [(flaggedR_maximallyMixed_le_one hdA (H j) (hH_op j)).2.mpr hj, Real.one_rpow, mul_one, add_zero]
        · rw [zero_add, Real.rpow_natCast]
      rw [hsplit]
      have hN_bound := hN S_nat (le_max_right 2 N)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (hp j).le (pow_nonneg (norm_nonneg _) _))] at hN_bound
      linarith
    obtain ⟨S, hS2, hX₀_S⟩ := hS_exists
    -- Compact cover of `[2, S]` by finitely many `X ∈ L_fin` with `∑ p_j r_j(X)^s ≤ c_⋆ + ε`
    have hcover : ∃ (L_fin : Finset (Matrix (Fin dA) (Fin dA) ℂ)),
        X₀ ∈ L_fin ∧ (∀ X ∈ L_fin, X.trace = 1) ∧
        ∀ s ∈ Set.Icc (2 : ℝ) S, ∃ X ∈ L_fin, ∑ j : Fin m, p j * (flaggedR (H j) X) ^ s ≤ flaggedCStar p H + ε := by
      have hopen : ∀ s ∈ Set.Icc (2 : ℝ) S,
          ∃ (X : Matrix (Fin dA) (Fin dA) ℂ) (U : Set ℝ),
            X.trace = 1 ∧ IsOpen U ∧ s ∈ U ∧
            ∀ t ∈ U, 0 < t → ∑ j : Fin m, p j * (flaggedR (H j) X) ^ t < flaggedCStar p H + ε := by
        intro s hs
        obtain ⟨Xs, hXs_tr, hXs_eq⟩ := exists_min_flaggedMoment hdA p hp H s hs.1
        have hbdd_cstar' : BddAbove { v : ℝ | ∃ s' : ℝ, 2 ≤ s' ∧ v = flaggedMoment p H s' } := by
          refine ⟨1, ?_⟩; rintro _ ⟨s', hs', rfl⟩
          exact (flaggedMoment_bounds hdA p hp hsum H hH_op s' hs').2.1.trans
            (flaggedMoment_bounds hdA p hp hsum H hH_op s' hs').2.2
        have hcs_le : flaggedMoment p H s ≤ flaggedCStar p H :=
          le_csSup hbdd_cstar' ⟨s, hs.1, rfl⟩
        let g : ℝ → ℝ := fun t => ∑ j : Fin m, p j * (flaggedR (H j) Xs) ^ t
        have hg_cont : ContinuousOn g (Set.Ioi 0) := by
          refine continuousOn_finset_sum' _ _ _ fun j _ => continuousOn_const.mul ?_
          by_cases hr0 : flaggedR (H j) Xs = 0
          · have : Set.EqOn (fun t : ℝ => (flaggedR (H j) Xs) ^ t) (fun _ => 0) (Set.Ioi 0) := fun t ht => by
              dsimp only; rw [hr0, Real.zero_rpow (ne_of_gt ht)]
            exact continuousOn_const.congr this
          · exact (continuous_const.rpow continuous_id (fun _ => Or.inl hr0)).continuousOn
        have hgs : g s < flaggedCStar p H + ε := by
          change ∑ j : Fin m, p j * (flaggedR (H j) Xs) ^ s < flaggedCStar p H + ε; linarith
        have hopen_set : IsOpen (Set.Ioi (0 : ℝ) ∩ g ⁻¹' Set.Iio (flaggedCStar p H + ε)) :=
          hg_cont.isOpen_inter_preimage isOpen_Ioi isOpen_Iio
        exact ⟨Xs, Set.Ioi 0 ∩ g ⁻¹' Set.Iio (flaggedCStar p H + ε), hXs_tr, hopen_set,
          ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hs.1, hgs⟩, fun t ht _ => ht.2⟩
      choose X_of U_of hX_tr hU_open hsU hU_lt using hopen
      have hsub : Set.Icc (2 : ℝ) S ⊆ ⋃ s : {s // s ∈ Set.Icc (2 : ℝ) S}, U_of s.1 s.2 := fun s hs =>
        Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hsU s hs⟩
      obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun s : {s // s ∈ Set.Icc (2 : ℝ) S} => U_of s.1 s.2)
        (fun s => hU_open s.1 s.2) hsub
      classical
      refine ⟨insert X₀ (F.image fun s => X_of s.1 s.2), Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hX'
        · exact hX₀_tr
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hX'; exact hX_tr s.1 s.2
      · intro s hs
        obtain ⟨t, htF, hst⟩ := Set.mem_iUnion₂.mp (hF hs)
        exact ⟨X_of t.1 t.2, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ htF),
          (hU_lt t.1 t.2 s hst (by linarith [hs.1])).le⟩
    obtain ⟨L_fin, hX₀_mem, hL_tr, hL_cov⟩ := hcover
    -- Define `M = max_{X ∈ L_fin} ‖X‖₁ ≥ 1` and `L = max_{X ∈ L_fin, j} |ln r_j(X)| ≥ 0`
    obtain ⟨M, hM1, hM_ge⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ X ∈ L_fin, traceNorm X ≤ M := by
      refine ⟨∑ X ∈ L_fin, traceNorm X, ?_, fun X hX =>
        Finset.single_le_sum (fun Y _ => traceNorm_nonneg Y) hX⟩
      calc (1 : ℝ) = traceNorm X₀ := hX₀_tn.symm
        _ ≤ ∑ X ∈ L_fin, traceNorm X := Finset.single_le_sum (fun Y _ => traceNorm_nonneg Y) hX₀_mem
    obtain ⟨L, hL_nonneg, hL_ge⟩ : ∃ L : ℝ, 0 ≤ L ∧
        ∀ X ∈ L_fin, ∀ j : Fin m, 0 < flaggedR (H j) X → |Real.log (flaggedR (H j) X)| ≤ L := by
      let gL : Matrix (Fin dA) (Fin dA) ℂ → ℝ := fun X =>
        ∑ j : Fin m, if 0 < flaggedR (H j) X then |Real.log (flaggedR (H j) X)| else 0
      have hgL_nn : ∀ X, 0 ≤ gL X := fun X => Finset.sum_nonneg fun j _ => by
        split_ifs <;> [exact abs_nonneg _; exact le_rfl]
      refine ⟨∑ X ∈ L_fin, gL X, Finset.sum_nonneg fun X _ => hgL_nn X, fun X hX j hr => ?_⟩
      have h1 : |Real.log (flaggedR (H j) X)| ≤ gL X := by
        have := Finset.single_le_sum (s := Finset.univ)
          (f := fun k : Fin m => if 0 < flaggedR (H k) X then |Real.log (flaggedR (H k) X)| else 0)
          (fun k _ => by split_ifs <;> [exact abs_nonneg _; exact le_rfl]) (Finset.mem_univ j)
        simpa [hr] using this
      exact h1.trans (Finset.single_le_sum (fun Y _ => hgL_nn Y) hX)
    refine ⟨L, hL_nonneg, fun δ hδ => ?_⟩
    -- Policy: for any `z ∈ (0, 1]`, choose `X ∈ L_fin` with `z * ‖X‖₁ ≤ 1` and `∑ p_j r_j(X)^{a(ln z)} ≤ c_⋆ + ε`
    have hpolicy : ∀ z : ℝ, 0 < z → z ≤ 1 →
        ∃ X ∈ L_fin, z * traceNorm X ≤ 1 ∧
          ∑ j : Fin m, p j * (flaggedR (H j) X) ^ (smoothSlopeA S M δ (Real.log z)) ≤ flaggedCStar p H + ε := by
      intro z hz0 hz1
      by_cases hbig : -Real.log M ≤ Real.log z
      · refine ⟨X₀, hX₀_mem, by rw [hX₀_tn, mul_one]; exact hz1, ?_⟩
        have ha : smoothSlopeA S M δ (Real.log z) = S := by unfold smoothSlopeA; dsimp only; rw [if_pos hbig]
        rw [ha]; exact hX₀_S
      · push Not at hbig
        have hzM : z * M ≤ 1 := by
          have h1 : Real.log z < Real.log M⁻¹ := by rwa [Real.log_inv]
          have h2 : z < M⁻¹ := (Real.log_lt_log_iff hz0 (inv_pos.mpr (by linarith))).mp h1
          have h3 := mul_le_mul_of_nonneg_right h2.le (by linarith : 0 ≤ M)
          rwa [inv_mul_cancel₀ (by linarith : M ≠ 0)] at h3
        have ha_mem : smoothSlopeA S M δ (Real.log z) ∈ Set.Icc (2 : ℝ) S := smoothSlopeA_bounds hS2 hδ (Real.log z)
        obtain ⟨X, hX_mem, hX_val⟩ := hL_cov _ ha_mem
        refine ⟨X, hX_mem, ?_, hX_val⟩
        calc z * traceNorm X ≤ z * M := mul_le_mul_of_nonneg_left (hM_ge X hX_mem) hz0.le
          _ ≤ 1 := hzM
    -- Construct `n`-use adaptive strategies by induction on `n` with block-diagonal pure-state outputs
    -- `d_step n`: `d_step 0 = 1`, `d_step (n + 1) = (dA + 2) * dE`
    let dStep : ℕ → ℕ := fun n => if n = 0 then 1 else (dA + 2) * dE
    have hdStep_pos : ∀ n, 0 < dStep n := fun n => by dsimp [dStep]; split_ifs <;> positivity
    let γ : ℝ := (flaggedCStar p H + ε) * Real.exp ((δ / 2) * L ^ 2)
    have hbuild : ∀ n : ℕ, ∃ (dOut : ℕ) (S_strat : AdaptiveStrategy dA (m * dE) n dOut)
        (eOut : Fin (m ^ n * dStep n) ≃ Fin dOut)
        (q : Fin (m ^ n) → ℝ) (u v : Fin (m ^ n) → (Fin (dStep n) → ℂ)),
        (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (∀ ω, vecNormSq (u ω) = 1) ∧ (∀ ω, vecNormSq (v ω) = 1) ∧
        Matrix.submatrix (S_strat.output N₀).mat eOut eOut =
          blockDiagMat (fun ω => (q ω : ℂ) • vecOuter (u ω) (u ω)) ∧
        Matrix.submatrix (S_strat.output N₁).mat eOut eOut =
          blockDiagMat (fun ω => (q ω : ℂ) • vecOuter (v ω) (v ω)) ∧
        ∑ ω : Fin (m ^ n), q ω * smoothPotential S M δ ‖vecInner (u ω) (v ω)‖ ≤ γ ^ n := by
      intro n
      induction n with
      | zero =>
        let init1 : DensityMatrix 1 := ⟨1, Matrix.PosSemidef.one, by simp⟩
        have hdim : m ^ 0 * dStep 0 = 1 := by simp [dStep]
        let e0 : Fin (m ^ 0 * dStep 0) ≃ Fin 1 := finCongr hdim
        refine ⟨1, AdaptiveStrategy.base 1 one_pos init1, e0, fun _ => 1, fun _ _ => 1, fun _ _ => 1,
          fun _ => zero_le_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_nsmul]
        · intro _; simp [vecNormSq, dStep, Finset.sum_const]
        · intro _; simp [vecNormSq, dStep, Finset.sum_const]
        · ext x y
          have hx : x = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp (hdim ▸ x.2))
          have hy : y = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp (hdim ▸ y.2))
          subst hx hy
          have h00 : finProdFinEquiv.symm (⟨0, by omega⟩ : Fin (m ^ 0 * dStep 0)) =
              (⟨0, by simp⟩, ⟨0, by simp [dStep]⟩) := by
            apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext (by simp [finProdFinEquiv])
          rw [Matrix.submatrix_apply, blockDiagMat, Matrix.of_apply, h00]
          simp [AdaptiveStrategy.output, init1, vecOuter, Matrix.one_apply_eq]
        · ext x y
          have hx : x = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp (hdim ▸ x.2))
          have hy : y = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp (hdim ▸ y.2))
          subst hx hy
          have h00 : finProdFinEquiv.symm (⟨0, by omega⟩ : Fin (m ^ 0 * dStep 0)) =
              (⟨0, by simp⟩, ⟨0, by simp [dStep]⟩) := by
            apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext (by simp [finProdFinEquiv])
          rw [Matrix.submatrix_apply, blockDiagMat, Matrix.of_apply, h00]
          simp [AdaptiveStrategy.output, init1, vecOuter, Matrix.one_apply_eq]
        · rw [pow_zero, Finset.sum_eq_single ⟨0, by simp⟩]
          · have hinner : ‖vecInner (fun _ : Fin (dStep 0) => (1 : ℂ)) (fun _ => 1)‖ = 1 := by
              have h1 : vecInner (fun _ : Fin (dStep 0) => (1 : ℂ)) (fun _ => 1) = 1 := by
                unfold vecInner; simp only [star_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
                simp [dStep]
              rw [h1, norm_one]
            rw [hinner, one_mul, smoothPotential_one hM1]
            simp
          · intro ω _ hω; exfalso; apply hω; apply Fin.ext; exact Nat.lt_one_iff.mp (by simpa using ω.2)
          · intro h0; exact absurd (Finset.mem_univ _) h0
      | succ n ih =>
        obtain ⟨dPrev, Sprev, ePrev, q, u, v, hq_nonneg, hq_sum, hu, hv, hS0, hS1, hpot⟩ := ih
        have hγ_nn : 0 ≤ γ := by
          dsimp [γ]
          have hc_nn : 0 ≤ flaggedCStar p H := by
            have hbdd_c : BddAbove { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment p H s } := by
              refine ⟨1, ?_⟩; rintro _ ⟨s, hs, rfl⟩
              exact (flaggedMoment_bounds hdA p hp hsum H hH_op s hs).2.1.trans
                (flaggedMoment_bounds hdA p hp hsum H hH_op s hs).2.2
            have hc2_nn : 0 ≤ flaggedMoment p H 2 := by
              unfold flaggedMoment
              exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun j _ =>
                mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
            exact hc2_nn.trans (le_csSup hbdd_c ⟨2, le_rfl, rfl⟩)
          exact mul_nonneg (by linarith) (Real.exp_pos _).le
        -- For each `ω : Fin (m ^ n)`, choose `(u' ω, v' ω)` in `Fin ((dA + 2) * dA)` and a CPTP channel `Φ ω : dStep n → (dA + 2) * dA`
        have hstep_ω : ∀ ω : Fin (m ^ n),
            ∃ (Φ : QuantumChannel (dStep n) ((dA + 2) * dA))
              (u' v' : Fin ((dA + 2) * dA) → ℂ)
              (hu' : vecNormSq u' = 1) (hv' : vecNormSq v' = 1),
              applyDensity Φ (pureState (u ω) (hu ω)) = pureState u' hu' ∧
              applyDensity Φ (pureState (v ω) (hv ω)) = pureState v' hv' ∧
              (∀ j : Fin m,
                let u_j : Fin ((dA + 2) * dE) → ℂ := (kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₀ j)).mulVec u'
                let v_j : Fin ((dA + 2) * dE) → ℂ := (kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₁ j)).mulVec v'
                vecNormSq u_j = 1 ∧ vecNormSq v_j = 1) ∧
              ∑ j : Fin m, p j * smoothPotential S M δ
                ‖vecInner ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₀ j)).mulVec u')
                          ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₁ j)).mulVec v')‖ ≤
                γ * smoothPotential S M δ ‖vecInner (u ω) (v ω)‖ := by
          intro ω
          let z := ‖vecInner (u ω) (v ω)‖
          have hz_le1 : z ≤ 1 := by
            have hcs := vecInner_cauchy_schwarz (u ω) (v ω)
            rw [hu ω, hv ω, mul_one] at hcs
            nlinarith [norm_nonneg (vecInner (u ω) (v ω))]
          -- Helper: inner product after `I ⊗ V_{b,j}` equals `Tr(H j * partialTraceA (vecOuter v' u'))`
          have hvec_iso : ∀ (V : Matrix (Fin dE) (Fin dA) ℂ) (hV : Vᴴ * V = 1) (w : Fin ((dA + 2) * dA) → ℂ),
              vecNormSq w = 1 → vecNormSq ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) V).mulVec w) = 1 := by
            intro V hV w hw
            have h : (vecNormSq ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) V).mulVec w) : ℂ) = 1 := by
              rw [← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, kronMat_conjTranspose,
                Matrix.conjTranspose_one, kronMat_mul, Matrix.one_mul, hV, kronMat_one, Matrix.one_mulVec,
                vecInner_self, hw, Complex.ofReal_one]
            exact_mod_cast h
          have hinner_branch : ∀ (u' v' : Fin ((dA + 2) * dA) → ℂ) (j : Fin m),
              vecInner ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₀ j)).mulVec u')
                       ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₁ j)).mulVec v') =
              (H j * partialTraceA (vecOuter v' u')).trace := by
            intro u' v' j
            rw [vecInner_mulVec_left, Matrix.mulVec_mulVec, kronMat_conjTranspose, Matrix.conjTranspose_one,
              kronMat_mul, Matrix.one_mul]
            simp only [vecInner, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
              partialTraceA, vecOuter, Matrix.of_apply, H]
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
            have hlhs : ∑ r : Fin (dA + 2), ∑ a₁ : Fin dA,
                star (u' (finProdFinEquiv (r, a₁))) *
                  ∑ x : Fin ((dA + 2) * dA), kronMat 1 ((V₀ j)ᴴ * V₁ j) (finProdFinEquiv (r, a₁)) x * v' x =
                ∑ r : Fin (dA + 2), ∑ a₁ : Fin dA, ∑ a₂ : Fin dA,
                  star (u' (finProdFinEquiv (r, a₁))) * (((V₀ j)ᴴ * V₁ j) a₁ a₂ * v' (finProdFinEquiv (r, a₂))) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a₁ _ => ?_
              rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r]
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => by
                  rw [kronMat_finProd, Matrix.one_apply_eq, one_mul]
              · intro r' _ hr'; apply Finset.sum_eq_zero; intro a₂ _
                rw [kronMat_finProd, Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            rw [hlhs]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun r _ => ?_
            rw [Matrix.mul_apply, finProdFinEquiv_eq_mk r a₂, finProdFinEquiv_eq_mk r a₁]; ring
          -- Pick `X`: if `z = 0`, pick `X₀` (trivial); if `z > 0`, use `hpolicy z`!
          by_cases hz0 : z = 0
          · obtain ⟨u', v', hu', hv', hinner', hpt'⟩ := svd_pad_realize hdA 0 le_rfl zero_le_one X₀ hX₀_tr (by simp)
            have huv0 : vecInner (u ω) (v ω) = 0 := norm_eq_zero.mp hz0
            have hinner_eq : vecInner (u ω) (v ω) = vecInner u' v' := by rw [huv0, hinner']; simp
            obtain ⟨Φ, hΦu, hΦv⟩ := exists_twoPureStateChannel (by positivity) (u ω) (v ω) u' v' (hu ω) (hv ω) hu' hv' hinner_eq
            refine ⟨Φ, u', v', hu', hv', hΦu, hΦv,
              fun j => ⟨hvec_iso (V₀ j) (hV₀ j) u' hu', hvec_iso (V₁ j) (hV₁ j) v' hv'⟩, ?_⟩
            have hzero_pot : ∀ j, smoothPotential S M δ
                ‖vecInner ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₀ j)).mulVec u')
                          ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₁ j)).mulVec v')‖ = 0 := fun j => by
              rw [hinner_branch, hpt', Complex.ofReal_zero, zero_smul, Matrix.mul_zero, Matrix.trace_zero, norm_zero]
              unfold smoothPotential; rw [if_pos le_rfl]
            simp_rw [hzero_pot, mul_zero, Finset.sum_const_zero]
            exact mul_nonneg hγ_nn (smoothPotential_nonneg _ _ _ _)
          · have hz_pos : 0 < z := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
            obtain ⟨X, hX_mem, hX_tn, hX_mom⟩ := hpolicy z hz_pos hz_le1
            obtain ⟨u', v', hu', hv', hinner', hpt'⟩ := svd_pad_realize hdA z hz_pos.le hz_le1 X (hL_tr X hX_mem) hX_tn
            -- Adjust phase of `v'` by `φ = vecInner (u ω) (v ω) / z` (`‖φ‖ = 1`) so `vecInner u' (φ • v') = vecInner (u ω) (v ω)`
            let φ : ℂ := vecInner (u ω) (v ω) / (z : ℂ)
            have hφ_norm : ‖φ‖ = 1 := by
              simp only [φ, norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
              exact div_self hz_pos.ne'
            let v'' : Fin ((dA + 2) * dA) → ℂ := φ • v'
            have hv'' : vecNormSq v'' = 1 := by
              simp only [vecNormSq, v'', Pi.smul_apply, smul_eq_mul, norm_mul, hφ_norm, one_mul]; exact hv'
            have hinner_eq : vecInner (u ω) (v ω) = vecInner u' v'' := by
              rw [vecInner_smul_right, hinner', div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz_pos.ne')]
            obtain ⟨Φ, hΦu, hΦv⟩ := exists_twoPureStateChannel (by positivity) (u ω) (v ω) u' v'' (hu ω) (hv ω) hu' hv'' hinner_eq
            refine ⟨Φ, u', v'', hu', hv'', hΦu, hΦv,
              fun j => ⟨hvec_iso (V₀ j) (hV₀ j) u' hu', hvec_iso (V₁ j) (hV₁ j) v'' hv''⟩, ?_⟩
            have hnorm_j : ∀ j : Fin m,
                ‖vecInner ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₀ j)).mulVec u')
                          ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₁ j)).mulVec v'')‖ =
                z * flaggedR (H j) X := fun j => by
              rw [hinner_branch]
              have hpt'' : partialTraceA (vecOuter v'' u') = (φ * (z : ℂ)) • X := by
                have h1 : vecOuter v'' u' = φ • vecOuter v' u' := by ext a b; simp [vecOuter, v'', mul_assoc]
                rw [h1, partialTraceA_smul, hpt', smul_smul]
              rw [hpt'', Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_mul,
                hφ_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]; rfl
            simp_rw [hnorm_j]
            calc ∑ j : Fin m, p j * smoothPotential S M δ (z * flaggedR (H j) X)
                ≤ ∑ j : Fin m, p j * (smoothPotential S M δ z *
                    (flaggedR (H j) X) ^ (smoothSlopeA S M δ (Real.log z)) * Real.exp ((δ / 2) * L ^ 2)) :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                    (smoothPotential_step hS2 hδ hz_pos (norm_nonneg _) (hL_ge X hX_mem j)) (hp j).le
              _ = smoothPotential S M δ z * Real.exp ((δ / 2) * L ^ 2) *
                    ∑ j : Fin m, p j * (flaggedR (H j) X) ^ (smoothSlopeA S M δ (Real.log z)) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
              _ ≤ smoothPotential S M δ z * Real.exp ((δ / 2) * L ^ 2) * (flaggedCStar p H + ε) :=
                  mul_le_mul_of_nonneg_left hX_mom (mul_nonneg (smoothPotential_nonneg _ _ _ _) (Real.exp_pos _).le)
              _ = γ * smoothPotential S M δ z := by dsimp [γ]; ring
        choose Φ u' v' hu' hv' hΦu hΦv hbranch_norm hbranch_pot using hstep_ω
        -- Assemble `prep : dPrev → (m ^ n * (dA + 2)) * dA` via `equivChannel ePrev.symm` + `blockDiagChannel Φ` + `equivChannel eAssoc`
        let eIn : Fin (m ^ n * ((dA + 2) * dA)) ≃ Fin ((m ^ n * (dA + 2)) * dA) :=
          (finProdFinEquiv.symm.trans
            (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
              ((Equiv.prodAssoc _ _ _).symm.trans
                (finProdFinEquiv.prodCongr (Equiv.refl _))))).trans finProdFinEquiv
        let prep : QuantumChannel dPrev ((m ^ n * (dA + 2)) * dA) :=
          compChannel (equivChannel eIn) (compChannel (blockDiagChannel Φ) (equivChannel ePrev.symm))
        let S_next : AdaptiveStrategy dA (m * dE) (n + 1) ((m ^ n * (dA + 2)) * (m * dE)) :=
          AdaptiveStrategy.step Sprev (m ^ n * (dA + 2)) (by positivity) prep
        -- Output bijection `eOut : Fin (m ^ (n + 1) * dStep (n + 1)) ≃ Fin ((m ^ n * (dA + 2)) * (m * dE))`
        let eOut : Fin (m ^ (n + 1) * dStep (n + 1)) ≃ Fin ((m ^ n * (dA + 2)) * (m * dE)) :=
          (finProdFinEquiv.symm.trans
            ((finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
              ((((Equiv.prodAssoc _ _ _).trans
                ((Equiv.refl _).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
                  (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans
                    (Equiv.prodAssoc _ _ _))))).trans
                ((Equiv.prodAssoc _ _ _).symm.trans
                  (finProdFinEquiv.prodCongr finProdFinEquiv)))))).trans finProdFinEquiv
        let eIdx : Fin (m ^ n) × Fin m ≃ Fin (m ^ (n + 1)) := finProdFinEquiv
        let q' : Fin (m ^ (n + 1)) → ℝ := fun idx => let p' := eIdx.symm idx; q p'.1 * p p'.2
        let uNext : Fin (m ^ (n + 1)) → (Fin (dStep (n + 1)) → ℂ) := fun idx =>
          let p' := eIdx.symm idx
          (kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₀ p'.2)).mulVec (u' p'.1)
        let vNext : Fin (m ^ (n + 1)) → (Fin (dStep (n + 1)) → ℂ) := fun idx =>
          let p' := eIdx.symm idx
          (kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₁ p'.2)).mulVec (v' p'.1)
        have hq'_nonneg : ∀ idx, 0 ≤ q' idx := fun idx => mul_nonneg (hq_nonneg _) (hp _).le
        have hq'_sum : ∑ idx, q' idx = 1 := by
          rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
          simp_rw [q', Equiv.symm_apply_apply, ← Finset.mul_sum, hsum, mul_one, hq_sum]
        have huNext : ∀ idx, vecNormSq (uNext idx) = 1 := fun idx => (hbranch_norm _ _).1
        have hvNext : ∀ idx, vecNormSq (vNext idx) = 1 := fun idx => (hbranch_norm _ _).2
        have hpot_next : ∑ idx : Fin (m ^ (n + 1)), q' idx * smoothPotential S M δ ‖vecInner (uNext idx) (vNext idx)‖ ≤
            γ ^ (n + 1) := by
          rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
          conv_rhs => rw [pow_succ']
          calc ∑ ω, ∑ j, q' (eIdx (ω, j)) * smoothPotential S M δ ‖vecInner (uNext (eIdx (ω, j))) (vNext (eIdx (ω, j)))‖
              = ∑ ω, q ω * ∑ j, p j * smoothPotential S M δ
                  ‖vecInner ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₀ j)).mulVec (u' ω))
                            ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₁ j)).mulVec (v' ω))‖ := by
                refine Finset.sum_congr rfl fun ω _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                have hq_eq : q' (eIdx (ω, j)) = q ω * p j := by dsimp only [q']; rw [Equiv.symm_apply_apply]
                have hu_eq : uNext (eIdx (ω, j)) = (kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₀ j)).mulVec (u' ω) := by
                  dsimp only [uNext]; rw [Equiv.symm_apply_apply]
                have hv_eq : vNext (eIdx (ω, j)) = (kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V₁ j)).mulVec (v' ω) := by
                  dsimp only [vNext]; rw [Equiv.symm_apply_apply]
                rw [hq_eq, hu_eq, hv_eq, mul_assoc]; rfl
            _ ≤ ∑ ω, q ω * (γ * smoothPotential S M δ ‖vecInner (u ω) (v ω)‖) :=
                Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hbranch_pot ω) (hq_nonneg ω)
            _ = γ * ∑ ω, q ω * smoothPotential S M δ ‖vecInner (u ω) (v ω)‖ := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
            _ ≤ γ * γ ^ n := mul_le_mul_of_nonneg_left hpot (by positivity)
        -- Verify output block-diagonal structure for both `N₀` and `N₁`
        have hout_eq : ∀ (V : Fin m → Matrix (Fin dE) (Fin dA) ℂ) (hV : ∀ j, (V j)ᴴ * V j = 1)
            (w : Fin (m ^ n) → (Fin (dStep n) → ℂ)) (hw : ∀ ω, vecNormSq (w ω) = 1)
            (w' : Fin (m ^ n) → (Fin ((dA + 2) * dA) → ℂ)) (hw' : ∀ ω, vecNormSq (w' ω) = 1)
            (hΦw : ∀ ω, applyDensity (Φ ω) (pureState (w ω) (hw ω)) = pureState (w' ω) (hw' ω))
            (hprev_mat : Matrix.submatrix (Sprev.output (flaggedIsometryChannel p (fun j => (hp j).le) hsum V hV)).mat ePrev ePrev =
              blockDiagMat (fun ω => (q ω : ℂ) • vecOuter (w ω) (w ω))),
            Matrix.submatrix (S_next.output (flaggedIsometryChannel p (fun j => (hp j).le) hsum V hV)).mat eOut eOut =
              blockDiagMat (fun idx =>
                let p' := eIdx.symm idx
                (q' idx : ℂ) • vecOuter ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V p'.2)).mulVec (w' p'.1))
                                        ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V p'.2)).mulVec (w' p'.1))) := by
          intro V hV w hw w' hw' hΦw hprev_mat
          -- Step A: `prep.applyMat (Sprev.output ...).mat = Matrix.submatrix (blockDiagMat (fun ω => q ω • |w' ω⟩⟨w' ω|)) eIn.symm eIn.symm`
          have hprep_mat : (applyDensity prep (Sprev.output (flaggedIsometryChannel p (fun j => (hp j).le) hsum V hV))).mat =
              Matrix.submatrix (blockDiagMat (fun ω => (q ω : ℂ) • vecOuter (w' ω) (w' ω))) eIn.symm eIn.symm := by
            change (compChannel (equivChannel eIn) (compChannel (blockDiagChannel Φ) (equivChannel ePrev.symm))).applyMat _ = _
            rw [compChannel_applyMat, compChannel_applyMat, equivChannel_applyMat, equivChannel_applyMat]
            have h1 : Matrix.submatrix (Sprev.output (flaggedIsometryChannel p (fun j => (hp j).le) hsum V hV)).mat ePrev.symm.symm ePrev.symm.symm =
                blockDiagMat (fun ω => (q ω : ℂ) • vecOuter (w ω) (w ω)) := hprev_mat
            rw [h1, blockDiagChannel_applyMat]
            congr 1; congr 1; funext ω
            have h2 : (Φ ω).applyMat ((q ω : ℂ) • vecOuter (w ω) (w ω)) = (q ω : ℂ) • (Φ ω).applyMat (vecOuter (w ω) (w ω)) := by
              simp only [QuantumChannel.applyMat, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
            rw [h2, show (Φ ω).applyMat (vecOuter (w ω) (w ω)) = vecOuter (w' ω) (w' ω) from congrArg DensityMatrix.mat (hΦw ω)]
          -- Step B: evaluate `(idTensorChannel (m^n * (dA+2)) N).applyMat` entrywise on `eOut x, eOut y`
          ext x y
          obtain ⟨idx₁, r₁e₁, rfl⟩ : ∃ idx₁ r₁e₁, x = finProdFinEquiv (idx₁, r₁e₁) :=
            ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
          obtain ⟨ω₁, j₁, rfl⟩ : ∃ ω₁ j₁, idx₁ = eIdx (ω₁, j₁) :=
            ⟨(eIdx.symm idx₁).1, (eIdx.symm idx₁).2, (eIdx.apply_symm_apply idx₁).symm⟩
          obtain ⟨r₁, e₁, rfl⟩ : ∃ r₁ e₁, r₁e₁ = finProdFinEquiv (r₁, e₁) :=
            ⟨(finProdFinEquiv.symm r₁e₁).1, (finProdFinEquiv.symm r₁e₁).2, (finProdFinEquiv.apply_symm_apply r₁e₁).symm⟩
          obtain ⟨idx₂, r₂e₂, rfl⟩ : ∃ idx₂ r₂e₂, y = finProdFinEquiv (idx₂, r₂e₂) :=
            ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
          obtain ⟨ω₂, j₂, rfl⟩ : ∃ ω₂ j₂, idx₂ = eIdx (ω₂, j₂) :=
            ⟨(eIdx.symm idx₂).1, (eIdx.symm idx₂).2, (eIdx.apply_symm_apply idx₂).symm⟩
          obtain ⟨r₂, e₂, rfl⟩ : ∃ r₂ e₂, r₂e₂ = finProdFinEquiv (r₂, e₂) :=
            ⟨(finProdFinEquiv.symm r₂e₂).1, (finProdFinEquiv.symm r₂e₂).2, (finProdFinEquiv.apply_symm_apply r₂e₂).symm⟩
          have heOut_gen : ∀ {a b c d : ℕ} (x : Fin a) (y : Fin b) (z : Fin c) (w : Fin d),
              ((finProdFinEquiv.symm.trans
                ((finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
                  ((((Equiv.prodAssoc (Fin a) (Fin b) (Fin c × Fin d)).trans
                    ((Equiv.refl _).prodCongr ((Equiv.prodAssoc (Fin b) (Fin c) (Fin d)).symm.trans
                      (((Equiv.prodComm (Fin b) (Fin c)).prodCongr (Equiv.refl _)).trans
                        (Equiv.prodAssoc (Fin c) (Fin b) (Fin d)))))).trans
                    ((Equiv.prodAssoc (Fin a) (Fin c) (Fin b × Fin d)).symm.trans
                      (finProdFinEquiv.prodCongr finProdFinEquiv)))))).trans finProdFinEquiv)
                (finProdFinEquiv (finProdFinEquiv (x, y), finProdFinEquiv (z, w))) =
              finProdFinEquiv (finProdFinEquiv (x, z), finProdFinEquiv (y, w)) := fun x y z w => by simp
          have heOut1 : eOut (finProdFinEquiv (eIdx (ω₁, j₁), finProdFinEquiv (r₁, e₁))) =
              finProdFinEquiv (finProdFinEquiv (ω₁, r₁), finProdFinEquiv (j₁, e₁)) :=
            heOut_gen ω₁ j₁ r₁ e₁
          have heOut2 : eOut (finProdFinEquiv (eIdx (ω₂, j₂), finProdFinEquiv (r₂, e₂))) =
              finProdFinEquiv (finProdFinEquiv (ω₂, r₂), finProdFinEquiv (j₂, e₂)) :=
            heOut_gen ω₂ j₂ r₂ e₂
          rw [Matrix.submatrix_apply]
          erw [heOut1, heOut2]
          change ((idTensorChannel (m ^ n * (dA + 2)) (flaggedIsometryChannel p (fun j => (hp j).le) hsum V hV)).applyMat
            (applyDensity prep (Sprev.output (flaggedIsometryChannel p (fun j => (hp j).le) hsum V hV))).mat) _ _ = _
          rw [hprep_mat]
          simp only [QuantumChannel.applyMat, idTensorChannel, flaggedIsometryChannel, Matrix.sum_apply,
            Matrix.mul_apply, Matrix.conjTranspose_apply]
          -- Only `j = j₁` and `j = j₂` survive in the Kraus sum!
          have hterm_j : ∀ j : Fin m,
              ∑ x' : Fin ((m ^ n * (dA + 2)) * dA),
                (∑ y' : Fin ((m ^ n * (dA + 2)) * dA),
                  kronMat (1 : Matrix (Fin (m ^ n * (dA + 2))) (Fin (m ^ n * (dA + 2))) ℂ)
                    (Matrix.of fun (z : Fin (m * dE)) (a : Fin dA) =>
                      let pz := finProdFinEquiv.symm z
                      if pz.1 = j then (Real.sqrt (p j) : ℂ) * V j pz.2 a else 0)
                    (finProdFinEquiv (finProdFinEquiv (ω₁, r₁), finProdFinEquiv (j₁, e₁))) y' *
                  (blockDiagMat (fun ω => (q ω : ℂ) • vecOuter (w' ω) (w' ω))).submatrix eIn.symm eIn.symm y' x') *
                star (kronMat (1 : Matrix (Fin (m ^ n * (dA + 2))) (Fin (m ^ n * (dA + 2))) ℂ)
                  (Matrix.of fun (z : Fin (m * dE)) (a : Fin dA) =>
                    let pz := finProdFinEquiv.symm z
                    if pz.1 = j then (Real.sqrt (p j) : ℂ) * V j pz.2 a else 0)
                  (finProdFinEquiv (finProdFinEquiv (ω₂, r₂), finProdFinEquiv (j₂, e₂))) x') =
              if j₁ = j ∧ j₂ = j ∧ ω₁ = ω₂ then
                (q ω₁ : ℂ) * (p j : ℂ) *
                (∑ a₁ : Fin dA, V j e₁ a₁ * w' ω₁ (finProdFinEquiv (r₁, a₁))) *
                star (∑ a₂ : Fin dA, V j e₂ a₂ * w' ω₂ (finProdFinEquiv (r₂, a₂)))
              else 0 := by
            intro j
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
              Finset.sum_eq_single (finProdFinEquiv (ω₂, r₂))]
            · have hinner_sum : ∀ a₂ : Fin dA,
                  (∑ y' : Fin ((m ^ n * (dA + 2)) * dA),
                    kronMat (1 : Matrix (Fin (m ^ n * (dA + 2))) (Fin (m ^ n * (dA + 2))) ℂ)
                      (Matrix.of fun (z : Fin (m * dE)) (a : Fin dA) =>
                        let pz := finProdFinEquiv.symm z
                        if pz.1 = j then (Real.sqrt (p j) : ℂ) * V j pz.2 a else 0)
                      (finProdFinEquiv (finProdFinEquiv (ω₁, r₁), finProdFinEquiv (j₁, e₁))) y' *
                    (blockDiagMat (fun ω => (q ω : ℂ) • vecOuter (w' ω) (w' ω))).submatrix eIn.symm eIn.symm y'
                      (finProdFinEquiv (finProdFinEquiv (ω₂, r₂), a₂))) =
                  if j₁ = j ∧ ω₁ = ω₂ then
                    (Real.sqrt (p j) : ℂ) * (q ω₁ : ℂ) *
                    (∑ a₁ : Fin dA, V j e₁ a₁ * w' ω₁ (finProdFinEquiv (r₁, a₁))) *
                    star (w' ω₂ (finProdFinEquiv (r₂, a₂)))
                  else 0 := fun a₂ => by
                rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
                  Finset.sum_eq_single (finProdFinEquiv (ω₁, r₁))]
                · have heIn1 : ∀ a₁, eIn.symm (finProdFinEquiv (finProdFinEquiv (ω₁, r₁), a₁)) =
                      finProdFinEquiv (ω₁, finProdFinEquiv (r₁, a₁)) := fun a₁ => by simp [eIn]
                  have heIn2 : eIn.symm (finProdFinEquiv (finProdFinEquiv (ω₂, r₂), a₂)) =
                      finProdFinEquiv (ω₂, finProdFinEquiv (r₂, a₂)) := by simp [eIn]
                  by_cases hcond : j₁ = j ∧ ω₁ = ω₂
                  · rcases hcond with ⟨rfl, rfl⟩
                    rw [if_pos ⟨rfl, rfl⟩, Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun a₁ _ => ?_
                    rw [kronMat_finProd, Matrix.one_apply_eq, one_mul, Matrix.submatrix_apply,
                      heIn1 a₁, heIn2]
                    simp only [Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte, blockDiagMat,
                      Matrix.smul_apply, smul_eq_mul, vecOuter]
                    ring
                  · rw [if_neg hcond]
                    apply Finset.sum_eq_zero; intro a₁ _
                    rw [kronMat_finProd, Matrix.one_apply_eq, one_mul, Matrix.submatrix_apply,
                      heIn1 a₁, heIn2]
                    simp only [Matrix.of_apply, Equiv.symm_apply_apply, blockDiagMat, Matrix.smul_apply,
                      smul_eq_mul, vecOuter]
                    by_cases hj1 : j₁ = j
                    · have hω : ω₁ ≠ ω₂ := fun h => hcond ⟨hj1, h⟩
                      simp [hj1, hω]
                    · simp [hj1]
                · intro pr _ hpr; apply Finset.sum_eq_zero; intro a₁ _
                  rw [kronMat_finProd, Matrix.one_apply_ne (Ne.symm hpr), zero_mul, zero_mul]
                · intro h0; exact absurd (Finset.mem_univ _) h0
              simp_rw [hinner_sum, kronMat_finProd, Matrix.one_apply_eq, one_mul,
                Matrix.of_apply, Equiv.symm_apply_apply]
              by_cases hcond : j₁ = j ∧ j₂ = j ∧ ω₁ = ω₂
              · rcases hcond with ⟨hj1, hj2, hω⟩
                rw [hj1, hj2, hω]
                simp only [true_and, ↓reduceIte, star_sum, star_mul']
                have hsq : (Real.sqrt (p j) : ℂ) * star (Real.sqrt (p j) : ℂ) = (p j : ℂ) := by
                  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp j).le]
                conv_rhs => rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a₂ _ => ?_
                linear_combination (q ω₂ : ℂ) * (∑ a₁ : Fin dA, V j e₁ a₁ * w' ω₂ (finProdFinEquiv (r₁, a₁))) *
                  star (V j e₂ a₂) * star (w' ω₂ (finProdFinEquiv (r₂, a₂))) * hsq
              · rw [if_neg hcond]
                apply Finset.sum_eq_zero; intro a₂ _
                by_cases h1 : j₁ = j ∧ ω₁ = ω₂
                · have hj2 : j₂ ≠ j := fun h => hcond ⟨h1.1, h, h1.2⟩
                  simp [h1, hj2]
                · simp [h1]
            · intro pr _ hpr; apply Finset.sum_eq_zero; intro a₂ _
              rw [kronMat_finProd, Matrix.one_apply_ne (Ne.symm hpr), zero_mul, star_zero, mul_zero]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          simp_rw [hterm_j]
          -- Evaluate the sum over `j : Fin m` and match `blockDiagMat`
          have hmul_v : ∀ (ω : Fin (m ^ n)) (j : Fin m) (r : Fin (dA + 2)) (e : Fin dE),
              ((kronMat (1 : Matrix (Fin (dA + 2)) (Fin (dA + 2)) ℂ) (V j)).mulVec (w' ω)) (finProdFinEquiv (r, e)) =
              ∑ a : Fin dA, V j e a * w' ω (finProdFinEquiv (r, a)) := fun ω j r e => by
            simp only [Matrix.mulVec, dotProduct]
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r]
            · refine Finset.sum_congr rfl fun a _ => by rw [kronMat_finProd, Matrix.one_apply_eq, one_mul]
            · intro r' _ hr'; apply Finset.sum_eq_zero; intro a _
              rw [kronMat_finProd, Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          by_cases hpair : ω₁ = ω₂ ∧ j₁ = j₂
          · rcases hpair with ⟨rfl, rfl⟩
            rw [Finset.sum_eq_single j₁]
            · simp only [true_and, ↓reduceIte]
              dsimp only [blockDiagMat]
              erw [Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
              rw [if_pos rfl, Matrix.smul_apply, smul_eq_mul, vecOuter, Matrix.of_apply]
              dsimp only [q']
              erw [Equiv.symm_apply_apply, hmul_v, hmul_v]
              rw [Complex.ofReal_mul]; ring
            · intro j _ hj; simp [Ne.symm hj]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · have hne : eIdx (ω₁, j₁) ≠ eIdx (ω₂, j₂) := fun h => by
              have hp' := eIdx.injective h
              exact hpair ⟨congrArg Prod.fst hp', congrArg Prod.snd hp'⟩
            dsimp only [blockDiagMat]
            erw [Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            rw [if_neg hne]
            apply Finset.sum_eq_zero; intro j _
            by_cases hj1 : j₁ = j
            · by_cases hj2 : j₂ = j
              · have hω : ω₁ ≠ ω₂ := fun h => hpair ⟨h, hj1.trans hj2.symm⟩
                simp [hj1, hj2, hω]
              · simp [hj1, hj2]
            · simp [hj1]
        refine ⟨(m ^ n * (dA + 2)) * (m * dE), S_next, eOut, q', uNext, vNext,
          hq'_nonneg, hq'_sum, huNext, hvNext,
          hout_eq V₀ hV₀ u hu u' hu' hΦu hS0,
          hout_eq V₁ hV₁ v hv v' hv' hΦv hS1,
          hpot_next⟩
    -- Extract `adaptiveError N₀ N₁ n ≤ (1/(2κ)) * γ^n`
    let κ : ℝ := Real.exp ((S - 2) * (-Real.log M) - (S - 2) ^ 2 / (2 * δ))
    have hκ_pos : 0 < κ := Real.exp_pos _
    refine ⟨1 / (2 * κ), by positivity, fun n => ?_⟩
    obtain ⟨dOut, S_strat, eOut, q, u, v, hq_nonneg, hq_sum, hu, hv, hS0, hS1, hpot⟩ := hbuild n
    have hle_strat : adaptiveError N₀ N₁ n ≤ helstromError (S_strat.output N₀) (S_strat.output N₁) :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact helstromError_nonneg _ _⟩ ⟨dOut, S_strat, rfl⟩
    -- Compute `helstromError` on block-diagonal reindexed states
    let ρB : DensityMatrix (m ^ n * dStep n) :=
      { mat := blockDiagMat (fun ω => (q ω : ℂ) • vecOuter (u ω) (u ω))
        posSemidef := blockDiagMat_posSemidef _ fun ω => Matrix.PosSemidef.smul (vecOuter_posSemidef (u ω))
          (Complex.le_def.mpr ⟨by simp [hq_nonneg ω], by simp⟩)
        trace_one := by
          rw [blockDiagMat_trace]
          have h1 : ∀ ω, ((q ω : ℂ) • vecOuter (u ω) (u ω)).trace = (q ω : ℂ) := fun ω => by
            rw [Matrix.trace_smul, vecOuter_trace, vecInner_self, hu ω, Complex.ofReal_one, smul_eq_mul, mul_one]
          simp_rw [h1, ← Complex.ofReal_sum, hq_sum, Complex.ofReal_one] }
    let σB : DensityMatrix (m ^ n * dStep n) :=
      { mat := blockDiagMat (fun ω => (q ω : ℂ) • vecOuter (v ω) (v ω))
        posSemidef := blockDiagMat_posSemidef _ fun ω => Matrix.PosSemidef.smul (vecOuter_posSemidef (v ω))
          (Complex.le_def.mpr ⟨by simp [hq_nonneg ω], by simp⟩)
        trace_one := by
          rw [blockDiagMat_trace]
          have h1 : ∀ ω, ((q ω : ℂ) • vecOuter (v ω) (v ω)).trace = (q ω : ℂ) := fun ω => by
            rw [Matrix.trace_smul, vecOuter_trace, vecInner_self, hv ω, Complex.ofReal_one, smul_eq_mul, mul_one]
          simp_rw [h1, ← Complex.ofReal_sum, hq_sum, Complex.ofReal_one] }
    have hhel_eq : helstromError (S_strat.output N₀) (S_strat.output N₁) = helstromError ρB σB :=
      (helstromError_submatrix eOut ρB σB (S_strat.output N₀) (S_strat.output N₁) hS0.symm hS1.symm).symm
    have hhel_block : helstromError ρB σB = ∑ ω : Fin (m ^ n), q ω * helstromError (pureState (u ω) (hu ω)) (pureState (v ω) (hv ω)) := by
      unfold helstromError
      simp_rw [traceDistance_eq_half_traceNorm]
      have hdiff : ρB.mat - σB.mat = blockDiagMat (fun ω => (q ω : ℂ) • (vecOuter (u ω) (u ω) - vecOuter (v ω) (v ω))) := by
        ext x y
        simp only [ρB, σB, Matrix.sub_apply, blockDiagMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [hdiff, traceNorm_blockDiagMat]
      have htn_ω : ∀ ω, traceNorm ((q ω : ℂ) • (vecOuter (u ω) (u ω) - vecOuter (v ω) (v ω))) =
          q ω * traceNorm ((pureState (u ω) (hu ω)).mat - (pureState (v ω) (hv ω)).mat) := fun ω => by
        rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hq_nonneg ω)]; rfl
      simp_rw [htn_ω]
      have hsum1 : ∑ ω : Fin (m ^ n), q ω * (1 - (1 / 2 : ℝ) * traceNorm ((pureState (u ω) (hu ω)).mat - (pureState (v ω) (hv ω)).mat)) =
          1 - (1 / 2 : ℝ) * ∑ ω : Fin (m ^ n), q ω * traceNorm ((pureState (u ω) (hu ω)).mat - (pureState (v ω) (hv ω)).mat) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hq_sum]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
      rw [← hsum1, Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
    have hhel_le : helstromError ρB σB ≤ (1 / 2 : ℝ) * ∑ ω : Fin (m ^ n), q ω * ‖vecInner (u ω) (v ω)‖ ^ 2 := by
      rw [hhel_block, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hpm := (pure_mixed_helstrom_sandwich (pureState (u ω) (hu ω)) (v ω) (hv ω)).2.2
      have hfid_sq : (vecInner (v ω) ((pureState (u ω) (hu ω)).mat.mulVec (v ω))).re = ‖vecInner (u ω) (v ω)‖ ^ 2 := by
        have h1 : vecInner (v ω) ((pureState (u ω) (hu ω)).mat.mulVec (v ω)) =
            star (vecInner (u ω) (v ω)) * vecInner (u ω) (v ω) := by
          simp only [pureState, vecOuter, vecInner, Matrix.mulVec, dotProduct, Matrix.of_apply,
            star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h1, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hfid_sq] at hpm
      calc q ω * helstromError (pureState (u ω) (hu ω)) (pureState (v ω) (hv ω))
          ≤ q ω * ((1 / 2 : ℝ) * ‖vecInner (u ω) (v ω)‖ ^ 2) := mul_le_mul_of_nonneg_left hpm (hq_nonneg ω)
        _ = (1 / 2 : ℝ) * (q ω * ‖vecInner (u ω) (v ω)‖ ^ 2) := by ring
    calc adaptiveError N₀ N₁ n ≤ helstromError ρB σB := hhel_eq ▸ hle_strat
      _ ≤ (1 / 2 : ℝ) * ∑ ω, q ω * ‖vecInner (u ω) (v ω)‖ ^ 2 := hhel_le
      _ ≤ (1 / (2 * κ)) * ∑ ω, q ω * smoothPotential S M δ ‖vecInner (u ω) (v ω)‖ := by
          have hsum_le : κ * ∑ ω, q ω * ‖vecInner (u ω) (v ω)‖ ^ 2 ≤
              ∑ ω, q ω * smoothPotential S M δ ‖vecInner (u ω) (v ω)‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun ω _ => ?_
            calc κ * (q ω * ‖vecInner (u ω) (v ω)‖ ^ 2) = q ω * (κ * ‖vecInner (u ω) (v ω)‖ ^ 2) := by ring
              _ ≤ q ω * smoothPotential S M δ ‖vecInner (u ω) (v ω)‖ :=
                  mul_le_mul_of_nonneg_left (smoothPotential_lower hS2 hδ _ (norm_nonneg _)) (hq_nonneg ω)
          have hdiv := (le_div_iff₀ (by positivity : 0 < 2 * κ)).mpr (by linarith :
            (1 / 2 : ℝ) * (∑ ω, q ω * ‖vecInner (u ω) (v ω)‖ ^ 2) * (2 * κ) ≤
            ∑ ω, q ω * smoothPotential S M δ ‖vecInner (u ω) (v ω)‖)
          linarith [show (1 / (2 * κ)) * ∑ ω, q ω * smoothPotential S M δ ‖vecInner (u ω) (v ω)‖ =
            (∑ ω, q ω * smoothPotential S M δ ‖vecInner (u ω) (v ω)‖) / (2 * κ) by ring]
      _ ≤ (1 / (2 * κ)) * γ ^ n := mul_le_mul_of_nonneg_left hpot (by positivity)
  -- Step 2: Deduce `∀ ε > 0, -ln (c_⋆ + ε) ≤ lowerAdapExponent N₀ N₁` by taking `n → ∞` then `δ ↓ 0`
  have hlb_eps : ∀ ε : ℝ, 0 < ε → ((-Real.log (flaggedCStar p H + ε) : ℝ) : EReal) ≤ lowerAdapExponent N₀ N₁ := by
    intro ε hε
    have hbdd_cstar : BddAbove { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment p H s } := by
      refine ⟨1, ?_⟩; rintro _ ⟨s, hs, rfl⟩
      exact (flaggedMoment_bounds hdA p hp hsum H hH_op s hs).2.1.trans
        (flaggedMoment_bounds hdA p hp hsum H hH_op s hs).2.2
    have hc_nonneg : 0 ≤ flaggedCStar p H := by
      have hc2_nn : 0 ≤ flaggedMoment p H 2 := by
        unfold flaggedMoment
        exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun j _ =>
          mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
      exact hc2_nn.trans (le_csSup hbdd_cstar ⟨2, le_rfl, rfl⟩)
    have hce_pos : 0 < flaggedCStar p H + ε := by linarith
    -- For every `δ > 0`, `lowerAdapExponent ≥ -ln(c_⋆ + ε) - (δ/2) L^2`
    obtain ⟨L, hL_nonneg, hach_δ⟩ := hach_eps ε hε
    have hlb_δ : ∀ δ : ℝ, 0 < δ →
        (((-Real.log (flaggedCStar p H + ε) - (δ / 2) * L ^ 2 : ℝ) : EReal)) ≤ lowerAdapExponent N₀ N₁ := by
      intro δ hδ
      obtain ⟨C, hC_pos, hbound⟩ := hach_δ δ hδ
      let γ := (flaggedCStar p H + ε) * Real.exp ((δ / 2) * L ^ 2)
      have hγ_pos : 0 < γ := mul_pos hce_pos (Real.exp_pos _)
      have hlogγ : -Real.log γ = -Real.log (flaggedCStar p H + ε) - (δ / 2) * L ^ 2 := by
        dsimp [γ]; rw [Real.log_mul hce_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          (((-Real.log C / (n : ℝ) + (-Real.log γ)) : ℝ) : EReal) ≤
          negLogEReal (adaptiveError N₀ N₁ n) / (n : EReal) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hbn := hbound n
        have hpos_rhs : 0 < C * γ ^ n := mul_pos hC_pos (pow_pos hγ_pos n)
        have hneg_le : negLogEReal (C * γ ^ n) ≤ negLogEReal (adaptiveError N₀ N₁ n) := by
          unfold negLogEReal
          by_cases ha0 : adaptiveError N₀ N₁ n ≤ 0
          · simp [ha0, not_le.mpr hpos_rhs]
          · simp only [ha0, not_le.mpr hpos_rhs, ↓reduceIte]
            exact EReal.coe_le_coe_iff.mpr (neg_le_neg (Real.log_le_log (lt_of_not_ge ha0) hbn))
        rw [negLogEReal, if_neg (not_le.mpr hpos_rhs)] at hneg_le
        have hdiv := EReal.div_le_div_right_of_nonneg (show (0 : EReal) ≤ (n : EReal) by exact_mod_cast Nat.zero_le n) hneg_le
        have hlog_eq : -Real.log (C * γ ^ n) / (n : ℝ) = -Real.log C / (n : ℝ) + (-Real.log γ) := by
          rw [Real.log_mul hC_pos.ne' (pow_pos hγ_pos n).ne', Real.log_pow]
          field_simp [hn_pos.ne']; ring
        have hcast : (((-Real.log (C * γ ^ n) : ℝ) : EReal)) / (n : EReal) =
            (((-Real.log C / (n : ℝ) + (-Real.log γ)) : ℝ) : EReal) := by
          rw [show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div, hlog_eq]
        rwa [hcast] at hdiv
      have hlim : Filter.Tendsto (fun n : ℕ => (((-Real.log C / (n : ℝ) + (-Real.log γ)) : ℝ) : EReal))
          Filter.atTop (nhds (((-Real.log γ : ℝ) : EReal))) := by
        have hreal : Filter.Tendsto (fun n : ℕ => -Real.log C / (n : ℝ) + (-Real.log γ))
            Filter.atTop (nhds (0 + (-Real.log γ))) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
        rw [zero_add] at hreal
        exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
      have hli := Filter.liminf_le_liminf hev
      rw [hlim.liminf_eq, hlogγ] at hli; exact hli
    by_cases htop : lowerAdapExponent N₀ N₁ = ⊤
    · rw [htop]; exact le_top
    · by_cases hbot : lowerAdapExponent N₀ N₁ = ⊥
      · have h1 := hlb_δ 1 one_pos
        rw [hbot] at h1; exact absurd h1 (not_le.mpr (EReal.bot_lt_coe _))
      · set u := (lowerAdapExponent N₀ N₁).toReal
        have hu : lowerAdapExponent N₀ N₁ = (u : EReal) := (EReal.coe_toReal htop hbot).symm
        rw [hu, EReal.coe_le_coe_iff]
        by_contra hlt; push Not at hlt
        let gap := -Real.log (flaggedCStar p H + ε) - u
        have hgap : 0 < gap := by dsimp [gap]; linarith
        let δ := gap / (L ^ 2 + 1)
        have hδ : 0 < δ := div_pos hgap (by positivity)
        have h1 := hlb_δ δ hδ
        rw [hu, EReal.coe_le_coe_iff] at h1
        have hsmall : (δ / 2) * L ^ 2 < gap := by
          have hle : L ^ 2 / (L ^ 2 + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          calc (δ / 2) * L ^ 2 = (gap / 2) * (L ^ 2 / (L ^ 2 + 1)) := by dsimp [δ]; ring
            _ < (gap / 2) * 1 := mul_lt_mul_of_pos_left hle (by linarith)
            _ < gap := by linarith
        dsimp [gap] at hsmall; linarith
  -- Step 3: Let `ε ↓ 0`
  by_cases hc0 : flaggedCStar p H = 0
  · rw [hc0, negLogEReal, if_pos le_rfl]
    apply eq_top_iff.mp
    by_contra hlt
    have hne_top : lowerAdapExponent N₀ N₁ ≠ ⊤ := fun h => hlt (by rw [h])
    by_cases hbot : lowerAdapExponent N₀ N₁ = ⊥
    · have h1 := hlb_eps 1 one_pos
      rw [hbot] at h1; exact not_le.mpr (EReal.bot_lt_coe _) h1
    · set u := (lowerAdapExponent N₀ N₁).toReal
      have hu : lowerAdapExponent N₀ N₁ = (u : EReal) := (EReal.coe_toReal hne_top hbot).symm
      have h1 := hlb_eps (Real.exp (-(u + 1))) (Real.exp_pos _)
      rw [hc0, zero_add, Real.log_exp, neg_neg, hu, EReal.coe_le_coe_iff] at h1
      linarith
  · have hbdd_cstar : BddAbove { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment p H s } := by
      refine ⟨1, ?_⟩; rintro _ ⟨s, hs, rfl⟩
      exact (flaggedMoment_bounds hdA p hp hsum H hH_op s hs).2.1.trans
        (flaggedMoment_bounds hdA p hp hsum H hH_op s hs).2.2
    have hc_nonneg : 0 ≤ flaggedCStar p H := by
      have hc2_nn : 0 ≤ flaggedMoment p H 2 := by
        unfold flaggedMoment
        exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun j _ =>
          mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
      exact hc2_nn.trans (le_csSup hbdd_cstar ⟨2, le_rfl, rfl⟩)
    have hc_pos : 0 < flaggedCStar p H := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
    rw [negLogEReal, if_neg (not_le.mpr hc_pos)]
    by_cases htop : lowerAdapExponent N₀ N₁ = ⊤
    · rw [htop]; exact le_top
    · by_cases hbot : lowerAdapExponent N₀ N₁ = ⊥
      · have h1 := hlb_eps 1 one_pos
        rw [hbot] at h1; exact absurd h1 (not_le.mpr (EReal.bot_lt_coe _))
      · set u := (lowerAdapExponent N₀ N₁).toReal
        have hu : lowerAdapExponent N₀ N₁ = (u : EReal) := (EReal.coe_toReal htop hbot).symm
        rw [hu, EReal.coe_le_coe_iff]
        by_contra hlt; push Not at hlt
        -- `u < -ln c_⋆`, so `e^{-u} > c_⋆`; set `ε = (e^{-u} - c_⋆) / 2 > 0`
        have hexp_gt : flaggedCStar p H < Real.exp (-u) := by
          have := Real.exp_lt_exp.mpr (show Real.log (flaggedCStar p H) < -u by linarith)
          rwa [Real.exp_log hc_pos] at this
        let ε := (Real.exp (-u) - flaggedCStar p H) / 2
        have hε_pos : 0 < ε := by dsimp [ε]; linarith
        have h1 := hlb_eps ε hε_pos
        rw [hu, EReal.coe_le_coe_iff] at h1
        have hlt2 : flaggedCStar p H + ε < Real.exp (-u) := by dsimp [ε]; linarith
        have hlog := Real.log_lt_log (by linarith) hlt2
        rw [Real.log_exp] at hlog
        linarith

/-- **Theorem 2(a) (`thm:flagged`, Eq. 20)**:
    For any same-law flagged-isometry pair `(N₀, N₁)`, the adaptive Chernoff limit exists in `[0, ∞]`
    and equals `-ln c_⋆`, and `c_⋆ = 0 ↔ c_2 = 0`. -/
theorem theorem2_a {m dA dE : ℕ} (hdA : 0 < dA) (hm : 0 < m)
    (p : Fin m → ℝ) (hp : ∀ j, 0 < p j) (hsum : ∑ j : Fin m, p j = 1)
    (V₀ V₁ : Fin m → Matrix (Fin dE) (Fin dA) ℂ)
    (hV₀ : ∀ j, (V₀ j)ᴴ * V₀ j = 1) (hV₁ : ∀ j, (V₁ j)ᴴ * V₁ j = 1) :
    let N₀ := flaggedIsometryChannel p (fun j => (hp j).le) hsum V₀ hV₀
    let N₁ := flaggedIsometryChannel p (fun j => (hp j).le) hsum V₁ hV₁
    let H : Fin m → Matrix (Fin dA) (Fin dA) ℂ := fun j => (V₀ j)ᴴ * V₁ j
    lowerAdapExponent N₀ N₁ = negLogEReal (flaggedCStar p H) ∧
    upperAdapExponent N₀ N₁ = negLogEReal (flaggedCStar p H) ∧
    (flaggedCStar p H = 0 ↔ flaggedMoment p H 2 = 0) := by
  intro N₀ N₁ H
  have hH_op : ∀ j, opNorm (H j) ≤ 1 := fun j => by
    rw [opNorm_le_iff zero_le_one]; intro x; rw [one_pow, one_mul]
    have hV1x : vecNormSq ((V₁ j).mulVec x) = vecNormSq x := by
      have h : (vecNormSq ((V₁ j).mulVec x) : ℂ) = (vecNormSq x : ℂ) := by
        rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hV₁ j, Matrix.one_mulVec]
      exact_mod_cast h
    have hV0_op : opNorm (V₀ j)ᴴ ≤ 1 := by
      rw [opNorm_conjTranspose, opNorm_le_iff zero_le_one]; intro y; rw [one_pow, one_mul]
      have h : (vecNormSq ((V₀ j).mulVec y) : ℂ) = (vecNormSq y : ℂ) := by
        rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hV₀ j, Matrix.one_mulVec]
      exact (by exact_mod_cast h : vecNormSq ((V₀ j).mulVec y) = vecNormSq y).le
    calc vecNormSq ((H j).mulVec x) = vecNormSq ((V₀ j)ᴴ.mulVec ((V₁ j).mulVec x)) := by
          dsimp [H]; rw [Matrix.mulVec_mulVec]
      _ ≤ opNorm (V₀ j)ᴴ ^ 2 * vecNormSq ((V₁ j).mulVec x) := vecNormSq_mulVec_le_opNorm _ _
      _ ≤ 1 ^ 2 * vecNormSq x := by rw [hV1x]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opNorm_nonneg _) hV0_op 2) (vecNormSq_nonneg x)
      _ = vecNormSq x := by ring
  have hconv := (flaggedIsometry_adaptive_converse hdA hm p hp hsum V₀ V₁ hV₀ hV₁).2
  have hach := flaggedIsometry_adaptive_achievability hdA hm p hp hsum V₀ V₁ hV₀ hV₁
  have hle : lowerAdapExponent N₀ N₁ ≤ upperAdapExponent N₀ N₁ := Filter.liminf_le_limsup
  exact ⟨le_antisymm (hle.trans hconv) hach, le_antisymm hconv (hach.trans hle),
    (appendixA_zero_test hdA p hp hsum H hH_op).1⟩

/-! ## Section 4: Theorem 2(b) — Parallel Exponent `ξ_par = -ln D_fl` under Hermitian Phase -/

/-- `n`-fold Kronecker power of a square matrix `M`. -/
def kronPower {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : (n : ℕ) → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ
  | 0 => 1
  | n + 1 => kronMat (kronPower M n) M

/-- Positive tensor witness: if `K ≥ d • 1` (`d ≥ 0`), then `K^{⊗ n} ≥ d^n • 1`. -/
lemma kronPower_posSemidef_ge {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hK : (K - (c : ℂ) • 1).PosSemidef) (n : ℕ) :
    (kronPower K n - ((c ^ n : ℝ) : ℂ) • (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ)).PosSemidef := by
  have hK_psd : K.PosSemidef := by
    have h := hK.add (Matrix.PosSemidef.smul Matrix.PosSemidef.one hc)
    simpa [sub_add_cancel] using h
  induction n with
  | zero =>
    simp only [kronPower, pow_zero, Complex.ofReal_one, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  | succ n ih =>
    have hsplit : kronPower K (n + 1) - ((c ^ (n + 1) : ℝ) : ℂ) • (1 : Matrix (Fin (d ^ (n + 1))) (Fin (d ^ (n + 1))) ℂ) =
        kronMat (kronPower K n - ((c ^ n : ℝ) : ℂ) • 1) K +
        ((c ^ n : ℝ) : ℂ) • kronMat (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ) (K - (c : ℂ) • 1) := by
      ext i j
      obtain ⟨a₁, b₁, rfl⟩ : ∃ a₁ b₁, i = (finProdFinEquiv (m := d ^ n) (n := d)) (a₁, b₁) :=
        ⟨((finProdFinEquiv (m := d ^ n) (n := d)).symm i).1,
         ((finProdFinEquiv (m := d ^ n) (n := d)).symm i).2,
         ((finProdFinEquiv (m := d ^ n) (n := d)).apply_symm_apply i).symm⟩
      obtain ⟨a₂, b₂, rfl⟩ : ∃ a₂ b₂, j = (finProdFinEquiv (m := d ^ n) (n := d)) (a₂, b₂) :=
        ⟨((finProdFinEquiv (m := d ^ n) (n := d)).symm j).1,
         ((finProdFinEquiv (m := d ^ n) (n := d)).symm j).2,
         ((finProdFinEquiv (m := d ^ n) (n := d)).apply_symm_apply j).symm⟩
      have hone : (1 : Matrix (Fin (d ^ n * d)) (Fin (d ^ n * d)) ℂ)
          (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂)) =
          (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ) a₁ a₂ * (1 : Matrix (Fin d) (Fin d) ℂ) b₁ b₂ := by
        rw [← kronMat_one (m := d ^ n) (n := d), kronMat_finProd]
      change (kronMat (kronPower K n) K - ((c ^ (n + 1) : ℝ) : ℂ) • (1 : Matrix (Fin (d ^ n * d)) (Fin (d ^ n * d)) ℂ))
          (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂)) =
        ((kronMat (kronPower K n - ((c ^ n : ℝ) : ℂ) • 1) K +
          ((c ^ n : ℝ) : ℂ) • kronMat (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ) (K - (c : ℂ) • 1)) :
          Matrix (Fin (d ^ n * d)) (Fin (d ^ n * d)) ℂ)
          (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂))
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        kronMat_finProd, hone]
      rw [pow_succ, Complex.ofReal_mul]; ring
    rw [hsplit]
    have h2 : (((c ^ n : ℝ) : ℂ) • kronMat (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ) (K - (c : ℂ) • 1)).PosSemidef := by
      exact Matrix.PosSemidef.smul (kronMat_posSemidef Matrix.PosSemidef.one hK)
        (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact pow_nonneg hc n,
          by simp only [Complex.zero_im, Complex.ofReal_im]⟩)
    exact (kronMat_posSemidef ih hK_psd).add h2

/-- Attainment of `flaggedDfl p H` over the compact set of density matrices `DensityMatrix dA`. -/
lemma exists_min_flaggedDfl {m dA : ℕ} (hdA : 0 < dA)
    (p : Fin m → ℝ) (hp : ∀ j, 0 < p j)
    (H : Fin m → Matrix (Fin dA) (Fin dA) ℂ) :
    ∃ ρstar : DensityMatrix dA,
      ∑ j : Fin m, p j * (flaggedR (H j) ρstar.mat) ^ 2 = flaggedDfl p H := by
  let D : Set (Matrix (Fin dA) (Fin dA) ℂ) := {M | M.PosSemidef ∧ M.trace = 1}
  have hD_closed : IsClosed D := by
    have htr : IsClosed {M : Matrix (Fin dA) (Fin dA) ℂ | M.trace = 1} :=
      isClosed_eq (continuous_finset_sum' _ _ fun i _ => continuous_apply_apply i i) continuous_const
    have hpsd : IsClosed {M : Matrix (Fin dA) (Fin dA) ℂ | M.PosSemidef} := by
      have heq : {M : Matrix (Fin dA) (Fin dA) ℂ | M.PosSemidef} =
          (⋂ i : Fin dA, ⋂ j : Fin dA, {M | star (M j i) = M i j}) ∩
          (⋂ x : Fin dA → ℂ, ({M | 0 ≤ (star x ⬝ᵥ M.mulVec x).re} ∩ {M | (star x ⬝ᵥ M.mulVec x).im = 0})) := by
        ext M; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
          Matrix.posSemidef_iff_dotProduct_mulVec, Complex.le_def, Complex.zero_re, Complex.zero_im]
        constructor
        · rintro ⟨hh, hq⟩
          exact ⟨fun i j => congrFun (congrFun hh.eq i) j, fun x => ⟨(hq x).1, (hq x).2.symm⟩⟩
        · rintro ⟨hh, hq⟩
          exact ⟨by ext i j; exact hh i j, fun x => ⟨(hq x).1, (hq x).2.symm⟩⟩
      rw [heq]
      have hentry : ∀ i j : Fin dA, Continuous (fun M : Matrix (Fin dA) (Fin dA) ℂ => M i j) :=
        fun i j => (continuous_apply j).comp (continuous_apply i)
      refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (continuous_star.comp (hentry j i)) (hentry i j)) ?_
      refine isClosed_iInter fun x => IsClosed.inter ?_ ?_
      · have hcont : Continuous (fun M : Matrix (Fin dA) (Fin dA) ℂ => (star x ⬝ᵥ M.mulVec x).re) := by
          have h1 : Continuous (fun M : Matrix (Fin dA) (Fin dA) ℂ => star x ⬝ᵥ M.mulVec x) := by
            have heq' : (fun M : Matrix (Fin dA) (Fin dA) ℂ => star x ⬝ᵥ M.mulVec x) =
                fun M => ∑ i : Fin dA, star (x i) * ∑ j : Fin dA, M i j * x j := by
              funext M; simp [dotProduct, Matrix.mulVec]
            rw [heq']
            exact continuous_finset_sum' _ _ fun i _ => continuous_const.mul
              (continuous_finset_sum' _ _ fun j _ => (hentry i j).mul continuous_const)
          exact Complex.continuous_re.comp h1
        exact isClosed_le continuous_const hcont
      · have hcont : Continuous (fun M : Matrix (Fin dA) (Fin dA) ℂ => (star x ⬝ᵥ M.mulVec x).im) := by
          have h1 : Continuous (fun M : Matrix (Fin dA) (Fin dA) ℂ => star x ⬝ᵥ M.mulVec x) := by
            have heq' : (fun M : Matrix (Fin dA) (Fin dA) ℂ => star x ⬝ᵥ M.mulVec x) =
                fun M => ∑ i : Fin dA, star (x i) * ∑ j : Fin dA, M i j * x j := by
              funext M; simp [dotProduct, Matrix.mulVec]
            rw [heq']
            exact continuous_finset_sum' _ _ fun i _ => continuous_const.mul
              (continuous_finset_sum' _ _ fun j _ => (hentry i j).mul continuous_const)
          exact Complex.continuous_im.comp h1
        exact isClosed_eq hcont continuous_const
    exact hpsd.inter htr
  have hD_bdd : Bornology.IsBounded D := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun M hM => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
    intro i j
    calc ‖M i j‖ ≤ traceNorm M := norm_entry_le_traceNorm M i j
      _ = 1 := by rw [traceNorm_posSemidef hM.1, hM.2, Complex.one_re]
  have hD_compact : IsCompact D := Metric.isCompact_of_isClosed_isBounded hD_closed hD_bdd
  let ρ0 : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) • 1
  have hD_ne : D.Nonempty := ⟨ρ0, Matrix.PosSemidef.smul Matrix.PosSemidef.one (by positivity),
    by simp [ρ0, Matrix.trace_smul, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdA)]⟩
  let obj : Matrix (Fin dA) (Fin dA) ℂ → ℝ := fun M => ∑ j : Fin m, p j * (flaggedR (H j) M) ^ 2
  have hobj_cont : Continuous obj := by
    have hentry : ∀ i j : Fin dA, Continuous (fun M : Matrix (Fin dA) (Fin dA) ℂ => M i j) :=
      fun i j => (continuous_apply j).comp (continuous_apply i)
    refine continuous_finset_sum' _ _ fun j _ => continuous_const.mul ?_
    have htr : (fun M : Matrix (Fin dA) (Fin dA) ℂ => (H j * M).trace) =
        fun M => ∑ a : Fin dA, ∑ b : Fin dA, H j a b * M b a := by
      funext M; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hcont_r : Continuous (fun M : Matrix (Fin dA) (Fin dA) ℂ => flaggedR (H j) M) := by
      have h1 : Continuous (fun M : Matrix (Fin dA) (Fin dA) ℂ => (H j * M).trace) := by
        rw [htr]
        exact continuous_finset_sum' _ _ fun a _ =>
          continuous_finset_sum' _ _ fun b _ => continuous_const.mul (hentry b a)
      exact continuous_norm.comp h1
    exact hcont_r.pow 2
  obtain ⟨Mstar, hMstar_mem, hMstar_min⟩ := hD_compact.exists_isMinOn hD_ne hobj_cont.continuousOn
  let ρstar : DensityMatrix dA := ⟨Mstar, hMstar_mem.1, hMstar_mem.2⟩
  refine ⟨ρstar, le_antisymm ?_ ?_⟩
  · unfold flaggedDfl
    have hne : { v : ℝ | ∃ ρ : DensityMatrix dA, v = ∑ j : Fin m, p j * (flaggedR (H j) ρ.mat) ^ 2 }.Nonempty :=
      ⟨_, ρstar, rfl⟩
    apply le_csInf hne
    rintro _ ⟨ρ, rfl⟩
    exact hMstar_min ⟨ρ.posSemidef, ρ.trace_one⟩
  · have hbdd : BddBelow { v : ℝ | ∃ ρ : DensityMatrix dA, v = ∑ j : Fin m, p j * (flaggedR (H j) ρ.mat) ^ 2 } := by
      refine ⟨0, ?_⟩; rintro _ ⟨ρ, rfl⟩; exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (sq_nonneg _)
    exact csInf_le hbdd ⟨ρstar, rfl⟩

private lemma kronMat_smul_left {m₁ n₁ m₂ n₂ : ℕ} (c : ℂ)
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    kronMat (c • A) B = c • kronMat A B := by
  ext i j
  obtain ⟨r₁, a₁, rfl⟩ : ∃ r₁ a₁, i = finProdFinEquiv (r₁, a₁) :=
    ⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2, (finProdFinEquiv.apply_symm_apply i).symm⟩
  obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, j = finProdFinEquiv (r₂, a₂) :=
    ⟨(finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2, (finProdFinEquiv.apply_symm_apply j).symm⟩
  simp [kronMat_finProd, mul_assoc]

private lemma kronMat_smul_right {m₁ n₁ m₂ n₂ : ℕ} (c : ℂ)
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    kronMat A (c • B) = c • kronMat A B := by
  ext i j
  obtain ⟨r₁, a₁, rfl⟩ : ∃ r₁ a₁, i = finProdFinEquiv (r₁, a₁) :=
    ⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2, (finProdFinEquiv.apply_symm_apply i).symm⟩
  obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, j = finProdFinEquiv (r₂, a₂) :=
    ⟨(finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2, (finProdFinEquiv.apply_symm_apply j).symm⟩
  simp [kronMat_finProd]; ring

/-- Helper for `theorem2_b`: branch decomposition of `channelPower N_b k` over `Fin (m ^ k)`. -/
private lemma flaggedIsometry_pow_branch {m dA dE : ℕ}
    (p : Fin m → ℝ) (hp : ∀ j, 0 < p j) (hsum : ∑ j : Fin m, p j = 1)
    (V₀ V₁ : Fin m → Matrix (Fin dE) (Fin dA) ℂ)
    (hV₀ : ∀ j, (V₀ j)ᴴ * V₀ j = 1) (hV₁ : ∀ j, (V₁ j)ᴴ * V₁ j = 1)
    (θ : Fin m → ℂ) (hθ_norm : ∀ j, ‖θ j‖ = 1)
    (h : Fin m → ℝ) (D : ℝ) (hD_eq : ∑ j : Fin m, p j * (h j) ^ 2 = D)
    (k : ℕ) :
    let N₀ := flaggedIsometryChannel p (fun j => (hp j).le) hsum V₀ hV₀
    let N₁ := flaggedIsometryChannel p (fun j => (hp j).le) hsum V₁ hV₁
    let Htilde : Fin m → Matrix (Fin dA) (Fin dA) ℂ := fun j => θ j • ((V₀ j)ᴴ * V₁ j)
    let K : Matrix (Fin dA) (Fin dA) ℂ := ∑ j : Fin m, ((p j * h j : ℝ) : ℂ) • Htilde j
    ∃ (pK : Fin (m ^ k) → ℝ) (hK : Fin (m ^ k) → ℝ)
      (HK : Fin (m ^ k) → Matrix (Fin (dA ^ k)) (Fin (dA ^ k)) ℂ)
      (C₀ C₁ : Fin (m ^ k) → QuantumChannel (dA ^ k) ((m * dE) ^ k))
      (e0 : Fin (m ^ k) ≃ Fin (channelPower N₀ k).numKraus)
      (e1 : Fin (m ^ k) ≃ Fin (channelPower N₁ k).numKraus),
      (∀ ω, 0 ≤ pK ω) ∧ (∑ ω, pK ω = 1) ∧
      (∑ ω, pK ω * (hK ω) ^ 2 = D ^ k) ∧
      (∑ ω, ((pK ω * hK ω : ℝ) : ℂ) • HK ω = kronPower K k) ∧
      (∀ ω, (C₀ ω).numKraus = 1 ∧ (C₁ ω).numKraus = 1) ∧
      (∀ ω (h0 : 0 < (C₀ ω).numKraus) (h1 : 0 < (C₁ ω).numKraus),
        (channelPower N₀ k).kraus (e0 ω) = (Real.sqrt (pK ω) : ℂ) • (C₀ ω).kraus ⟨0, h0⟩ ∧
        (channelPower N₁ k).kraus (e1 ω) = (Real.sqrt (pK ω) : ℂ) • (C₁ ω).kraus ⟨0, h1⟩ ∧
        ∃ θω : ℂ, ‖θω‖ = 1 ∧ θω • (((C₀ ω).kraus ⟨0, h0⟩)ᴴ * (C₁ ω).kraus ⟨0, h1⟩) = HK ω) := by
  intro N₀ N₁ Htilde K
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => idChannel (dA ^ 0), fun _ => idChannel (dA ^ 0),
      finCongr (by simp [channelPower, idChannel]), finCongr (by simp [channelPower, idChannel]),
      fun _ => zero_le_one,
      by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_nsmul],
      by simp only [one_pow, mul_one, pow_zero]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_nsmul],
      by rw [Finset.sum_eq_single ⟨0, by simp⟩]
         · simp only [mul_one, Complex.ofReal_one, one_smul]; rfl
         · intro ω _ hω; exfalso; apply hω; apply Fin.ext; exact Nat.lt_one_iff.mp (by simpa using ω.2)
         · intro h0; exact absurd (Finset.mem_univ _) h0,
      fun _ => ⟨rfl, rfl⟩,
      fun _ _ _ => ⟨by simp only [channelPower, idChannel, Real.sqrt_one, Complex.ofReal_one]; erw [one_smul]; rfl,
        by simp only [channelPower, idChannel, Real.sqrt_one, Complex.ofReal_one]; erw [one_smul]; rfl,
        ⟨1, norm_one, by simp only [idChannel]; erw [one_smul, Matrix.conjTranspose_one, Matrix.one_mul]⟩⟩⟩
  | succ k ih =>
    obtain ⟨pK, hK, HK, C₀, C₁, e0, e1, hpK, hpK_sum, hD_k, hK_sum, hCnum, hCkraus⟩ := ih
    let B₀ : Fin m → QuantumChannel dA (m * dE) := fun j =>
      { numKraus := 1
        kraus := fun _ => Matrix.of fun x i => let px := finProdFinEquiv.symm x; if px.1 = j then V₀ j px.2 i else 0
        tracePreserving := by
          ext a b; simp only [Matrix.sum_apply, Fin.sum_univ_one, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single j]
          · have h' := congrFun (congrFun (hV₀ j) a) b
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h'; simpa using h'
          · intro j' _ hj'; apply Finset.sum_eq_zero; intro e _; rw [Equiv.symm_apply_apply]; simp [hj']
          · intro h0; exact absurd (Finset.mem_univ _) h0 }
    let B₁ : Fin m → QuantumChannel dA (m * dE) := fun j =>
      { numKraus := 1
        kraus := fun _ => Matrix.of fun x i => let px := finProdFinEquiv.symm x; if px.1 = j then V₁ j px.2 i else 0
        tracePreserving := by
          ext a b; simp only [Matrix.sum_apply, Fin.sum_univ_one, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single j]
          · have h' := congrFun (congrFun (hV₁ j) a) b
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h'; simpa using h'
          · intro j' _ hj'; apply Finset.sum_eq_zero; intro e _; rw [Equiv.symm_apply_apply]; simp [hj']
          · intro h0; exact absurd (Finset.mem_univ _) h0 }
    let eI : Fin (m ^ k) × Fin m ≃ Fin (m ^ (k + 1)) := finProdFinEquiv
    let p' : Fin (m ^ (k + 1)) → ℝ := fun idx => let q := eI.symm idx; pK q.1 * p q.2
    let h' : Fin (m ^ (k + 1)) → ℝ := fun idx => let q := eI.symm idx; hK q.1 * h q.2
    let H' : Fin (m ^ (k + 1)) → Matrix (Fin (dA ^ (k + 1))) (Fin (dA ^ (k + 1))) ℂ := fun idx =>
      let q := eI.symm idx; kronMat (HK q.1) (Htilde q.2)
    let C₀' : Fin (m ^ (k + 1)) → QuantumChannel (dA ^ (k + 1)) ((m * dE) ^ (k + 1)) := fun idx =>
      let q := eI.symm idx; tensorChannel (C₀ q.1) (B₀ q.2)
    let C₁' : Fin (m ^ (k + 1)) → QuantumChannel (dA ^ (k + 1)) ((m * dE) ^ (k + 1)) := fun idx =>
      let q := eI.symm idx; tensorChannel (C₁ q.1) (B₁ q.2)
    let e0' : Fin (m ^ (k + 1)) ≃ Fin (channelPower N₀ (k + 1)).numKraus :=
      (eI.symm.trans (e0.prodCongr (Equiv.refl (Fin m)))).trans finProdFinEquiv
    let e1' : Fin (m ^ (k + 1)) ≃ Fin (channelPower N₁ (k + 1)).numKraus :=
      (eI.symm.trans (e1.prodCongr (Equiv.refl (Fin m)))).trans finProdFinEquiv
    refine ⟨p', h', H', C₀', C₁', e0', e1',
      fun idx => mul_nonneg (hpK _) (hp _).le,
      by rw [← Equiv.sum_comp eI, Fintype.sum_prod_type]; simp_rw [p', Equiv.symm_apply_apply, ← Finset.mul_sum, hsum, mul_one, hpK_sum],
      ?_, ?_,
      fun idx => ⟨by simp [C₀', tensorChannel, (hCnum _).1, B₀], by simp [C₁', tensorChannel, (hCnum _).2, B₁]⟩,
      ?_⟩
    · conv_rhs => rw [pow_succ, ← hD_k, ← hD_eq]
      rw [← Equiv.sum_comp eI, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by
        dsimp only [p', h']; rw [Equiv.symm_apply_apply]; ring
    · rw [← Equiv.sum_comp eI, Fintype.sum_prod_type]
      have hterm : ∀ ω j, ((p' (eI (ω, j)) * h' (eI (ω, j)) : ℝ) : ℂ) • H' (eI (ω, j)) =
          kronMat (((pK ω * hK ω : ℝ) : ℂ) • HK ω) (((p j * h j : ℝ) : ℂ) • Htilde j) := fun ω j => by
        ext u v
        obtain ⟨r₁, a₁, rfl⟩ : ∃ r₁ a₁, u = (finProdFinEquiv (m := dA ^ k) (n := dA)) (r₁, a₁) :=
          ⟨((finProdFinEquiv (m := dA ^ k) (n := dA)).symm u).1, ((finProdFinEquiv (m := dA ^ k) (n := dA)).symm u).2,
           ((finProdFinEquiv (m := dA ^ k) (n := dA)).apply_symm_apply u).symm⟩
        obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, v = (finProdFinEquiv (m := dA ^ k) (n := dA)) (r₂, a₂) :=
          ⟨((finProdFinEquiv (m := dA ^ k) (n := dA)).symm v).1, ((finProdFinEquiv (m := dA ^ k) (n := dA)).symm v).2,
           ((finProdFinEquiv (m := dA ^ k) (n := dA)).apply_symm_apply v).symm⟩
        dsimp only [p', h', H']; rw [Equiv.symm_apply_apply]
        erw [Matrix.smul_apply, kronMat_finProd, kronMat_finProd]
        simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      simp_rw [hterm]
      change ∑ ω : Fin (m ^ k), ∑ j : Fin m, kronMat (((pK ω * hK ω : ℝ) : ℂ) • HK ω) (((p j * h j : ℝ) : ℂ) • Htilde j) =
        kronMat (kronPower K k) K
      have hsr : ∀ ω, ∑ j : Fin m, kronMat (((pK ω * hK ω : ℝ) : ℂ) • HK ω) (((p j * h j : ℝ) : ℂ) • Htilde j) =
          kronMat (((pK ω * hK ω : ℝ) : ℂ) • HK ω) K := fun ω => (kronMat_sum_right _ _ _).symm
      simp_rw [hsr]
      rw [← kronMat_sum_left, hK_sum]
    · intro idx h0 h1
      let q := eI.symm idx
      have h0k : 0 < (C₀ q.1).numKraus := by rw [(hCnum q.1).1]; exact one_pos
      have h1k : 0 < (C₁ q.1).numKraus := by rw [(hCnum q.1).2]; exact one_pos
      obtain ⟨hk0, hk1, θω, hθω_n, hθω_eq⟩ := hCkraus q.1 h0k h1k
      have hidx0 : finProdFinEquiv.symm (⟨0, h0⟩ : Fin ((C₀ q.1).numKraus * (B₀ q.2).numKraus)) = (⟨0, h0k⟩, 0) := by
        ext <;> simp [finProdFinEquiv]
      have hidx1 : finProdFinEquiv.symm (⟨0, h1⟩ : Fin ((C₁ q.1).numKraus * (B₁ q.2).numKraus)) = (⟨0, h1k⟩, 0) := by
        ext <;> simp [finProdFinEquiv]
      have hN0_j : N₀.kraus q.2 = (Real.sqrt (p q.2) : ℂ) • (B₀ q.2).kraus 0 := by
        ext x i; simp only [N₀, flaggedIsometryChannel, B₀, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      have hN1_j : N₁.kraus q.2 = (Real.sqrt (p q.2) : ℂ) • (B₁ q.2).kraus 0 := by
        ext x i; simp only [N₁, flaggedIsometryChannel, B₁, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      refine ⟨?_, ?_, ?_⟩
      · have he0_val : finProdFinEquiv.symm (e0' idx) = (e0 q.1, q.2) := by
          dsimp only [e0', q]; erw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
        simp only [channelPower, tensorChannel, C₀', hidx0, p']
        erw [he0_val]
        dsimp only [q]
        rw [hk0, hN0_j, kronMat_smul_left, kronMat_smul_right, smul_smul, ← Complex.ofReal_mul,
          ← Real.sqrt_mul (hpK q.1)]; rfl
      · have he1_val : finProdFinEquiv.symm (e1' idx) = (e1 q.1, q.2) := by
          dsimp only [e1', q]; erw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
        simp only [channelPower, tensorChannel, C₁', hidx1, p']
        erw [he1_val]
        dsimp only [q]
        rw [hk1, hN1_j, kronMat_smul_left, kronMat_smul_right, smul_smul, ← Complex.ofReal_mul,
          ← Real.sqrt_mul (hpK q.1)]; rfl
      · refine ⟨θω * θ q.2, by rw [norm_mul, hθω_n, hθ_norm, mul_one], ?_⟩
        have hBprod : ((B₀ q.2).kraus 0)ᴴ * (B₁ q.2).kraus 0 = (V₀ q.2)ᴴ * V₁ q.2 := by
          ext a b; simp only [B₀, B₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single q.2]
          · simp
          · intro j' _ hj'; apply Finset.sum_eq_zero; intro e _; rw [Equiv.symm_apply_apply]; simp [hj']
          · intro h0'; exact absurd (Finset.mem_univ _) h0'
        simp only [C₀', C₁', tensorChannel, hidx0, hidx1]
        change (θω * θ q.2) • ((kronMat ((C₀ q.1).kraus ⟨0, h0k⟩) ((B₀ q.2).kraus 0))ᴴ *
          kronMat ((C₁ q.1).kraus ⟨0, h1k⟩) ((B₁ q.2).kraus 0)) =
          kronMat (HK q.1) (Htilde q.2)
        rw [kronMat_conjTranspose, kronMat_mul, hBprod, mul_smul, ← kronMat_smul_right, ← kronMat_smul_left, hθω_eq]

set_option maxHeartbeats 800000 in
/-- **Theorem 2(b) (`thm:flagged`, Eq. 21)**:
    If each `H_j = V_{0,j}† V_{1,j}` is Hermitian up to a scalar phase (`∃ θ_j, ‖θ_j‖ = 1 ∧ (θ_j • H_j).IsHermitian`),
    then the parallel Chernoff limit exists and equals `-ln D_fl`, and
    `ξ_adap = ξ_par ↔ c_2 = D_fl`. -/
theorem theorem2_b {m dA dE : ℕ} (hdA : 0 < dA) (hm : 0 < m)
    (p : Fin m → ℝ) (hp : ∀ j, 0 < p j) (hsum : ∑ j : Fin m, p j = 1)
    (V₀ V₁ : Fin m → Matrix (Fin dE) (Fin dA) ℂ)
    (hV₀ : ∀ j, (V₀ j)ᴴ * V₀ j = 1) (hV₁ : ∀ j, (V₁ j)ᴴ * V₁ j = 1)
    (hHermPhase : ∃ θ : Fin m → ℂ, (∀ j, ‖θ j‖ = 1) ∧ ∀ j, (θ j • ((V₀ j)ᴴ * V₁ j)).IsHermitian) :
    let N₀ := flaggedIsometryChannel p (fun j => (hp j).le) hsum V₀ hV₀
    let N₁ := flaggedIsometryChannel p (fun j => (hp j).le) hsum V₁ hV₁
    let H : Fin m → Matrix (Fin dA) (Fin dA) ℂ := fun j => (V₀ j)ᴴ * V₁ j
    lowerParExponent N₀ N₁ = negLogEReal (flaggedDfl p H) ∧
    upperParExponent N₀ N₁ = negLogEReal (flaggedDfl p H) ∧
    (lowerAdapExponent N₀ N₁ = lowerParExponent N₀ N₁ ↔ flaggedMoment p H 2 = flaggedDfl p H) := by
  intro N₀ N₁ H
  obtain ⟨θ, hθ_norm, hθ_herm⟩ := hHermPhase
  let Htilde : Fin m → Matrix (Fin dA) (Fin dA) ℂ := fun j => θ j • H j
  have hH_op : ∀ j, opNorm (H j) ≤ 1 := fun j => by
    rw [opNorm_le_iff zero_le_one]; intro x; rw [one_pow, one_mul]
    have hV1x : vecNormSq ((V₁ j).mulVec x) = vecNormSq x := by
      have h : (vecNormSq ((V₁ j).mulVec x) : ℂ) = (vecNormSq x : ℂ) := by
        rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hV₁ j, Matrix.one_mulVec]
      exact_mod_cast h
    have hV0_op : opNorm (V₀ j)ᴴ ≤ 1 := by
      rw [opNorm_conjTranspose, opNorm_le_iff zero_le_one]; intro y; rw [one_pow, one_mul]
      have h : (vecNormSq ((V₀ j).mulVec y) : ℂ) = (vecNormSq y : ℂ) := by
        rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hV₀ j, Matrix.one_mulVec]
      exact (by exact_mod_cast h : vecNormSq ((V₀ j).mulVec y) = vecNormSq y).le
    calc vecNormSq ((H j).mulVec x) = vecNormSq ((V₀ j)ᴴ.mulVec ((V₁ j).mulVec x)) := by
          dsimp [H]; rw [Matrix.mulVec_mulVec]
      _ ≤ opNorm (V₀ j)ᴴ ^ 2 * vecNormSq ((V₁ j).mulVec x) := vecNormSq_mulVec_le_opNorm _ _
      _ ≤ 1 ^ 2 * vecNormSq x := by rw [hV1x]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opNorm_nonneg _) hV0_op 2) (vecNormSq_nonneg x)
      _ = vecNormSq x := by ring
  have hr_tilde : ∀ j (X : Matrix (Fin dA) (Fin dA) ℂ), flaggedR (Htilde j) X = flaggedR (H j) X := fun j X => by
    simp only [flaggedR, Htilde, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, hθ_norm j, one_mul]
  -- Step 1: Minimizer `ρstar` of `D_fl` and positive witness `K ≥ D_fl • 1`
  obtain ⟨ρstar, hρstar⟩ := exists_min_flaggedDfl hdA p hp H
  have hDfl_nonneg : 0 ≤ flaggedDfl p H := by
    rw [← hρstar]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (sq_nonneg _)
  have htr_real : ∀ (A B : Matrix (Fin dA) (Fin dA) ℂ), A.IsHermitian → B.IsHermitian →
      (A * B).trace = (((A * B).trace.re : ℝ) : ℂ) := fun A B hA hB => by
    have hconj : star (A * B).trace = (A * B).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him
      simp [show (A * B).trace.im = 0 by linarith]
  let h : Fin m → ℝ := fun j => (Htilde j * ρstar.mat).trace.re
  have hh_sq : ∀ j, (h j) ^ 2 = (flaggedR (H j) ρstar.mat) ^ 2 := fun j => by
    rw [← hr_tilde j ρstar.mat, flaggedR, htr_real (Htilde j) ρstar.mat (hθ_herm j) ρstar.posSemidef.isHermitian,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hDfl_eq : ∑ j : Fin m, p j * (h j) ^ 2 = flaggedDfl p H := by
    rw [← hρstar]; exact Finset.sum_congr rfl fun j _ => by rw [hh_sq j]
  let K : Matrix (Fin dA) (Fin dA) ℂ := ∑ j : Fin m, ((p j * h j : ℝ) : ℂ) • Htilde j
  have hK_herm : K.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hθ_herm j).eq]
  have hK_ge : (K - (flaggedDfl p H : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ)).PosSemidef := by
    -- First-order optimality: for every state `σ`, `Tr(K σ).re ≥ D_fl`
    have hfo : ∀ σ : DensityMatrix dA, flaggedDfl p H ≤ (K * σ.mat).trace.re := by
      intro σ
      let Δ := σ.mat - ρstar.mat
      let a : ℝ := ∑ j : Fin m, p j * h j * (Htilde j * Δ).trace.re
      let b : ℝ := ∑ j : Fin m, p j * ((Htilde j * Δ).trace.re) ^ 2
      have hquad : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ 2 * t * a + t ^ 2 * b := by
        intro t ht0 ht1
        let ρt : DensityMatrix dA :=
          { mat := ((1 - t : ℝ) : ℂ) • ρstar.mat + (t : ℂ) • σ.mat
            posSemidef := (Matrix.PosSemidef.smul ρstar.posSemidef
                (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; linarith,
                  by simp only [Complex.zero_im, Complex.ofReal_im]⟩)).add
              (Matrix.PosSemidef.smul σ.posSemidef
                (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact ht0,
                  by simp only [Complex.zero_im, Complex.ofReal_im]⟩))
            trace_one := by
              rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρstar.trace_one, σ.trace_one,
                smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add]
              simp }
        have hmin : flaggedDfl p H ≤ ∑ j : Fin m, p j * (flaggedR (H j) ρt.mat) ^ 2 :=
          csInf_le ⟨0, by rintro _ ⟨ρ', rfl⟩; exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (sq_nonneg _)⟩ ⟨ρt, rfl⟩
        have hval : ∑ j : Fin m, p j * (flaggedR (H j) ρt.mat) ^ 2 = flaggedDfl p H + 2 * t * a + t ^ 2 * b := by
          have hterm : ∀ j, (flaggedR (H j) ρt.mat) ^ 2 = (h j + t * (Htilde j * Δ).trace.re) ^ 2 := fun j => by
            rw [← hr_tilde j ρt.mat, flaggedR, htr_real (Htilde j) ρt.mat (hθ_herm j) ρt.posSemidef.isHermitian,
              Complex.norm_real, Real.norm_eq_abs, sq_abs]
            congr 1
            have hlin : ρt.mat = ρstar.mat + (t : ℂ) • Δ := by
              ext x y; simp [ρt, Δ]; ring
            rw [hlin, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
              Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          simp_rw [hterm]
          rw [← hDfl_eq]
          dsimp [a, b]
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have ha_nonneg : 0 ≤ a := by
        by_contra hlt; push Not at hlt
        have hb_nonneg : 0 ≤ b := Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (sq_nonneg _)
        let t := min 1 (-a / (b + 1))
        have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
        have ht1 : t ≤ 1 := min_le_left _ _
        have ht_le : t ≤ -a / (b + 1) := min_le_right _ _
        have htb : t * (b + 1) ≤ -a := (le_div_iff₀ (by linarith)).mp ht_le
        have hq := hquad t ht0.le ht1
        nlinarith
      have hKa : (K * Δ).trace.re = a := by
        simp only [K, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, a]
      have hKρ : (K * ρstar.mat).trace.re = flaggedDfl p H := by
        rw [← hDfl_eq]
        simp only [K, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hsub : (K * Δ).trace.re = (K * σ.mat).trace.re - (K * ρstar.mat).trace.re := by
        simp [Δ, Matrix.mul_sub, Matrix.trace_sub]
      linarith
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.sub hK_herm (by simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]), fun z => ?_⟩
    have hreal_qf : (star z ⬝ᵥ (K - (flaggedDfl p H : ℂ) • 1).mulVec z).im = 0 := by
      have hh : (K - (flaggedDfl p H : ℂ) • 1).IsHermitian :=
        Matrix.IsHermitian.sub hK_herm (by simp [Matrix.IsHermitian, Matrix.conjTranspose_smul])
      have hconj : star (star z ⬝ᵥ (K - (flaggedDfl p H : ℂ) • 1).mulVec z) =
          star z ⬝ᵥ (K - (flaggedDfl p H : ℂ) • 1).mulVec z := by
        change star (vecInner z ((K - (flaggedDfl p H : ℂ) • 1).mulVec z)) = _
        rw [← vecInner_conj_symm, vecInner_mulVec_left, hh.eq, star_star]; rfl
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him; linarith
    rw [RCLike.nonneg_iff]
    refine ⟨?_, by simpa [RCLike.im_to_complex] using hreal_qf⟩
    rw [RCLike.re_to_complex]
    by_cases hz : vecNormSq z = 0
    · rw [vecNormSq_eq_zero_iff.mp hz]; simp
    · have hz_pos : 0 < vecNormSq z := lt_of_le_of_ne (vecNormSq_nonneg z) (Ne.symm hz)
      let u : Fin dA → ℂ := fun i => ((1 / Real.sqrt (vecNormSq z) : ℝ) : ℂ) * z i
      have hu : vecNormSq u = 1 := by
        have hterm : ∀ i, ‖u i‖ ^ 2 = (vecNormSq z)⁻¹ * ‖z i‖ ^ 2 := fun i => by
          simp only [u, norm_mul, mul_pow, Complex.norm_real, one_div]
          rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hz_pos.le]
        have hsum : vecNormSq u = (vecNormSq z)⁻¹ * vecNormSq z := by
          change ∑ i, ‖u i‖ ^ 2 = (vecNormSq z)⁻¹ * ∑ i, ‖z i‖ ^ 2; simp_rw [hterm, ← Finset.mul_sum]
        rw [hsum, inv_mul_cancel₀ hz_pos.ne']
      have hge_u := hfo (pureState u hu)
      have htr_u : (K * (pureState u hu).mat).trace = vecInner u (K.mulVec u) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState, vecOuter, Matrix.of_apply,
          vecInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hqf_u : (star z ⬝ᵥ (K - (flaggedDfl p H : ℂ) • 1).mulVec z).re =
          vecNormSq z * ((vecInner u (K.mulVec u)).re - flaggedDfl p H) := by
        have hz_eq : z = (Real.sqrt (vecNormSq z) : ℂ) • u := by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, u, ← mul_assoc, ← Complex.ofReal_mul,
            mul_one_div_cancel (Real.sqrt_ne_zero'.mpr hz_pos), Complex.ofReal_one, one_mul]
        change (vecInner z ((K - (flaggedDfl p H : ℂ) • 1).mulVec z)).re = _
        conv_lhs => rw [hz_eq]
        rw [Matrix.mulVec_smul, vecInner_smul_left, vecInner_smul_right,
          Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecInner_sub_right,
          vecInner_smul_right, vecInner_self, hu, Complex.ofReal_one, mul_one]
        have hsq : star (Real.sqrt (vecNormSq z) : ℂ) * (Real.sqrt (vecNormSq z) : ℂ) = (vecNormSq z : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hz_pos.le]
        rw [← mul_assoc, hsq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.sub_re, Complex.ofReal_re]
      rw [hqf_u, ← htr_u]
      exact mul_nonneg hz_pos.le (by linarith)
  -- Step 2: Parallel achievability `negLogEReal D_fl ≤ lowerParExponent N₀ N₁` (i.i.d. purifications of `ρstar`)
  have hpar_ach : negLogEReal (flaggedDfl p H) ≤ lowerParExponent N₀ N₁ := by
    let S := CFC.sqrt ρstar.mat
    have hS_sq : S * Sᴴ = ρstar.mat := by
      rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρstar.mat)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self ρstar.mat (Matrix.nonneg_iff_posSemidef.mpr ρstar.posSemidef)]
    let u0 : Fin (dA * dA) → ℂ := fun idx => let p' := finProdFinEquiv.symm idx; S p'.2 p'.1
    have hpt0 : partialTraceA (vecOuter u0 u0) = ρstar.mat := by
      ext a b; rw [← hS_sq]
      simp only [partialTraceA, vecOuter, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun r _ => by
        rw [finProdFinEquiv_eq_mk, finProdFinEquiv_eq_mk]; simp only [u0, Equiv.symm_apply_apply]
    have hu0 : vecNormSq u0 = 1 := by
      have htr : (partialTraceA (vecOuter u0 u0)).trace = (vecNormSq u0 : ℂ) := by rw [partialTraceA_vecOuter_trace, vecInner_self]
      rw [hpt0, ρstar.trace_one] at htr; exact_mod_cast htr.symm
    -- Show `∀ n, parallelError N₀ N₁ n ≤ (1/2) * D_fl^n` via `parallelError_le_iid` and block-diagonal output of `id ⊗ N_b`
    have hpe_ub : ∀ n : ℕ, parallelError N₀ N₁ n ≤ (1 / 2 : ℝ) * (flaggedDfl p H) ^ n := by
      intro n
      -- Build pure vectors `u_j, v_j : Fin (dA * dE) → ℂ` for each `j : Fin m`
      let u1 : Fin m → (Fin (dA * dE) → ℂ) := fun j => (kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) (V₀ j)).mulVec u0
      let v1 : Fin m → (Fin (dA * dE) → ℂ) := fun j => (kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) (V₁ j)).mulVec u0
      have hu1 : ∀ j, vecNormSq (u1 j) = 1 := fun j => by
        have h1 : (vecNormSq (u1 j) : ℂ) = 1 := by
          rw [← vecInner_self]; dsimp [u1]
          rw [vecInner_mulVec_left, Matrix.mulVec_mulVec, kronMat_conjTranspose, Matrix.conjTranspose_one,
            kronMat_mul, Matrix.one_mul, hV₀ j, kronMat_one, Matrix.one_mulVec, vecInner_self, hu0, Complex.ofReal_one]
        exact_mod_cast h1
      have hv1 : ∀ j, vecNormSq (v1 j) = 1 := fun j => by
        have h1 : (vecNormSq (v1 j) : ℂ) = 1 := by
          rw [← vecInner_self]; dsimp [v1]
          rw [vecInner_mulVec_left, Matrix.mulVec_mulVec, kronMat_conjTranspose, Matrix.conjTranspose_one,
            kronMat_mul, Matrix.one_mul, hV₁ j, kronMat_one, Matrix.one_mulVec, vecInner_self, hu0, Complex.ofReal_one]
        exact_mod_cast h1
      have hinner1 : ∀ j, ‖vecInner (u1 j) (v1 j)‖ = flaggedR (H j) ρstar.mat := fun j => by
        have h1 : vecInner (u1 j) (v1 j) = (H j * ρstar.mat).trace := by
          rw [← hpt0]; dsimp [u1, v1]
          rw [vecInner_mulVec_left, Matrix.mulVec_mulVec, kronMat_conjTranspose, Matrix.conjTranspose_one,
            kronMat_mul, Matrix.one_mul]
          simp only [vecInner, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
            partialTraceA, vecOuter, Matrix.of_apply, H]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          have hlhs : ∑ r : Fin dA, ∑ a₁ : Fin dA,
              star (u0 (finProdFinEquiv (r, a₁))) *
                ∑ x : Fin (dA * dA), kronMat 1 ((V₀ j)ᴴ * V₁ j) (finProdFinEquiv (r, a₁)) x * u0 x =
              ∑ r : Fin dA, ∑ a₁ : Fin dA, ∑ a₂ : Fin dA,
                star (u0 (finProdFinEquiv (r, a₁))) * (((V₀ j)ᴴ * V₁ j) a₁ a₂ * u0 (finProdFinEquiv (r, a₂))) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a₁ _ => ?_
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r]
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => by
                rw [kronMat_finProd, Matrix.one_apply_eq, one_mul]
            · intro r' _ hr'; apply Finset.sum_eq_zero; intro a₂ _
              rw [kronMat_finProd, Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          rw [hlhs]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.mul_apply, finProdFinEquiv_eq_mk r a₂, finProdFinEquiv_eq_mk r a₁]; ring
        rw [h1]; rfl
      -- Output of `idTensorChannel dA N_b` on `pureState u0 hu0` is reindexed `blockDiagMat (fun j => p j • |u1 j⟩⟨u1 j|)`
      let e1 : Fin (m * (dA * dE)) ≃ Fin (dA * (m * dE)) :=
        (finProdFinEquiv.symm.trans
          (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
            ((Equiv.prodAssoc _ _ _).symm.trans
              (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans
                ((Equiv.prodAssoc _ _ _).trans
                  ((Equiv.refl _).prodCongr finProdFinEquiv)))))).trans finProdFinEquiv
      have hout1 : ∀ (V : Fin m → Matrix (Fin dE) (Fin dA) ℂ) (hV : ∀ j, (V j)ᴴ * V j = 1),
          Matrix.submatrix (applyDensity (idTensorChannel dA (flaggedIsometryChannel p (fun j => (hp j).le) hsum V hV)) (pureState u0 hu0)).mat e1 e1 =
          blockDiagMat (fun j => (p j : ℂ) • vecOuter ((kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) (V j)).mulVec u0)
                                                       ((kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) (V j)).mulVec u0)) := by
        intro V hV
        ext x y
        obtain ⟨j₁, r₁e₁, rfl⟩ : ∃ j₁ r₁e₁, x = finProdFinEquiv (j₁, r₁e₁) :=
          ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
        obtain ⟨r₁, e₁', rfl⟩ : ∃ r₁ e₁', r₁e₁ = finProdFinEquiv (r₁, e₁') :=
          ⟨(finProdFinEquiv.symm r₁e₁).1, (finProdFinEquiv.symm r₁e₁).2, (finProdFinEquiv.apply_symm_apply r₁e₁).symm⟩
        obtain ⟨j₂, r₂e₂, rfl⟩ : ∃ j₂ r₂e₂, y = finProdFinEquiv (j₂, r₂e₂) :=
          ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
        obtain ⟨r₂, e₂', rfl⟩ : ∃ r₂ e₂', r₂e₂ = finProdFinEquiv (r₂, e₂') :=
          ⟨(finProdFinEquiv.symm r₂e₂).1, (finProdFinEquiv.symm r₂e₂).2, (finProdFinEquiv.apply_symm_apply r₂e₂).symm⟩
        have he11 : e1 (finProdFinEquiv (j₁, finProdFinEquiv (r₁, e₁'))) = finProdFinEquiv (r₁, finProdFinEquiv (j₁, e₁')) := by simp [e1]
        have he12 : e1 (finProdFinEquiv (j₂, finProdFinEquiv (r₂, e₂'))) = finProdFinEquiv (r₂, finProdFinEquiv (j₂, e₂')) := by simp [e1]
        simp only [Matrix.submatrix_apply, he11, he12, applyDensity, QuantumChannel.applyMat, idTensorChannel,
          flaggedIsometryChannel, pureState, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          vecOuter, Matrix.of_apply, blockDiagMat, Equiv.symm_apply_apply, Matrix.smul_apply, smul_eq_mul]
        have hmul_u : ∀ j r e',
            ((kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) (V j)).mulVec u0) (finProdFinEquiv (r, e')) =
            ∑ a : Fin dA, V j e' a * u0 (finProdFinEquiv (r, a)) := fun j r e' => by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r]
          · refine Finset.sum_congr rfl fun a _ => by rw [kronMat_finProd, Matrix.one_apply_eq, one_mul]
          · intro r' _ hr'; apply Finset.sum_eq_zero; intro a _
            rw [kronMat_finProd, Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        have hterm : ∀ j : Fin m,
            ∑ x' : Fin (dA * dA),
              (∑ y' : Fin (dA * dA),
                kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ)
                  (Matrix.of fun (z : Fin (m * dE)) (a : Fin dA) =>
                    let pz := finProdFinEquiv.symm z
                    if pz.1 = j then (Real.sqrt (p j) : ℂ) * V j pz.2 a else 0)
                  (finProdFinEquiv (r₁, finProdFinEquiv (j₁, e₁'))) y' *
                (u0 y' * star (u0 x'))) *
              star (kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ)
                (Matrix.of fun (z : Fin (m * dE)) (a : Fin dA) =>
                  let pz := finProdFinEquiv.symm z
                  if pz.1 = j then (Real.sqrt (p j) : ℂ) * V j pz.2 a else 0)
                (finProdFinEquiv (r₂, finProdFinEquiv (j₂, e₂'))) x') =
            if j₁ = j ∧ j₂ = j then
              (p j : ℂ) * ((∑ a₁, V j e₁' a₁ * u0 (finProdFinEquiv (r₁, a₁))) *
                star (∑ a₂, V j e₂' a₂ * u0 (finProdFinEquiv (r₂, a₂))))
            else 0 := fun j => by
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
          · have hinner_a2 : ∀ a₂ : Fin dA,
                ∑ y' : Fin (dA * dA),
                  kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ)
                    (Matrix.of fun (z : Fin (m * dE)) (a : Fin dA) =>
                      let pz := finProdFinEquiv.symm z
                      if pz.1 = j then (Real.sqrt (p j) : ℂ) * V j pz.2 a else 0)
                    (finProdFinEquiv (r₁, finProdFinEquiv (j₁, e₁'))) y' *
                  (u0 y' * star (u0 (finProdFinEquiv (r₂, a₂)))) =
                if j₁ = j then
                  (Real.sqrt (p j) : ℂ) * (∑ a₁, V j e₁' a₁ * u0 (finProdFinEquiv (r₁, a₁))) *
                  star (u0 (finProdFinEquiv (r₂, a₂)))
                else 0 := fun a₂ => by
              rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
              · by_cases hj1 : j₁ = j
                · subst hj1; rw [if_pos rfl, Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a₁ _ => by
                    rw [kronMat_finProd, Matrix.one_apply_eq, one_mul]
                    simp only [Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte]; ring
                · rw [if_neg hj1]; apply Finset.sum_eq_zero; intro a₁ _
                  rw [kronMat_finProd, Matrix.one_apply_eq, one_mul, Matrix.of_apply, Equiv.symm_apply_apply]
                  simp [hj1]
              · intro r' _ hr'; apply Finset.sum_eq_zero; intro a₁ _
                rw [kronMat_finProd, Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            simp_rw [hinner_a2, kronMat_finProd, Matrix.one_apply_eq, one_mul, Matrix.of_apply, Equiv.symm_apply_apply]
            by_cases hcond : j₁ = j ∧ j₂ = j
            · rcases hcond with ⟨hj1, hj2⟩
              rw [hj1, hj2]
              simp only [↓reduceIte, star_sum, star_mul']
              have hsq : (Real.sqrt (p j) : ℂ) * star (Real.sqrt (p j) : ℂ) = (p j : ℂ) := by
                rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp j).le]
              conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a₂ _ => ?_
              linear_combination (∑ a₁ : Fin dA, V j e₁' a₁ * u0 (finProdFinEquiv (r₁, a₁))) *
                star (V j e₂' a₂) * star (u0 (finProdFinEquiv (r₂, a₂))) * hsq
            · rw [if_neg hcond]; apply Finset.sum_eq_zero; intro a₂ _
              by_cases hj1 : j₁ = j
              · have hj2 : j₂ ≠ j := fun h => hcond ⟨hj1, h⟩; simp [hj1, hj2]
              · simp [hj1]
          · intro r' _ hr'; apply Finset.sum_eq_zero; intro a₂ _
            rw [kronMat_finProd, Matrix.one_apply_ne (Ne.symm hr'), zero_mul, star_zero, mul_zero]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        simp_rw [hterm]
        by_cases hj : j₁ = j₂
        · subst hj; rw [if_pos rfl, Finset.sum_eq_single j₁]
          · simp only [and_self, ↓reduceIte]; rw [hmul_u, hmul_u]
          · intro j _ hj; simp [Ne.symm hj]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · rw [if_neg hj]; apply Finset.sum_eq_zero; intro j _
          by_cases hj1 : j₁ = j
          · have hj2 : j₂ ≠ j := fun h => hj (hj1.trans h.symm); simp [hj1, hj2]
          · simp [hj1]
      -- Now use `densityPower` of block-diagonal pure-state mixtures (via induction on `n`)
      have hpow_block : ∀ k : ℕ, ∃ (e : Fin (m ^ k * (dA * dE) ^ k) ≃ Fin ((dA * (m * dE)) ^ k))
          (q : Fin (m ^ k) → ℝ) (uk vk : Fin (m ^ k) → (Fin ((dA * dE) ^ k) → ℂ)),
          (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧ (∀ ω, vecNormSq (uk ω) = 1) ∧ (∀ ω, vecNormSq (vk ω) = 1) ∧
          Matrix.submatrix (densityPower (applyDensity (idTensorChannel dA N₀) (pureState u0 hu0)) k).mat e e =
            blockDiagMat (fun ω => (q ω : ℂ) • vecOuter (uk ω) (uk ω)) ∧
          Matrix.submatrix (densityPower (applyDensity (idTensorChannel dA N₁) (pureState u0 hu0)) k).mat e e =
            blockDiagMat (fun ω => (q ω : ℂ) • vecOuter (vk ω) (vk ω)) ∧
          ∑ ω : Fin (m ^ k), q ω * ‖vecInner (uk ω) (vk ω)‖ ^ 2 = (flaggedDfl p H) ^ k := by
        intro k
        induction k with
        | zero =>
          refine ⟨finCongr (by simp), fun _ => 1, fun _ _ => 1, fun _ _ => 1,
            fun _ => zero_le_one,
            by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_nsmul],
            fun _ => by simp only [vecNormSq, norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_nsmul],
            fun _ => by simp only [vecNormSq, norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_nsmul],
            ?_, ?_, ?_⟩
          · ext x y
            have h0 : m ^ 0 * (dA * dE) ^ 0 = 1 := by simp
            have hx : x = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp (h0 ▸ x.2))
            have hy : y = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp (h0 ▸ y.2))
            have h00 : finProdFinEquiv.symm (⟨0, by omega⟩ : Fin (m ^ 0 * (dA * dE) ^ 0)) =
                (⟨0, by simp⟩, ⟨0, by simp⟩) := by
              apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext (by simp [finProdFinEquiv])
            subst hx hy
            rw [Matrix.submatrix_apply, blockDiagMat, Matrix.of_apply, h00]
            simp only [densityPower, vecOuter, ↓reduceIte, Matrix.one_apply_eq, Matrix.smul_apply,
              Matrix.of_apply, Complex.ofReal_one, smul_eq_mul, star_one, mul_one]
          · ext x y
            have h0 : m ^ 0 * (dA * dE) ^ 0 = 1 := by simp
            have hx : x = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp (h0 ▸ x.2))
            have hy : y = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp (h0 ▸ y.2))
            have h00 : finProdFinEquiv.symm (⟨0, by omega⟩ : Fin (m ^ 0 * (dA * dE) ^ 0)) =
                (⟨0, by simp⟩, ⟨0, by simp⟩) := by
              apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext (by simp [finProdFinEquiv])
            subst hx hy
            rw [Matrix.submatrix_apply, blockDiagMat, Matrix.of_apply, h00]
            simp only [densityPower, vecOuter, ↓reduceIte, Matrix.one_apply_eq, Matrix.smul_apply,
              Matrix.of_apply, Complex.ofReal_one, smul_eq_mul, star_one, mul_one]
          · rw [pow_zero, Finset.sum_eq_single ⟨0, by simp⟩]
            · have h1 : vecInner (fun _ : Fin ((dA * dE) ^ 0) => (1 : ℂ)) (fun _ => 1) = 1 := by
                simp only [vecInner, star_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_nsmul]
              rw [h1, norm_one]; norm_num
            · intro ω _ hω; exfalso; apply hω; apply Fin.ext; exact Nat.lt_one_iff.mp (by simpa using ω.2)
            · intro h0; exact absurd (Finset.mem_univ _) h0
        | succ k ih =>
          obtain ⟨ek, qk, uk, vk, hqk, hqk_sum, huk, hvk, hM0, hM1, hsum_k⟩ := ih
          let eK : Fin (m ^ (k + 1) * (dA * dE) ^ (k + 1)) ≃ Fin ((dA * (m * dE)) ^ (k + 1)) :=
            (finProdFinEquiv.symm.trans
              ((finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
                (((Equiv.prodAssoc _ _ _).trans
                  ((Equiv.refl _).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
                    (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans
                      (Equiv.prodAssoc _ _ _))))).trans
                  ((Equiv.prodAssoc _ _ _).symm.trans
                    ((finProdFinEquiv.trans ek).prodCongr (finProdFinEquiv.trans e1)))))).trans finProdFinEquiv
          let eI : Fin (m ^ k) × Fin m ≃ Fin (m ^ (k + 1)) := finProdFinEquiv
          let q' : Fin (m ^ (k + 1)) → ℝ := fun idx => let p' := eI.symm idx; qk p'.1 * p p'.2
          let uk' : Fin (m ^ (k + 1)) → (Fin ((dA * dE) ^ (k + 1)) → ℂ) := fun idx x =>
            let p' := eI.symm idx
            let px := (finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)).symm x
            uk p'.1 px.1 * u1 p'.2 px.2
          let vk' : Fin (m ^ (k + 1)) → (Fin ((dA * dE) ^ (k + 1)) → ℂ) := fun idx x =>
            let p' := eI.symm idx
            let px := (finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)).symm x
            vk p'.1 px.1 * v1 p'.2 px.2
          have hnorm_prod : ∀ (a : Fin ((dA * dE) ^ k) → ℂ) (b : Fin (dA * dE) → ℂ),
              vecNormSq a = 1 → vecNormSq b = 1 →
              vecNormSq (fun x : Fin ((dA * dE) ^ (k + 1)) =>
                let px := (finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)).symm x; a px.1 * b px.2) = 1 := by
            intro a b ha hb
            change ∑ x : Fin ((dA * dE) ^ k * (dA * dE)), ‖a (finProdFinEquiv.symm x).1 * b (finProdFinEquiv.symm x).2‖ ^ 2 = 1
            rw [← Equiv.sum_comp (finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)), Fintype.sum_prod_type]
            simp_rw [Equiv.symm_apply_apply, norm_mul, mul_pow, ← Finset.mul_sum]
            have hb' : ∑ j : Fin (dA * dE), ‖b j‖ ^ 2 = 1 := hb
            have ha' : ∑ i : Fin ((dA * dE) ^ k), ‖a i‖ ^ 2 = 1 := ha
            simp_rw [hb', mul_one, ha']
          have hinner_prod : ∀ ω j,
              vecInner (uk' (eI (ω, j))) (vk' (eI (ω, j))) = vecInner (uk ω) (vk ω) * vecInner (u1 j) (v1 j) := fun ω j => by
            change ∑ x : Fin ((dA * dE) ^ k * (dA * dE)),
              star (uk' (eI (ω, j)) x) * vk' (eI (ω, j)) x = _
            rw [← Equiv.sum_comp (finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)), Fintype.sum_prod_type]
            simp only [uk', vk', Equiv.symm_apply_apply, star_mul']
            simp only [vecInner, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          have hmat_step : ∀ (ρ₁ : DensityMatrix (dA * (m * dE)))
              (w1 : Fin m → (Fin (dA * dE) → ℂ)) (wk : Fin (m ^ k) → (Fin ((dA * dE) ^ k) → ℂ))
              (h1 : Matrix.submatrix ρ₁.mat e1 e1 = blockDiagMat (fun j => (p j : ℂ) • vecOuter (w1 j) (w1 j)))
              (hk : Matrix.submatrix (densityPower ρ₁ k).mat ek ek = blockDiagMat (fun ω => (qk ω : ℂ) • vecOuter (wk ω) (wk ω))),
              Matrix.submatrix (densityPower ρ₁ (k + 1)).mat eK eK =
                blockDiagMat (fun idx => (q' idx : ℂ) • vecOuter
                  (fun x : Fin ((dA * dE) ^ (k + 1)) =>
                    let p' := eI.symm idx; let px := (finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)).symm x
                    wk p'.1 px.1 * w1 p'.2 px.2)
                  (fun x : Fin ((dA * dE) ^ (k + 1)) =>
                    let p' := eI.symm idx; let px := (finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)).symm x
                    wk p'.1 px.1 * w1 p'.2 px.2)) := by
            intro ρ₁ w1 wk h1 hk
            ext x y
            obtain ⟨idx₁, a₁b₁, rfl⟩ : ∃ idx₁ a₁b₁, x = finProdFinEquiv (idx₁, a₁b₁) :=
              ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
            obtain ⟨ω₁, j₁, rfl⟩ : ∃ ω₁ j₁, idx₁ = eI (ω₁, j₁) :=
              ⟨(eI.symm idx₁).1, (eI.symm idx₁).2, (eI.apply_symm_apply idx₁).symm⟩
            obtain ⟨a₁, b₁, rfl⟩ : ∃ a₁ b₁, a₁b₁ = (finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)) (a₁, b₁) :=
              ⟨((finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)).symm a₁b₁).1,
               ((finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)).symm a₁b₁).2,
               ((finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)).apply_symm_apply a₁b₁).symm⟩
            obtain ⟨idx₂, a₂b₂, rfl⟩ : ∃ idx₂ a₂b₂, y = finProdFinEquiv (idx₂, a₂b₂) :=
              ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
            obtain ⟨ω₂, j₂, rfl⟩ : ∃ ω₂ j₂, idx₂ = eI (ω₂, j₂) :=
              ⟨(eI.symm idx₂).1, (eI.symm idx₂).2, (eI.apply_symm_apply idx₂).symm⟩
            obtain ⟨a₂, b₂, rfl⟩ : ∃ a₂ b₂, a₂b₂ = (finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)) (a₂, b₂) :=
              ⟨((finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)).symm a₂b₂).1,
               ((finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)).symm a₂b₂).2,
               ((finProdFinEquiv (m := (dA * dE) ^ k) (n := dA * dE)).apply_symm_apply a₂b₂).symm⟩
            have heK1 : eK (finProdFinEquiv (eI (ω₁, j₁), finProdFinEquiv (a₁, b₁))) =
                finProdFinEquiv (ek (finProdFinEquiv (ω₁, a₁)), e1 (finProdFinEquiv (j₁, b₁))) := by
              dsimp only [eK, eI]
              have hgen : ∀ {A B C D E F : ℕ} (f₁ : Fin (A * C) ≃ Fin E) (f₂ : Fin (B * D) ≃ Fin F)
                  (u₁ : Fin A) (u₂ : Fin B) (v₁ : Fin C) (v₂ : Fin D),
                  ((finProdFinEquiv.symm.trans
                    ((finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
                      (((Equiv.prodAssoc (Fin A) (Fin B) (Fin C × Fin D)).trans
                        ((Equiv.refl (Fin A)).prodCongr ((Equiv.prodAssoc (Fin B) (Fin C) (Fin D)).symm.trans
                          (((Equiv.prodComm (Fin B) (Fin C)).prodCongr (Equiv.refl (Fin D))).trans
                            (Equiv.prodAssoc (Fin C) (Fin B) (Fin D)))))).trans
                        ((Equiv.prodAssoc (Fin A) (Fin C) (Fin B × Fin D)).symm.trans
                          ((finProdFinEquiv.trans f₁).prodCongr (finProdFinEquiv.trans f₂)))))).trans finProdFinEquiv)
                    (finProdFinEquiv (finProdFinEquiv (u₁, u₂), finProdFinEquiv (v₁, v₂))) =
                  finProdFinEquiv (f₁ (finProdFinEquiv (u₁, v₁)), f₂ (finProdFinEquiv (u₂, v₂))) := by
                intros; simp
              exact hgen ek e1 ω₁ j₁ a₁ b₁
            have heK2 : eK (finProdFinEquiv (eI (ω₂, j₂), finProdFinEquiv (a₂, b₂))) =
                finProdFinEquiv (ek (finProdFinEquiv (ω₂, a₂)), e1 (finProdFinEquiv (j₂, b₂))) := by
              dsimp only [eK, eI]
              have hgen : ∀ {A B C D E F : ℕ} (f₁ : Fin (A * C) ≃ Fin E) (f₂ : Fin (B * D) ≃ Fin F)
                  (u₁ : Fin A) (u₂ : Fin B) (v₁ : Fin C) (v₂ : Fin D),
                  ((finProdFinEquiv.symm.trans
                    ((finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
                      (((Equiv.prodAssoc (Fin A) (Fin B) (Fin C × Fin D)).trans
                        ((Equiv.refl (Fin A)).prodCongr ((Equiv.prodAssoc (Fin B) (Fin C) (Fin D)).symm.trans
                          (((Equiv.prodComm (Fin B) (Fin C)).prodCongr (Equiv.refl (Fin D))).trans
                            (Equiv.prodAssoc (Fin C) (Fin B) (Fin D)))))).trans
                        ((Equiv.prodAssoc (Fin A) (Fin C) (Fin B × Fin D)).symm.trans
                          ((finProdFinEquiv.trans f₁).prodCongr (finProdFinEquiv.trans f₂)))))).trans finProdFinEquiv)
                    (finProdFinEquiv (finProdFinEquiv (u₁, u₂), finProdFinEquiv (v₁, v₂))) =
                  finProdFinEquiv (f₁ (finProdFinEquiv (u₁, v₁)), f₂ (finProdFinEquiv (u₂, v₂))) := by
                intros; simp
              exact hgen ek e1 ω₂ j₂ a₂ b₂
            rw [Matrix.submatrix_apply]
            erw [heK1, heK2]
            change (kronMat (densityPower ρ₁ k).mat ρ₁.mat)
              (finProdFinEquiv (ek (finProdFinEquiv (ω₁, a₁)), e1 (finProdFinEquiv (j₁, b₁))))
              (finProdFinEquiv (ek (finProdFinEquiv (ω₂, a₂)), e1 (finProdFinEquiv (j₂, b₂)))) = _
            rw [kronMat_finProd]
            have hleft : (densityPower ρ₁ k).mat (ek (finProdFinEquiv (ω₁, a₁))) (ek (finProdFinEquiv (ω₂, a₂))) =
                (blockDiagMat (fun ω => (qk ω : ℂ) • vecOuter (wk ω) (wk ω))) (finProdFinEquiv (ω₁, a₁)) (finProdFinEquiv (ω₂, a₂)) := by
              rw [← hk]; rfl
            have hright : ρ₁.mat (e1 (finProdFinEquiv (j₁, b₁))) (e1 (finProdFinEquiv (j₂, b₂))) =
                (blockDiagMat (fun j => (p j : ℂ) • vecOuter (w1 j) (w1 j))) (finProdFinEquiv (j₁, b₁)) (finProdFinEquiv (j₂, b₂)) := by
              rw [← h1]; rfl
            rw [hleft, hright]
            simp only [blockDiagMat, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.smul_apply, smul_eq_mul,
              vecOuter, q', Complex.ofReal_mul, star_mul']
            by_cases hpair : ω₁ = ω₂ ∧ j₁ = j₂
            · rcases hpair with ⟨rfl, rfl⟩
              simp only [↓reduceIte, Equiv.symm_apply_apply]
              ring
            · have hne : eI (ω₁, j₁) ≠ eI (ω₂, j₂) := fun h => by
                have hp' := eI.injective h; exact hpair ⟨congrArg Prod.fst hp', congrArg Prod.snd hp'⟩
              rw [if_neg hne]
              by_cases hω : ω₁ = ω₂
              · have hj : j₁ ≠ j₂ := fun h => hpair ⟨hω, h⟩; simp [hω, hj]
              · simp [hω]
          refine ⟨eK, q', uk', vk', fun idx => mul_nonneg (hqk _) (hp _).le,
            by rw [← Equiv.sum_comp eI, Fintype.sum_prod_type]; simp_rw [q', Equiv.symm_apply_apply, ← Finset.mul_sum, hsum, mul_one, hqk_sum],
            fun idx => hnorm_prod _ _ (huk _) (hu1 _),
            fun idx => hnorm_prod _ _ (hvk _) (hv1 _),
            hmat_step _ u1 uk (hout1 V₀ hV₀) hM0,
            hmat_step _ v1 vk (hout1 V₁ hV₁) hM1, ?_⟩
          conv_rhs => rw [pow_succ, ← hsum_k, ← hρstar]
          rw [← Equiv.sum_comp eI, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hinner_prod ω j, norm_mul, mul_pow, hinner1 j]
          simp only [q', Equiv.symm_apply_apply]; ring
      obtain ⟨en, qn, un, vn, hqn, hqn_sum, hun, hvn, hM0, hM1, hsum_n⟩ := hpow_block n
      let ρB : DensityMatrix (m ^ n * (dA * dE) ^ n) :=
        { mat := blockDiagMat (fun ω => (qn ω : ℂ) • vecOuter (un ω) (un ω))
          posSemidef := blockDiagMat_posSemidef _ fun ω => Matrix.PosSemidef.smul (vecOuter_posSemidef (un ω))
            (Complex.le_def.mpr ⟨by rw [Complex.ofReal_re]; exact hqn ω, Complex.ofReal_im _⟩)
          trace_one := by
            rw [blockDiagMat_trace]
            have h1 : ∀ ω, ((qn ω : ℂ) • vecOuter (un ω) (un ω)).trace = (qn ω : ℂ) := fun ω => by
              rw [Matrix.trace_smul, vecOuter_trace, vecInner_self, hun ω, Complex.ofReal_one, smul_eq_mul, mul_one]
            simp_rw [h1, ← Complex.ofReal_sum, hqn_sum, Complex.ofReal_one] }
      let σB : DensityMatrix (m ^ n * (dA * dE) ^ n) :=
        { mat := blockDiagMat (fun ω => (qn ω : ℂ) • vecOuter (vn ω) (vn ω))
          posSemidef := blockDiagMat_posSemidef _ fun ω => Matrix.PosSemidef.smul (vecOuter_posSemidef (vn ω))
            (Complex.le_def.mpr ⟨by rw [Complex.ofReal_re]; exact hqn ω, Complex.ofReal_im _⟩)
          trace_one := by
            rw [blockDiagMat_trace]
            have h1 : ∀ ω, ((qn ω : ℂ) • vecOuter (vn ω) (vn ω)).trace = (qn ω : ℂ) := fun ω => by
              rw [Matrix.trace_smul, vecOuter_trace, vecInner_self, hvn ω, Complex.ofReal_one, smul_eq_mul, mul_one]
            simp_rw [h1, ← Complex.ofReal_sum, hqn_sum, Complex.ofReal_one] }
      have hhel_eq : helstromError (densityPower (applyDensity (idTensorChannel dA N₀) (pureState u0 hu0)) n)
                                   (densityPower (applyDensity (idTensorChannel dA N₁) (pureState u0 hu0)) n) =
          helstromError ρB σB :=
        (helstromError_submatrix en ρB σB _ _ hM0.symm hM1.symm).symm
      have hhel_block : helstromError ρB σB ≤ (1 / 2 : ℝ) * ∑ ω : Fin (m ^ n), qn ω * ‖vecInner (un ω) (vn ω)‖ ^ 2 := by
        have hdiff : ρB.mat - σB.mat = blockDiagMat (fun ω => (qn ω : ℂ) • (vecOuter (un ω) (un ω) - vecOuter (vn ω) (vn ω))) := by
          ext x y; simp only [ρB, σB, Matrix.sub_apply, blockDiagMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          split_ifs <;> ring
        have hheq : helstromError ρB σB = ∑ ω : Fin (m ^ n), qn ω * helstromError (pureState (un ω) (hun ω)) (pureState (vn ω) (hvn ω)) := by
          unfold helstromError; simp_rw [traceDistance_eq_half_traceNorm]
          rw [hdiff, traceNorm_blockDiagMat]
          have htn_ω : ∀ ω, traceNorm ((qn ω : ℂ) • (vecOuter (un ω) (un ω) - vecOuter (vn ω) (vn ω))) =
              qn ω * traceNorm ((pureState (un ω) (hun ω)).mat - (pureState (vn ω) (hvn ω)).mat) := fun ω => by
            rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hqn ω)]; rfl
          simp_rw [htn_ω]
          have hsum1 : ∑ ω : Fin (m ^ n), qn ω * (1 - (1 / 2 : ℝ) * traceNorm ((pureState (un ω) (hun ω)).mat - (pureState (vn ω) (hvn ω)).mat)) =
              1 - (1 / 2 : ℝ) * ∑ ω : Fin (m ^ n), qn ω * traceNorm ((pureState (un ω) (hun ω)).mat - (pureState (vn ω) (hvn ω)).mat) := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hqn_sum]
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
          rw [← hsum1, Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        rw [hheq, Finset.mul_sum]
        refine Finset.sum_le_sum fun ω _ => ?_
        have hpm := (pure_mixed_helstrom_sandwich (pureState (un ω) (hun ω)) (vn ω) (hvn ω)).2.2
        have hfid_sq : (vecInner (vn ω) ((pureState (un ω) (hun ω)).mat.mulVec (vn ω))).re = ‖vecInner (un ω) (vn ω)‖ ^ 2 := by
          have h1 : vecInner (vn ω) ((pureState (un ω) (hun ω)).mat.mulVec (vn ω)) =
              star (vecInner (un ω) (vn ω)) * vecInner (un ω) (vn ω) := by
            simp only [pureState, vecOuter, vecInner, Matrix.mulVec, dotProduct, Matrix.of_apply,
              star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [h1, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [hfid_sq] at hpm
        calc qn ω * helstromError (pureState (un ω) (hun ω)) (pureState (vn ω) (hvn ω))
            ≤ qn ω * ((1 / 2 : ℝ) * ‖vecInner (un ω) (vn ω)‖ ^ 2) := mul_le_mul_of_nonneg_left hpm (hqn ω)
          _ = (1 / 2 : ℝ) * (qn ω * ‖vecInner (un ω) (vn ω)‖ ^ 2) := by ring
      calc parallelError N₀ N₁ n
          ≤ helstromError (densityPower (applyDensity (idTensorChannel dA N₀) (pureState u0 hu0)) n)
                          (densityPower (applyDensity (idTensorChannel dA N₁) (pureState u0 hu0)) n) :=
            parallelError_le_iid hdA N₀ N₁ (pureState u0 hu0) n
        _ = helstromError ρB σB := hhel_eq
        _ ≤ (1 / 2 : ℝ) * ∑ ω : Fin (m ^ n), qn ω * ‖vecInner (un ω) (vn ω)‖ ^ 2 := hhel_block
        _ = (1 / 2 : ℝ) * (flaggedDfl p H) ^ n := by rw [hsum_n]
    have hpar_nonneg : ∀ n : ℕ, 0 ≤ parallelError N₀ N₁ n := fun n =>
      Real.sInf_nonneg fun _ ⟨_, h⟩ => h ▸ helstromError_nonneg _ _
    by_cases hD0 : flaggedDfl p H = 0
    · rw [hD0, negLogEReal, if_pos le_rfl]
      have htop : ∀ᶠ n : ℕ in Filter.atTop, negLogEReal (parallelError N₀ N₁ n) / (n : EReal) = ⊤ := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have he0 : parallelError N₀ N₁ n = 0 := by
          have h1 := hpe_ub n; rw [hD0, zero_pow (by omega), mul_zero] at h1
          exact le_antisymm h1 (hpar_nonneg n)
        rw [he0, negLogEReal, if_pos le_rfl]
        exact EReal.top_div_of_pos_ne_top (by exact_mod_cast (by omega : 0 < n)) (EReal.coe_ne_top _)
      rw [lowerParExponent, Filter.liminf_congr htop, Filter.liminf_const]
    · have hD_pos : 0 < flaggedDfl p H := lt_of_le_of_ne hDfl_nonneg (Ne.symm hD0)
      rw [negLogEReal, if_neg (not_le.mpr hD_pos)]
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          (((Real.log 2 / (n : ℝ) + (-Real.log (flaggedDfl p H))) : ℝ) : EReal) ≤
          negLogEReal (parallelError N₀ N₁ n) / (n : EReal) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hpos_rhs : 0 < (1 / 2 : ℝ) * (flaggedDfl p H) ^ n := by positivity
        have h1 : negLogEReal ((1 / 2 : ℝ) * (flaggedDfl p H) ^ n) ≤ negLogEReal (parallelError N₀ N₁ n) := by
          unfold negLogEReal
          by_cases ha0 : parallelError N₀ N₁ n ≤ 0
          · simp [ha0, not_le.mpr hpos_rhs]
          · simp only [ha0, not_le.mpr hpos_rhs, ↓reduceIte]
            exact EReal.coe_le_coe_iff.mpr (neg_le_neg (Real.log_le_log (lt_of_not_ge ha0) (hpe_ub n)))
        rw [negLogEReal, if_neg (not_le.mpr hpos_rhs)] at h1
        have hlog : -Real.log ((1 / 2 : ℝ) * (flaggedDfl p H) ^ n) / (n : ℝ) = Real.log 2 / (n : ℝ) + (-Real.log (flaggedDfl p H)) := by
          rw [Real.log_mul (by norm_num) (pow_pos hD_pos n).ne', Real.log_pow, one_div, Real.log_inv]
          field_simp [hn_pos.ne']; ring
        have hdiv_le := EReal.div_le_div_right_of_nonneg (show (0 : EReal) ≤ (n : EReal) by exact_mod_cast Nat.zero_le n) h1
        have hcast : (((-Real.log ((1 / 2 : ℝ) * (flaggedDfl p H) ^ n) : ℝ) : EReal)) / (n : EReal) =
            (((Real.log 2 / (n : ℝ) + (-Real.log (flaggedDfl p H))) : ℝ) : EReal) := by
          rw [show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div, hlog]
        rwa [hcast] at hdiv_le
      have hlim : Filter.Tendsto (fun n : ℕ => (((Real.log 2 / (n : ℝ) + (-Real.log (flaggedDfl p H))) : ℝ) : EReal))
          Filter.atTop (nhds (((-Real.log (flaggedDfl p H) : ℝ) : EReal))) := by
        have hreal : Filter.Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ) + (-Real.log (flaggedDfl p H)))
            Filter.atTop (nhds (0 + (-Real.log (flaggedDfl p H)))) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
        rw [zero_add] at hreal
        exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
      have hli := Filter.liminf_le_liminf hev
      rwa [hlim.liminf_eq] at hli
  -- Step 3: Parallel converse `upperParExponent N₀ N₁ ≤ negLogEReal D_fl` via positive tensor witness `K^{⊗ n} ≥ D_fl^n • 1`
  have hpar_conv : upperParExponent N₀ N₁ ≤ negLogEReal (flaggedDfl p H) := by
    by_cases hD0 : flaggedDfl p H = 0
    · rw [hD0, negLogEReal, if_pos le_rfl]; exact le_top
    · have hD_pos : 0 < flaggedDfl p H := lt_of_le_of_ne hDfl_nonneg (Ne.symm hD0)
      -- For every `n` and `S : ParallelStrategy`, `helstromError (S.output N₀) (S.output N₁) ≥ (1/4) * D_fl^n`
      have hpe_lb : ∀ n : ℕ, (1 / 4 : ℝ) * (flaggedDfl p H) ^ n ≤ parallelError N₀ N₁ n := by
        intro n
        have hne : Set.Nonempty {r : ℝ | ∃ S : ParallelStrategy dA (m * dE) n, r = helstromError (S.output N₀) (S.output N₁)} := by
          let ρ1 : DensityMatrix (1 * dA ^ n) :=
            ⟨((1 / (dA ^ n : ℝ) : ℝ) : ℂ) • 1,
             Matrix.PosSemidef.smul Matrix.PosSemidef.one
               (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; positivity,
                 by simp only [Complex.zero_im, Complex.ofReal_im]⟩),
             by rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, one_mul, smul_eq_mul]
                push_cast; field_simp [Nat.cast_ne_zero.mpr (pow_pos hdA n).ne']⟩
          exact ⟨_, ⟨1, one_pos, ρ1⟩, rfl⟩
        apply le_csInf hne
        rintro _ ⟨⟨dR, hdR, ρ⟩, rfl⟩
        obtain ⟨pN, hN, HN, C₀, C₁, e0N, e1N, hpN, hpN_sum, hDN, hKN, hCnum, hCkraus⟩ :=
          flaggedIsometry_pow_branch p hp hsum V₀ V₁ hV₀ hV₁ θ hθ_norm h (flaggedDfl p H) hDfl_eq n
        have hdecomp : (applyDensity (idTensorChannel dR (channelPower N₀ n)) ρ).mat =
            ∑ ω, (pN ω : ℂ) • (applyDensity (idTensorChannel dR (C₀ ω)) ρ).mat ∧
            (applyDensity (idTensorChannel dR (channelPower N₁ n)) ρ).mat =
            ∑ ω, (pN ω : ℂ) • (applyDensity (idTensorChannel dR (C₁ ω)) ρ).mat := by
          have hmk : ∀ (N' : QuantumChannel (dA ^ n) ((m * dE) ^ n))
              (C' : Fin (m ^ n) → QuantumChannel (dA ^ n) ((m * dE) ^ n))
              (e' : Fin (m ^ n) ≃ Fin N'.numKraus)
              (hnum : ∀ ω, (C' ω).numKraus = 1)
              (hk : ∀ ω (h0 : 0 < (C' ω).numKraus), N'.kraus (e' ω) = (Real.sqrt (pN ω) : ℂ) • (C' ω).kraus ⟨0, h0⟩),
              (applyDensity (idTensorChannel dR N') ρ).mat =
                ∑ ω, (pN ω : ℂ) • (applyDensity (idTensorChannel dR (C' ω)) ρ).mat := by
            intro N' C' e' hnum hk
            simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel]
            erw [← Equiv.sum_comp e']
            refine Finset.sum_congr rfl fun ω _ => ?_
            have h0 : 0 < (C' ω).numKraus := by rw [hnum ω]; exact one_pos
            rw [Finset.sum_eq_single ⟨0, h0⟩]
            · rw [hk ω h0, kronMat_smul_right, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
              have hsq : star (Real.sqrt (pN ω) : ℂ) * (Real.sqrt (pN ω) : ℂ) = (pN ω : ℂ) := by
                rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hpN ω)]
              rw [hsq]
            · intro k _ hk'; exfalso; apply hk'; exact Fin.ext (Nat.lt_one_iff.mp (by simpa [hnum ω] using k.2))
            · intro h'; exact absurd (Finset.mem_univ _) h'
          exact ⟨hmk _ C₀ e0N (fun ω => (hCnum ω).1) (fun ω h0 => (hCkraus ω h0 (by rw [(hCnum ω).2]; exact one_pos)).1),
                 hmk _ C₁ e1N (fun ω => (hCnum ω).2) (fun ω h1 => (hCkraus ω (by rw [(hCnum ω).1]; exact one_pos) h1).2.1)⟩
        have hCprod : ∀ ω (h0 : 0 < (C₀ ω).numKraus) (h1 : 0 < (C₁ ω).numKraus),
            ∃ θω : ℂ, ‖θω‖ = 1 ∧ θω • (((C₀ ω).kraus ⟨0, h0⟩)ᴴ * (C₁ ω).kraus ⟨0, h1⟩) = HN ω :=
          fun ω h0 h1 => (hCkraus ω h0 h1).2.2
        let τ : DensityMatrix (dA ^ n) :=
          ⟨partialTraceA ρ.mat, partialTraceA_posSemidef ρ.posSemidef, by rw [partialTraceA_trace, ρ.trace_one]⟩
        -- For each `ω`, `F((id ⊗ C₀ ω) ρ, (id ⊗ C₁ ω) ρ) ≥ |(HN ω * τ.mat).trace|`
        have hfid_ω : ∀ ω : Fin (m ^ n),
            ‖(HN ω * τ.mat).trace‖ ≤
            rootFidelity (applyDensity (idTensorChannel dR (C₀ ω)) ρ)
                         (applyDensity (idTensorChannel dR (C₁ ω)) ρ) := by
          intro ω
          let S_ρ := CFC.sqrt ρ.mat
          have hS_sq : S_ρ * S_ρᴴ = ρ.mat := by
            rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.mat)).isHermitian.eq,
              CFC.sqrt_mul_sqrt_self ρ.mat (Matrix.nonneg_iff_posSemidef.mpr ρ.posSemidef)]
          -- Use `purePair_transfer_identity` + `rootFidelity_data_processing_partialTraceA` on purification `u` of `ρ`
          obtain ⟨u, _, hu_pt, _, hu, _, _⟩ := uhlmann_exists ρ ρ
          let d := dR * dA ^ n
          let eP : Fin ((2 * d * dR) * dA ^ n) ≃ Fin ((2 * d) * (dR * dA ^ n)) :=
            (finProdFinEquiv.symm.trans
              ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
                ((Equiv.prodAssoc _ _ _).trans
                  ((Equiv.refl _).prodCongr finProdFinEquiv)))).trans finProdFinEquiv
          have hle : traceNorm (transferMap (C₀ ω) (C₁ ω) (partialTraceA (vecOuter (u ∘ eP) (u ∘ eP)))) ≤
              rootFidelity (applyDensity (idTensorChannel dR (C₀ ω)) ρ)
                           (applyDensity (idTensorChannel dR (C₁ ω)) ρ) := by
            have hu' : vecNormSq (u ∘ eP) = 1 := by
              unfold vecNormSq; erw [Equiv.sum_comp eP (fun i => ‖u i‖ ^ 2)]; exact hu
            rw [← purePair_transfer_identity (C₀ ω) (C₁ ω) (u ∘ eP) (u ∘ eP) hu' hu']
            let eQ : Fin ((2 * d * dR) * (m * dE) ^ n) ≃ Fin ((2 * d) * (dR * (m * dE) ^ n)) :=
              (finProdFinEquiv.symm.trans
                ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
                  ((Equiv.prodAssoc _ _ _).trans
                    ((Equiv.refl _).prodCongr finProdFinEquiv)))).trans finProdFinEquiv
            have hdp_tr := rootFidelity_data_processing_partialTraceA
              (applyDensity (equivChannel eQ) (applyDensity (idTensorChannel (2 * d * dR) (C₀ ω)) (pureState (u ∘ eP) hu')))
              (applyDensity (equivChannel eQ) (applyDensity (idTensorChannel (2 * d * dR) (C₁ ω)) (pureState (u ∘ eP) hu')))
            have hinv := rootFidelity_data_processing_channel (equivChannel eQ)
              (applyDensity (idTensorChannel (2 * d * dR) (C₀ ω)) (pureState (u ∘ eP) hu'))
              (applyDensity (idTensorChannel (2 * d * dR) (C₁ ω)) (pureState (u ∘ eP) hu'))
            have hpt_eq : ∀ (C : QuantumChannel (dA ^ n) ((m * dE) ^ n)),
                partialTraceA (applyDensity (equivChannel eQ)
                  (applyDensity (idTensorChannel (2 * d * dR) C) (pureState (u ∘ eP) hu'))).mat =
                (applyDensity (idTensorChannel dR C) ρ).mat := by
              intro C
              ext idx₁ idx₂
              obtain ⟨r₁, b₁, rfl⟩ : ∃ r₁ b₁, idx₁ = finProdFinEquiv (r₁, b₁) :=
                ⟨(finProdFinEquiv.symm idx₁).1, (finProdFinEquiv.symm idx₁).2, (finProdFinEquiv.apply_symm_apply idx₁).symm⟩
              obtain ⟨r₂, b₂, rfl⟩ : ∃ r₂ b₂, idx₂ = finProdFinEquiv (r₂, b₂) :=
                ⟨(finProdFinEquiv.symm idx₂).1, (finProdFinEquiv.symm idx₂).2, (finProdFinEquiv.apply_symm_apply idx₂).symm⟩
              simp only [applyDensity]
              rw [equivChannel_applyMat]
              simp only [partialTraceA, Matrix.of_apply, Matrix.submatrix_apply,
                QuantumChannel.applyMat, idTensorChannel, Matrix.sum_apply, Matrix.mul_apply,
                Matrix.conjTranspose_apply]
              simp_rw [finProdFinEquiv_eq_mk]
              have heQ_symm : ∀ (x : Fin (2 * d)) (r : Fin dR) (b : Fin ((m * dE) ^ n)),
                  eQ.symm (finProdFinEquiv (x, finProdFinEquiv (r, b))) =
                    finProdFinEquiv (finProdFinEquiv (x, r), b) := fun x r b => by simp [eQ]
              have heP_app : ∀ (x : Fin (2 * d)) (r : Fin dR) (a : Fin (dA ^ n)),
                  eP (finProdFinEquiv (finProdFinEquiv (x, r), a)) =
                    finProdFinEquiv (x, finProdFinEquiv (r, a)) := fun x r a => by simp [eP]
              simp_rw [heQ_symm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hcollapse : ∀ {d₁ d₂ d₃ : ℕ} (K : Matrix (Fin d₃) (Fin d₂) ℂ)
                  (M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) (p₁ p₂ : Fin d₁) (q₁ q₂ : Fin d₃),
                  ∑ x, (∑ y, kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) K (finProdFinEquiv (p₁, q₁)) y * M y x) *
                    star (kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) K (finProdFinEquiv (p₂, q₂)) x) =
                  ∑ a₂ : Fin d₂, ∑ a₁ : Fin d₂,
                    K q₁ a₁ * M (finProdFinEquiv (p₁, a₁)) (finProdFinEquiv (p₂, a₂)) * star (K q₂ a₂) := by
                intro d₁ d₂ d₃ K M p₁ p₂ q₁ q₂
                rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single p₂]
                · refine Finset.sum_congr rfl fun a₂ _ => ?_
                  rw [kronMat_finProd, Matrix.one_apply_eq, one_mul, ← Equiv.sum_comp finProdFinEquiv,
                    Fintype.sum_prod_type, Finset.sum_eq_single p₁]
                  · rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun a₁ _ => by rw [kronMat_finProd, Matrix.one_apply_eq, one_mul]
                  · intro x _ hx; apply Finset.sum_eq_zero; intro a₁ _
                    rw [kronMat_finProd, Matrix.one_apply_ne (Ne.symm hx), zero_mul, zero_mul]
                  · intro h0; exact absurd (Finset.mem_univ _) h0
                · intro x _ hx; apply Finset.sum_eq_zero; intro a₂ _
                  rw [kronMat_finProd, Matrix.one_apply_ne (Ne.symm hx), zero_mul, star_zero, mul_zero]
                · intro h0; exact absurd (Finset.mem_univ _) h0
              simp_rw [hcollapse]
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext a₂; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
              rw [← hu_pt]
              simp only [partialTraceA, pureState, vecOuter, Matrix.of_apply, Function.comp_apply,
                heP_app, finProdFinEquiv_eq_mk, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => by ring
            have hdm0 : (⟨partialTraceA (applyDensity (equivChannel eQ)
                  (applyDensity (idTensorChannel (2 * d * dR) (C₀ ω)) (pureState (u ∘ eP) hu'))).mat,
                partialTraceA_posSemidef (applyDensity _ _).posSemidef,
                by rw [partialTraceA_trace, (applyDensity _ _).trace_one]⟩ : DensityMatrix (dR * (m * dE) ^ n)) =
                applyDensity (idTensorChannel dR (C₀ ω)) ρ := by
              cases h : applyDensity (idTensorChannel dR (C₀ ω)) ρ
              congr; exact (hpt_eq (C₀ ω)).trans (congrArg DensityMatrix.mat h)
            have hdm1 : (⟨partialTraceA (applyDensity (equivChannel eQ)
                  (applyDensity (idTensorChannel (2 * d * dR) (C₁ ω)) (pureState (u ∘ eP) hu'))).mat,
                partialTraceA_posSemidef (applyDensity _ _).posSemidef,
                by rw [partialTraceA_trace, (applyDensity _ _).trace_one]⟩ : DensityMatrix (dR * (m * dE) ^ n)) =
                applyDensity (idTensorChannel dR (C₁ ω)) ρ := by
              cases h : applyDensity (idTensorChannel dR (C₁ ω)) ρ
              congr; exact (hpt_eq (C₁ ω)).trans (congrArg DensityMatrix.mat h)
            rw [hdm0, hdm1] at hdp_tr
            exact hinv.trans hdp_tr
          have hY_eq : partialTraceA (vecOuter (u ∘ eP) (u ∘ eP)) = τ.mat := by
            ext a b
            have hpt_u : partialTraceA (vecOuter u u) = ρ.mat := hu_pt
            simp only [τ, partialTraceA, vecOuter, Matrix.of_apply, Function.comp_apply, ← hpt_u]
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
            have heP_idx : ∀ (x : Fin (dA ^ n)),
                eP ⟨(finProdFinEquiv (q, r)).1 * dA ^ n + x.1, by
                  have hqr := (finProdFinEquiv (q, r)).2; have hx := x.2; nlinarith⟩ =
                ⟨q.1 * d + (r.1 * dA ^ n + x.1), by
                  have hrx : r.1 * dA ^ n + x.1 < d := by dsimp [d]; have := r.2; have := x.2; nlinarith
                  have hq := q.2; dsimp [d] at hq hrx ⊢; nlinarith⟩ := fun x => by
              have h1 : (⟨(finProdFinEquiv (q, r)).1 * dA ^ n + x.1, by
                  have hqr := (finProdFinEquiv (q, r)).2; have hx := x.2; nlinarith⟩ : Fin ((2 * d * dR) * dA ^ n)) =
                  finProdFinEquiv (finProdFinEquiv (q, r), x) := finProdFinEquiv_eq_mk _ _ _
              rw [h1]
              have h2 : eP (finProdFinEquiv (finProdFinEquiv (q, r), x)) = finProdFinEquiv (q, finProdFinEquiv (r, x)) := by simp [eP]
              rw [h2]
              exact Fin.ext (by simp [finProdFinEquiv, d]; ring)
            rw [heP_idx a, heP_idx b]
          rw [hY_eq] at hle
          have h0 : 0 < (C₀ ω).numKraus := by rw [(hCnum ω).1]; exact one_pos
          have h1 : 0 < (C₁ ω).numKraus := by rw [(hCnum ω).2]; exact one_pos
          obtain ⟨θω, hθω_n, hθω_eq⟩ := hCprod ω h0 h1
          have htn : traceNorm (transferMap (C₀ ω) (C₁ ω) τ.mat) = ‖(HN ω * τ.mat).trace‖ := by
            let M := transferMap (C₀ ω) (C₁ ω) τ.mat
            let z := M ⟨0, h1⟩ ⟨0, h0⟩
            have hz_norm : ‖z‖ = ‖(HN ω * τ.mat).trace‖ := by
              have hM00 : z = ((((C₀ ω).kraus ⟨0, h0⟩)ᴴ * (C₁ ω).kraus ⟨0, h1⟩) * τ.mat).trace := rfl
              rw [← hθω_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, hθω_n, one_mul, hM00]
            have hsq : Mᴴ * M = ((‖z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (C₀ ω).numKraus) (Fin (C₀ ω).numKraus) ℂ) := by
              ext a b
              have ha : a = ⟨0, h0⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa [(hCnum ω).1] using a.2))
              have hb : b = ⟨0, h0⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa [(hCnum ω).1] using b.2))
              subst ha hb
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
              rw [Finset.sum_eq_single ⟨0, h1⟩]
              · rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              · intro k _ hk; exfalso; apply hk; exact Fin.ext (Nat.lt_one_iff.mp (by simpa [(hCnum ω).2] using k.2))
              · intro h'; exact absurd (Finset.mem_univ _) h'
            have hsqrt : CFC.sqrt (Mᴴ * M) = ((‖z‖ : ℝ) : ℂ) • (1 : Matrix (Fin (C₀ ω).numKraus) (Fin (C₀ ω).numKraus) ℂ) := by
              refine (CFC.sqrt_eq_iff (Mᴴ * M) (((‖z‖ : ℝ) : ℂ) • 1)
                (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self M))
                (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.smul Matrix.PosSemidef.one
                  (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact norm_nonneg z,
                    by simp only [Complex.zero_im, Complex.ofReal_im]⟩)))).mpr ?_
              rw [hsq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul, sq]
            unfold traceNorm
            rw [hsqrt, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, (hCnum ω).1, Nat.cast_one,
              smul_eq_mul, mul_one, Complex.ofReal_re, hz_norm]
          rwa [htn] at hle
        -- Cauchy-Schwarz with `kronPower K n ≥ D_fl^n • 1`
        have htr_Kn : (flaggedDfl p H) ^ n ≤ ((kronPower K n) * τ.mat).trace.re := by
          have hdiff_psd := kronPower_posSemidef_ge K (flaggedDfl p H) hDfl_nonneg hK_ge n
          have hnonneg : 0 ≤ ((kronPower K n - ((flaggedDfl p H ^ n : ℝ) : ℂ) • 1) * τ.mat).trace.re :=
            (posSemidef_mul_trace_nonneg hdiff_psd τ.posSemidef).1
          rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
            τ.trace_one, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at hnonneg
          linarith
        have hcs : ((flaggedDfl p H) ^ n) ^ 2 ≤
            (flaggedDfl p H) ^ n * ∑ ω : Fin (m ^ n), pN ω * (rootFidelity (applyDensity (idTensorChannel dR (C₀ ω)) ρ)
                                                                            (applyDensity (idTensorChannel dR (C₁ ω)) ρ)) ^ 2 := by
          let a : Fin (m ^ n) → ℂ := fun ω => ((Real.sqrt (pN ω) * hN ω : ℝ) : ℂ)
          let b : Fin (m ^ n) → ℂ := fun ω => (Real.sqrt (pN ω) : ℂ) * (HN ω * τ.mat).trace
          have hcs0 := vecInner_cauchy_schwarz a b
          have hna : vecNormSq a = (flaggedDfl p H) ^ n := by
            rw [← hDN]; unfold vecNormSq
            refine Finset.sum_congr rfl fun ω _ => ?_
            simp only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hpN ω)]
          have hnb : vecNormSq b = ∑ ω : Fin (m ^ n), pN ω * ‖(HN ω * τ.mat).trace‖ ^ 2 := by
            unfold vecNormSq
            refine Finset.sum_congr rfl fun ω _ => ?_
            simp only [b, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hpN ω)]
          have hab : vecInner a b = ((kronPower K n) * τ.mat).trace := by
            rw [← hKN, Finset.sum_mul, Matrix.trace_sum]
            simp only [vecInner, a, b, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
            refine Finset.sum_congr rfl fun ω _ => ?_
            have hsq : (Real.sqrt (pN ω) : ℂ) * (Real.sqrt (pN ω) : ℂ) = (pN ω : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpN ω)]
            rw [Complex.star_def, Complex.conj_ofReal]
            simp only [Complex.ofReal_mul]
            linear_combination (hN ω : ℂ) * (HN ω * τ.mat).trace * hsq
          have hge_norm : (flaggedDfl p H) ^ n ≤ ‖vecInner a b‖ := by
            rw [hab]; exact htr_Kn.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
          calc ((flaggedDfl p H) ^ n) ^ 2 ≤ ‖vecInner a b‖ ^ 2 := pow_le_pow_left₀ (pow_nonneg hDfl_nonneg n) hge_norm 2
            _ ≤ vecNormSq a * vecNormSq b := hcs0
            _ = (flaggedDfl p H) ^ n * ∑ ω, pN ω * ‖(HN ω * τ.mat).trace‖ ^ 2 := by rw [hna, hnb]
            _ ≤ (flaggedDfl p H) ^ n * ∑ ω, pN ω * (rootFidelity (applyDensity (idTensorChannel dR (C₀ ω)) ρ)
                                                                 (applyDensity (idTensorChannel dR (C₁ ω)) ρ)) ^ 2 := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hpN ω)) (pow_nonneg hDfl_nonneg n)
                exact pow_le_pow_left₀ (norm_nonneg _) (hfid_ω ω) 2
        have hsum_ge : (flaggedDfl p H) ^ n ≤
            ∑ ω : Fin (m ^ n), pN ω * (rootFidelity (applyDensity (idTensorChannel dR (C₀ ω)) ρ)
                                                    (applyDensity (idTensorChannel dR (C₁ ω)) ρ)) ^ 2 := by
          have hpos : 0 < (flaggedDfl p H) ^ n := pow_pos hD_pos n
          nlinarith
        -- Triangle inequality + Fuchs-van de Graaf
        have hS0 := hdecomp.1
        have hS1 := hdecomp.2
        have htn_le : traceNorm ((applyDensity (idTensorChannel dR (channelPower N₀ n)) ρ).mat -
                                 (applyDensity (idTensorChannel dR (channelPower N₁ n)) ρ).mat) ≤
            ∑ ω : Fin (m ^ n), pN ω * traceNorm ((applyDensity (idTensorChannel dR (C₀ ω)) ρ).mat -
                                                 (applyDensity (idTensorChannel dR (C₁ ω)) ρ).mat) := by
          rw [hS0, hS1, ← Finset.sum_sub_distrib]
          have hrew : ∑ ω, ((pN ω : ℂ) • (applyDensity (idTensorChannel dR (C₀ ω)) ρ).mat -
                            (pN ω : ℂ) • (applyDensity (idTensorChannel dR (C₁ ω)) ρ).mat) =
              ∑ ω, (pN ω : ℂ) • ((applyDensity (idTensorChannel dR (C₀ ω)) ρ).mat -
                                 (applyDensity (idTensorChannel dR (C₁ ω)) ρ).mat) :=
            Finset.sum_congr rfl fun ω _ => (smul_sub _ _ _).symm
          rw [hrew]
          calc traceNorm (∑ ω, (pN ω : ℂ) • ((applyDensity (idTensorChannel dR (C₀ ω)) ρ).mat -
                                             (applyDensity (idTensorChannel dR (C₁ ω)) ρ).mat))
              ≤ ∑ ω, traceNorm ((pN ω : ℂ) • ((applyDensity (idTensorChannel dR (C₀ ω)) ρ).mat -
                                              (applyDensity (idTensorChannel dR (C₁ ω)) ρ).mat)) := traceNorm_sum_le _ _
            _ = _ := Finset.sum_congr rfl fun ω _ => by
                rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hpN ω)]
        have hhel_ge : ∑ ω : Fin (m ^ n), pN ω * helstromError (applyDensity (idTensorChannel dR (C₀ ω)) ρ)
                                                               (applyDensity (idTensorChannel dR (C₁ ω)) ρ) ≤
            helstromError (applyDensity (idTensorChannel dR (channelPower N₀ n)) ρ)
                          (applyDensity (idTensorChannel dR (channelPower N₁ n)) ρ) := by
          unfold helstromError; simp_rw [traceDistance_eq_half_traceNorm]
          have h1 : ∑ ω : Fin (m ^ n), pN ω * ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * traceNorm ((applyDensity (idTensorChannel dR (C₀ ω)) ρ).mat -
              (applyDensity (idTensorChannel dR (C₁ ω)) ρ).mat))) =
              (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * ∑ ω : Fin (m ^ n), pN ω * traceNorm ((applyDensity (idTensorChannel dR (C₀ ω)) ρ).mat -
              (applyDensity (idTensorChannel dR (C₁ ω)) ρ).mat)) := by
            have hsum1 : ∑ ω : Fin (m ^ n), pN ω * (1 - (1 / 2 : ℝ) * traceNorm ((applyDensity (idTensorChannel dR (C₀ ω)) ρ).mat -
                (applyDensity (idTensorChannel dR (C₁ ω)) ρ).mat)) =
                1 - (1 / 2 : ℝ) * ∑ ω : Fin (m ^ n), pN ω * traceNorm ((applyDensity (idTensorChannel dR (C₀ ω)) ρ).mat -
                (applyDensity (idTensorChannel dR (C₁ ω)) ρ).mat) := by
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hpN_sum]
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
            rw [← hsum1, Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
          rw [h1]; linarith
        calc (1 / 4 : ℝ) * (flaggedDfl p H) ^ n
            ≤ (1 / 4 : ℝ) * ∑ ω, pN ω * (rootFidelity (applyDensity (idTensorChannel dR (C₀ ω)) ρ)
                                                      (applyDensity (idTensorChannel dR (C₁ ω)) ρ)) ^ 2 := by linarith
          _ = ∑ ω, pN ω * ((1 / 4 : ℝ) * (rootFidelity (applyDensity (idTensorChannel dR (C₀ ω)) ρ)
                                                       (applyDensity (idTensorChannel dR (C₁ ω)) ρ)) ^ 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
          _ ≤ ∑ ω, pN ω * helstromError (applyDensity (idTensorChannel dR (C₀ ω)) ρ)
                                        (applyDensity (idTensorChannel dR (C₁ ω)) ρ) :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
                ((fuchs_van_de_graaf _ _).1.trans (fuchs_van_de_graaf _ _).2.1) (hpN ω)
          _ ≤ _ := hhel_ge
      rw [negLogEReal, if_neg (not_le.mpr hD_pos)]
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          negLogEReal (parallelError N₀ N₁ n) / (n : EReal) ≤
          (((Real.log 4 / (n : ℝ) + (-Real.log (flaggedDfl p H))) : ℝ) : EReal) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hlb_n := hpe_lb n
        have hpos_lhs : 0 < (1 / 4 : ℝ) * (flaggedDfl p H) ^ n := by positivity
        have hpos_err : 0 < parallelError N₀ N₁ n := lt_of_lt_of_le hpos_lhs hlb_n
        rw [negLogEReal, if_neg (not_le.mpr hpos_err)]
        have hlog_le : -Real.log (parallelError N₀ N₁ n) ≤ -Real.log ((1 / 4 : ℝ) * (flaggedDfl p H) ^ n) :=
          neg_le_neg (Real.log_le_log hpos_lhs hlb_n)
        have hlog_eq : -Real.log ((1 / 4 : ℝ) * (flaggedDfl p H) ^ n) / (n : ℝ) =
            Real.log 4 / (n : ℝ) + (-Real.log (flaggedDfl p H)) := by
          rw [Real.log_mul (by norm_num) (pow_pos hD_pos n).ne', Real.log_pow, one_div, Real.log_inv]
          field_simp [hn_pos.ne']; ring
        rw [show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div, EReal.coe_le_coe_iff, ← hlog_eq]
        exact div_le_div_of_nonneg_right hlog_le hn_pos.le
      have hlim : Filter.Tendsto (fun n : ℕ => (((Real.log 4 / (n : ℝ) + (-Real.log (flaggedDfl p H))) : ℝ) : EReal))
          Filter.atTop (nhds (((-Real.log (flaggedDfl p H) : ℝ) : EReal))) := by
        have hreal : Filter.Tendsto (fun n : ℕ => Real.log 4 / (n : ℝ) + (-Real.log (flaggedDfl p H)))
            Filter.atTop (nhds (0 + (-Real.log (flaggedDfl p H)))) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
        rw [zero_add] at hreal
        exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
      have hls := Filter.limsup_le_limsup hev
      rwa [hlim.limsup_eq] at hls
  have hle_par : lowerParExponent N₀ N₁ ≤ upperParExponent N₀ N₁ := Filter.liminf_le_limsup
  have hpar_lo : lowerParExponent N₀ N₁ = negLogEReal (flaggedDfl p H) := le_antisymm (hle_par.trans hpar_conv) hpar_ach
  have hpar_hi : upperParExponent N₀ N₁ = negLogEReal (flaggedDfl p H) := le_antisymm hpar_conv (hpar_ach.trans hle_par)
  refine ⟨hpar_lo, hpar_hi, ?_⟩
  -- Step 4: Equality criterion `ξ_adap = ξ_par ↔ c_2 = D_fl`
  have hadap_lo := (theorem2_a hdA hm p hp hsum V₀ V₁ hV₀ hV₁).1
  rw [hadap_lo, hpar_lo]
  have hbdd_cstar : BddAbove { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment p H s } := by
    refine ⟨1, ?_⟩; rintro _ ⟨s, hs, rfl⟩
    exact (flaggedMoment_bounds hdA p hp hsum H hH_op s hs).2.1.trans
      (flaggedMoment_bounds hdA p hp hsum H hH_op s hs).2.2
  have hc2_le_cstar : flaggedMoment p H 2 ≤ flaggedCStar p H :=
    le_csSup hbdd_cstar ⟨2, le_rfl, rfl⟩
  have hρstar_r_le1 : ∀ j, flaggedR (H j) ρstar.mat ≤ 1 := fun j => by
    calc flaggedR (H j) ρstar.mat = ‖(H j * ρstar.mat).trace‖ := rfl
      _ ≤ opNorm (H j) * traceNorm ρstar.mat := norm_trace_mul_le_opNorm_mul_traceNorm _ _
      _ ≤ 1 * 1 := by rw [traceNorm_posSemidef ρstar.posSemidef, ρstar.trace_one, Complex.one_re]; exact mul_le_mul_of_nonneg_right (hH_op j) zero_le_one
      _ = 1 := one_mul 1
  have hcstar_le_Dfl : flaggedCStar p H ≤ flaggedDfl p H := by
    unfold flaggedCStar
    have hne_c : { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment p H s }.Nonempty := ⟨_, 2, le_rfl, rfl⟩
    apply csSup_le hne_c
    rintro _ ⟨s, hs, rfl⟩
    have hbdd_m : BddBelow { w : ℝ | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧
        w = ∑ j : Fin m, p j * (flaggedR (H j) X) ^ s } := by
      refine ⟨0, ?_⟩; rintro _ ⟨X, _, rfl⟩
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
    have h1 : flaggedMoment p H s ≤ ∑ j : Fin m, p j * (flaggedR (H j) ρstar.mat) ^ s :=
      csInf_le hbdd_m ⟨ρstar.mat, ρstar.trace_one, rfl⟩
    refine h1.trans ?_
    rw [← hρstar]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j).le
    by_cases hr0 : flaggedR (H j) ρstar.mat = 0
    · rw [hr0, Real.zero_rpow (by linarith), zero_pow two_ne_zero]
    · rw [← Real.rpow_natCast _ 2]
      exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)) (hρstar_r_le1 j) (by norm_cast)
  constructor
  · intro heq
    have hcstar_eq_Dfl : flaggedCStar p H = flaggedDfl p H := by
      unfold negLogEReal at heq
      by_cases hD0 : flaggedDfl p H ≤ 0
      · have hD : flaggedDfl p H = 0 := le_antisymm hD0 hDfl_nonneg
        have hc2_nn : 0 ≤ flaggedMoment p H 2 := by
          unfold flaggedMoment
          exact Real.sInf_nonneg fun _ ⟨_, _, h'⟩ => h' ▸ Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
        have hc_nn : 0 ≤ flaggedCStar p H := hc2_nn.trans hc2_le_cstar
        linarith
      · have hD_pos : 0 < flaggedDfl p H := lt_of_not_ge hD0
        rw [if_neg hD0] at heq
        by_cases hc0 : flaggedCStar p H ≤ 0
        · rw [if_pos hc0] at heq; exact absurd heq (EReal.top_ne_coe _)
        · rw [if_neg hc0] at heq
          have hlog : Real.log (flaggedCStar p H) = Real.log (flaggedDfl p H) := by
            have := EReal.coe_eq_coe_iff.mp heq; linarith
          exact Real.log_injOn_pos (Set.mem_Ioi.mpr (lt_of_not_ge hc0)) (Set.mem_Ioi.mpr hD_pos) hlog
    by_contra hne
    have hlt : flaggedMoment p H 2 < flaggedDfl p H := lt_of_le_of_ne (hc2_le_cstar.trans hcstar_le_Dfl) hne
    have hw_lt : scalarPhaseWeight p H < flaggedDfl p H :=
      lt_of_le_of_lt (flaggedMoment_bounds hdA p hp hsum H hH_op 2 le_rfl).1 hlt
    -- Show `∀ s ≥ 2, flaggedMoment p H s < flaggedDfl p H`
    have hstrict_s : ∀ s : ℝ, 2 ≤ s → flaggedMoment p H s < flaggedDfl p H := by
      intro s hs
      rcases eq_or_lt_of_le hs with rfl | hs_gt
      · exact hlt
      · by_cases hmid : ∃ j : Fin m, 0 < flaggedR (H j) ρstar.mat ∧ flaggedR (H j) ρstar.mat < 1
        · obtain ⟨j₀, hj₀_pos, hj₀_lt⟩ := hmid
          have hbdd_m : BddBelow { w : ℝ | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧
              w = ∑ j : Fin m, p j * (flaggedR (H j) X) ^ s } := by
            refine ⟨0, ?_⟩; rintro _ ⟨X, _, rfl⟩
            exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
          have h1 : flaggedMoment p H s ≤ ∑ j : Fin m, p j * (flaggedR (H j) ρstar.mat) ^ s :=
            csInf_le hbdd_m ⟨ρstar.mat, ρstar.trace_one, rfl⟩
          refine lt_of_le_of_lt h1 ?_
          rw [← hρstar]
          refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j).le) ⟨j₀, Finset.mem_univ _, ?_⟩
          · by_cases hr0 : flaggedR (H j) ρstar.mat = 0
            · rw [hr0, Real.zero_rpow (by linarith), zero_pow two_ne_zero]
            · rw [← Real.rpow_natCast _ 2]
              exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)) (hρstar_r_le1 j) (by norm_cast)
          · refine mul_lt_mul_of_pos_left ?_ (hp j₀)
            rw [← Real.rpow_natCast _ 2]
            exact Real.rpow_lt_rpow_of_exponent_gt hj₀_pos hj₀_lt (by norm_cast)
        · push Not at hmid
          -- Every `j` has `r_j(ρstar) = 0` or `r_j(ρstar) = 1`; since `w_sc < D_fl`, some `j₀` has `r_{j₀}(ρstar) = 1` and `¬ IsScalarPhase (H j₀)`
          have hall01 : ∀ j, flaggedR (H j) ρstar.mat = 0 ∨ flaggedR (H j) ρstar.mat = 1 := fun j => by
            by_cases h0 : flaggedR (H j) ρstar.mat = 0
            · exact Or.inl h0
            · exact Or.inr (le_antisymm (hρstar_r_le1 j) (hmid j (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))))
          have hex_j0 : ∃ j₀ : Fin m, flaggedR (H j₀) ρstar.mat = 1 ∧ ¬ IsScalarPhase (H j₀) := by
            by_contra hall; push Not at hall
            have hle_w : flaggedDfl p H ≤ scalarPhaseWeight p H := by
              rw [← hρstar]; unfold scalarPhaseWeight
              refine Finset.sum_le_sum fun j _ => ?_
              rcases hall01 j with h0 | h1
              · rw [h0, zero_pow two_ne_zero, mul_zero]; split_ifs <;> [exact (hp j).le; exact le_rfl]
              · rw [h1, one_pow, mul_one, if_pos (hall j h1)]
            linarith
          obtain ⟨j₀, hj₀_1, hj₀_nsc⟩ := hex_j0
          let X₀ : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) • 1
          have hX₀_tr : X₀.trace = 1 := by simp [X₀, Matrix.trace_smul, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdA)]
          have hr_j0_lt : flaggedR (H j₀) X₀ < 1 :=
            lt_of_le_of_ne (flaggedR_maximallyMixed_le_one hdA (H j₀) (hH_op j₀)).1
              (fun heq' => hj₀_nsc ((flaggedR_maximallyMixed_le_one hdA (H j₀) (hH_op j₀)).2.mp heq'))
          -- Perturb `ρ_η = (1 - η) ρstar + η X₀` for small `η ∈ (0, 1)`
          let α := 1 - flaggedR (H j₀) X₀
          have hα_pos : 0 < α := by dsimp [α]; linarith
          -- Since `s > 2`, `η^s = o(η)` as `η ↓ 0`; pick `η ∈ (0, 1)` so `η^(s - 1) < p j₀ * α`
          have hex_η : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ η ^ (s - 1) < p j₀ * α := by
            have htend : Filter.Tendsto (fun t : ℝ => t ^ (s - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
              have h0 : (0 : ℝ) ^ (s - 1) = 0 := Real.zero_rpow (by linarith)
              conv_rhs => rw [← h0]
              exact (Real.continuous_rpow_const (by linarith : 0 ≤ s - 1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hev := htend.eventually (gt_mem_nhds (mul_pos (hp j₀) hα_pos))
            rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
            obtain ⟨δ', hδ'_pos, hδ'⟩ := hev
            let η := min (1 / 2) (δ' / 2)
            refine ⟨η, lt_min (by norm_num) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
            apply hδ'
            · rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by norm_num) (by linarith))]
              exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
            · exact Set.mem_Ioi.mpr (lt_min (by norm_num) (by linarith))
          obtain ⟨η, hη0, hη1, hη_small⟩ := hex_η
          let ρη : Matrix (Fin dA) (Fin dA) ℂ := ((1 - η : ℝ) : ℂ) • ρstar.mat + (η : ℂ) • X₀
          have hρη_tr : ρη.trace = 1 := by
            rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρstar.trace_one, hX₀_tr,
              smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add]; simp
          have hr_tri : ∀ j, flaggedR (H j) ρη ≤ (1 - η) * flaggedR (H j) ρstar.mat + η * flaggedR (H j) X₀ := fun j => by
            unfold flaggedR
            rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
              Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
            calc ‖((1 - η : ℝ) : ℂ) * (H j * ρstar.mat).trace + (η : ℂ) * (H j * X₀).trace‖
                ≤ ‖((1 - η : ℝ) : ℂ) * (H j * ρstar.mat).trace‖ + ‖(η : ℂ) * (H j * X₀).trace‖ := norm_add_le _ _
              _ = (1 - η) * ‖(H j * ρstar.mat).trace‖ + η * ‖(H j * X₀).trace‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hη0.le]
          have hbdd_m : BddBelow { v : ℝ | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧
              v = ∑ j : Fin m, p j * (flaggedR (H j) X) ^ s } := by
            refine ⟨0, ?_⟩; rintro _ ⟨X, _, rfl⟩
            exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (Real.rpow_nonneg (norm_nonneg _) _)
          have h1 : flaggedMoment p H s ≤ ∑ j : Fin m, p j * (flaggedR (H j) ρη) ^ s :=
            csInf_le hbdd_m ⟨ρη, hρη_tr, rfl⟩
          refine lt_of_le_of_lt h1 ?_
          rw [← hρstar]
          -- Bound `∑ p_j r_j(ρη)^s - ∑ p_j r_j(ρstar)^2 < 0`
          have hdiff_lt : ∑ j : Fin m, (p j * (flaggedR (H j) ρη) ^ s - p j * (flaggedR (H j) ρstar.mat) ^ 2) < 0 := by
            have hterm_le : ∀ j : Fin m,
                p j * (flaggedR (H j) ρη) ^ s - p j * (flaggedR (H j) ρstar.mat) ^ 2 ≤
                if j = j₀ then -p j₀ * (η * α) else p j * η ^ s := fun j => by
              split_ifs with hj
              · rw [hj]
                have hr_le : flaggedR (H j₀) ρη ≤ 1 - η * α := by
                  have := hr_tri j₀; rw [hj₀_1, mul_one] at this; dsimp [α]; linarith
                have hα_le1 : α ≤ 1 := by dsimp [α]; unfold flaggedR; linarith [norm_nonneg (H j₀ * X₀).trace]
                have hr_pow : (flaggedR (H j₀) ρη) ^ s ≤ 1 - η * α := by
                  calc (flaggedR (H j₀) ρη) ^ s ≤ (1 - η * α) ^ s :=
                        Real.rpow_le_rpow (norm_nonneg _) hr_le (by linarith)
                    _ ≤ (1 - η * α) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_ge (by nlinarith) (by nlinarith) (by linarith)
                    _ = 1 - η * α := Real.rpow_one _
                rw [hj₀_1, one_pow, mul_one]; nlinarith [hp j₀]
              · rcases hall01 j with h0 | h1'
                · rw [h0, zero_pow two_ne_zero, mul_zero, sub_zero]
                  refine mul_le_mul_of_nonneg_left ?_ (hp j).le
                  have hr_le : flaggedR (H j) ρη ≤ η := by
                    have := hr_tri j; rw [h0, mul_zero, zero_add] at this
                    exact this.trans (mul_le_of_le_one_right hη0.le (flaggedR_maximallyMixed_le_one hdA (H j) (hH_op j)).1)
                  exact Real.rpow_le_rpow (norm_nonneg _) hr_le (by linarith)
                · rw [h1', one_pow, mul_one]
                  have hr_le1 : flaggedR (H j) ρη ≤ 1 := by
                    have := hr_tri j; rw [h1', mul_one] at this
                    have := (flaggedR_maximallyMixed_le_one hdA (H j) (hH_op j)).1
                    nlinarith
                  have hr_pow1 : (flaggedR (H j) ρη) ^ s ≤ 1 := Real.rpow_le_one (norm_nonneg _) hr_le1 (by linarith)
                  have hpos : 0 ≤ p j * η ^ s := mul_nonneg (hp j).le (Real.rpow_nonneg hη0.le s)
                  nlinarith [hp j]
            calc ∑ j : Fin m, (p j * (flaggedR (H j) ρη) ^ s - p j * (flaggedR (H j) ρstar.mat) ^ 2)
                ≤ ∑ j : Fin m, (if j = j₀ then -p j₀ * (η * α) else p j * η ^ s) := Finset.sum_le_sum fun j _ => hterm_le j
              _ ≤ -p j₀ * (η * α) + ∑ j : Fin m, p j * η ^ s := by
                  have hsplit : ∑ j : Fin m, (if j = j₀ then -p j₀ * (η * α) else p j * η ^ s) =
                      -p j₀ * (η * α) + ∑ j ∈ Finset.univ.erase j₀, p j * η ^ s := by
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), if_pos rfl]
                    congr 1; refine Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
                  rw [hsplit]
                  linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j₀ Finset.univ)
                    (fun j _ _ => mul_nonneg (hp j).le (Real.rpow_nonneg hη0.le s))]
              _ = -p j₀ * (η * α) + η ^ s := by rw [← Finset.sum_mul, hsum, one_mul]
              _ < 0 := by
                  have hpow : η ^ s = η * η ^ (s - 1) := by
                    rw [← Real.rpow_one_add' hη0.le (by linarith), show 1 + (s - 1) = s by ring]
                  rw [hpow]; nlinarith
          rw [Finset.sum_sub_distrib] at hdiff_lt; linarith
    -- Combine `hstrict_s` with tail truncation + continuity of `c_s` on `[2, S]` to get `c_⋆ < D_fl`, contradiction!
    have hgap : 0 < flaggedDfl p H - scalarPhaseWeight p H := by linarith
    obtain ⟨S_nat, hS_nat2, htail⟩ := (appendixA_tail_and_lipschitz hdA p hp hsum H hH_op).1 (flaggedDfl p H - scalarPhaseWeight p H) hgap
    let S : ℝ := (S_nat : ℝ)
    have hS2 : 2 ≤ S := by dsimp [S]; exact_mod_cast hS_nat2
    have hcont : ContinuousOn (fun s => flaggedMoment p H s) (Set.Icc (2 : ℝ) S) := by
      have hlip := (appendixA_tail_and_lipschitz hdA p hp hsum H hH_op).2 S hS2
      rw [Metric.continuousOn_iff]
      intro s hs ε hε
      let Λ := 1 + Finset.univ.sup' (Finset.nonempty_of_ne_empty (fun h => by simp [h] at hsum))
        (fun j : Fin m => (p j) ^ (-(S + 1) / 2))
      have hΛ_pos : 0 < Λ := by
        have hne_u : (Finset.univ : Finset (Fin m)).Nonempty :=
          Finset.nonempty_of_ne_empty (fun h => by simp [h] at hsum)
        have ⟨j₀, hj₀⟩ := hne_u
        have hge : 0 ≤ Finset.univ.sup' hne_u (fun j : Fin m => (p j) ^ (-(S + 1) / 2)) :=
          (Real.rpow_nonneg (hp j₀).le _).trans (Finset.le_sup' (fun j : Fin m => (p j) ^ (-(S + 1) / 2)) hj₀)
        dsimp [Λ]; linarith
      refine ⟨ε / Λ, div_pos hε hΛ_pos, fun t ht hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      calc |flaggedMoment p H t - flaggedMoment p H s| ≤ Λ * |t - s| := hlip t s ht.1 ht.2 hs.1 hs.2
        _ < Λ * (ε / Λ) := mul_lt_mul_of_pos_left hdist hΛ_pos
        _ = ε := mul_div_cancel₀ _ hΛ_pos.ne'
    obtain ⟨sstar, hsstar_mem, hsstar_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hS2) hcont
    have hcstar_lt : flaggedCStar p H < flaggedDfl p H := by
      let B := max (flaggedMoment p H sstar) (scalarPhaseWeight p H + (flaggedDfl p H - scalarPhaseWeight p H) / 2)
      have hB_lt : B < flaggedDfl p H := max_lt (hstrict_s sstar hsstar_mem.1) (by linarith)
      have hle_B : flaggedCStar p H ≤ B := by
        unfold flaggedCStar
        have hne_c : { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment p H s }.Nonempty := ⟨_, 2, le_rfl, rfl⟩
        apply csSup_le hne_c
        rintro _ ⟨s, hs, rfl⟩
        by_cases hsS : s ≤ S
        · exact (hsstar_max ⟨hs, hsS⟩).trans (le_max_left _ _)
        · exact ((htail s (le_of_not_ge hsS)).2).trans (le_max_right _ _)
      linarith
    linarith
  · intro heq
    have hcstar_eq : flaggedCStar p H = flaggedDfl p H := le_antisymm hcstar_le_Dfl (heq ▸ hc2_le_cstar)
    rw [hcstar_eq]

/-! ## Section 5: Proposition 2 (`prop:flagged-ex`) — Explicit Qubit-Input Separation Examples -/

/-- Helper: reduction of `flaggedR (Matrix.diagonal d) X` for real diagonal `2 × 2` contractions
    to the real 1-D parameter `x = (X 1 1).re`. -/
private lemma diag2_flaggedR_ge (d₀ d₁ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.trace = 1) :
    |d₀ * (1 - (X 1 1).re) + d₁ * (X 1 1).re| ≤ flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (d₀ : ℂ) else (d₁ : ℂ)) X := by
  have htr : X 0 0 + X 1 1 = 1 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hX
  have hre : (X 0 0).re = 1 - (X 1 1).re := by
    have := congrArg Complex.re htr; simp at this; linarith
  have hval : ((Matrix.diagonal fun i : Fin 2 => if i = 0 then (d₀ : ℂ) else (d₁ : ℂ)) * X).trace =
      (d₀ : ℂ) * X 0 0 + (d₁ : ℂ) * X 1 1 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  unfold flaggedR
  rw [hval]
  have hre_eq : ((d₀ : ℂ) * X 0 0 + (d₁ : ℂ) * X 1 1).re = d₀ * (1 - (X 1 1).re) + d₁ * (X 1 1).re := by
    simp [hre]
  rw [← hre_eq]; exact Complex.abs_re_le_norm _

/-- **Proposition 2 (`prop:flagged-ex`)**:
    1. Example (a): `p = (1/2, 1/2)`, `H_1 = diag(1, 1/2)`, `H_2 = diag(1, 3/4)` satisfies
       `c_2 = c_⋆ = 1/10`, `D_fl = 13/32`, `F_A = 1/4`, and `-ln(13/32) < ln 10 < ln 16`.
    2. Example (b): `p = (256/257, 1/257)`, `H_1 = diag(1, 3/4)`, `H_2 = diag(0, 1)` satisfies
       `c_2 = 256/4369`, `D_fl = 145/257`, `F_A = 4/257`, and `0 < c_2 < c_4 ≤ c_⋆ < D_fl`. -/
theorem proposition2 :
    let pA : Fin 2 → ℝ := fun j => if j = 0 then 1 / 2 else 1 / 2
    let HA : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j =>
      if j = 0 then Matrix.diagonal (fun i => if i = 0 then (1 : ℂ) else ((1 / 2 : ℝ) : ℂ))
      else Matrix.diagonal (fun i => if i = 0 then (1 : ℂ) else ((3 / 4 : ℝ) : ℂ))
    let pB : Fin 2 → ℝ := fun j => if j = 0 then 256 / 257 else 1 / 257
    let HB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j =>
      if j = 0 then Matrix.diagonal (fun i => if i = 0 then (1 : ℂ) else ((3 / 4 : ℝ) : ℂ))
      else Matrix.diagonal (fun i => if i = 0 then (0 : ℂ) else (1 : ℂ))
    (flaggedMoment pA HA 2 = 1 / 10 ∧ flaggedCStar pA HA = 1 / 10 ∧
     flaggedDfl pA HA = 13 / 32 ∧
     sInf {r : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 1 ∧ r = ∑ j : Fin 2, pA j * flaggedR (HA j) X} = 1 / 4) ∧
    (flaggedMoment pB HB 2 = 256 / 4369 ∧ flaggedDfl pB HB = 145 / 257 ∧
     sInf {r : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 1 ∧ r = ∑ j : Fin 2, pB j * flaggedR (HB j) X} = 4 / 257 ∧
     0 < flaggedMoment pB HB 2 ∧ flaggedMoment pB HB 2 < flaggedMoment pB HB 4 ∧
     flaggedMoment pB HB 4 ≤ flaggedCStar pB HB ∧ flaggedCStar pB HB < flaggedDfl pB HB) := by
  intro pA HA pB HB
  -- Helper: diagonal matrix `diag(1 - x, x)` has trace 1
  let diagX (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun i : Fin 2 => if i = 0 then ((1 - x : ℝ) : ℂ) else (x : ℂ)
  have hdiagX_tr : ∀ x : ℝ, (diagX x).trace = 1 := fun x => by
    simp [diagX, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hdiagX_r : ∀ (d₀ d₁ x : ℝ),
      flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (d₀ : ℂ) else (d₁ : ℂ)) (diagX x) =
      |d₀ * (1 - x) + d₁ * x| := fun d₀ d₁ x => by
    unfold flaggedR
    have hval : ((Matrix.diagonal fun i : Fin 2 => if i = 0 then (d₀ : ℂ) else (d₁ : ℂ)) * diagX x).trace =
        ((d₀ * (1 - x) + d₁ * x : ℝ) : ℂ) := by
      simp [diagX, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hval, Complex.norm_real, Real.norm_eq_abs]
  have hstate_x : ∀ ρ : DensityMatrix 2, 0 ≤ (ρ.mat 1 1).re ∧ (ρ.mat 1 1).re ≤ 1 := fun ρ => by
    have h0 : 0 ≤ (ρ.mat 0 0).re := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 (fun i => if i = 0 then 1 else 0)
      have hre := (RCLike.nonneg_iff.mp h).1
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, RCLike.re_to_complex] using hre
    have h1 : 0 ≤ (ρ.mat 1 1).re := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 (fun i => if i = 1 then 1 else 0)
      have hre := (RCLike.nonneg_iff.mp h).1
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, RCLike.re_to_complex] using hre
    have htr : (ρ.mat 0 0).re + (ρ.mat 1 1).re = 1 := by
      have := congrArg Complex.re ρ.trace_one; simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using this
    exact ⟨h1, by linarith⟩
  -- Part (a)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hHA0_r : ∀ x : ℝ, flaggedR (HA 0) (diagX x) = |1 * (1 - x) + (1 / 2) * x| := fun x => by
    have := hdiagX_r 1 (1 / 2) x
    simpa [HA] using this
  have hHA1_r : ∀ x : ℝ, flaggedR (HA 1) (diagX x) = |1 * (1 - x) + (3 / 4) * x| := fun x => by
    have := hdiagX_r 1 (3 / 4) x
    simpa [HA, h10] using this
  have hHB0_r : ∀ x : ℝ, flaggedR (HB 0) (diagX x) = |1 * (1 - x) + (3 / 4) * x| := fun x => by
    have := hdiagX_r 1 (3 / 4) x
    simpa [HB] using this
  have hHB1_r : ∀ x : ℝ, flaggedR (HB 1) (diagX x) = |0 * (1 - x) + 1 * x| := fun x => by
    have := hdiagX_r 0 1 x
    simpa [HB, h10] using this
  have hbdd_A : ∀ s : ℝ, BddBelow { v : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 1 ∧
      v = ∑ j : Fin 2, pA j * (flaggedR (HA j) X) ^ s } := fun s => by
    refine ⟨0, ?_⟩; rintro _ ⟨X, _, rfl⟩
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (by dsimp [pA]; split_ifs <;> norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
  have hbdd_B : ∀ s : ℝ, BddBelow { v : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 1 ∧
      v = ∑ j : Fin 2, pB j * (flaggedR (HB j) X) ^ s } := fun s => by
    refine ⟨0, ?_⟩; rintro _ ⟨X, _, rfl⟩
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (by dsimp [pB]; split_ifs <;> norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
  have hA_c2 : flaggedMoment pA HA 2 = 1 / 10 := by
    apply le_antisymm
    · have hval : ∑ j : Fin 2, pA j * (flaggedR (HA j) (diagX (12 / 5))) ^ (2 : ℝ) = 1 / 10 := by
        rw [Fin.sum_univ_two, hHA0_r, hHA1_r]; simp only [pA, ↓reduceIte, h10, Real.rpow_two]; norm_num
      rw [← hval]
      exact csInf_le (hbdd_A 2) ⟨diagX (12 / 5), hdiagX_tr _, rfl⟩
    · unfold flaggedMoment
      have hne : { v : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 1 ∧
          v = ∑ j : Fin 2, pA j * (flaggedR (HA j) X) ^ (2 : ℝ) }.Nonempty := ⟨_, diagX (12 / 5), hdiagX_tr _, rfl⟩
      apply le_csInf hne
      rintro _ ⟨X, hX, rfl⟩
      rw [Fin.sum_univ_two]; simp only [pA, HA, ↓reduceIte, h10, Real.rpow_two]
      have h0 := diag2_flaggedR_ge 1 (1 / 2) X hX
      have h1 := diag2_flaggedR_ge 1 (3 / 4) X hX
      have hsq0 : (1 - (X 1 1).re / 2) ^ 2 ≤ (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else ((1 / 2 : ℝ) : ℂ)) X) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h0 2; rw [sq_abs] at this; convert this using 2; ring
      have hsq1 : (1 - (X 1 1).re / 4) ^ 2 ≤ (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else ((3 / 4 : ℝ) : ℂ)) X) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rw [sq_abs] at this; convert this using 2; ring
      nlinarith [sq_nonneg ((X 1 1).re - 12 / 5)]
  have hA_ub : ∀ s : ℝ, 2 ≤ s → flaggedMoment pA HA s ≤ 1 / 10 := fun s hs => by
    have hle : flaggedMoment pA HA s ≤ ∑ j : Fin 2, pA j * (flaggedR (HA j) (diagX (12 / 5))) ^ s :=
      csInf_le (hbdd_A s) ⟨diagX (12 / 5), hdiagX_tr _, rfl⟩
    refine hle.trans ?_
    rw [Fin.sum_univ_two, hHA0_r, hHA1_r]; simp only [pA, ↓reduceIte, h10]
    have h1 : (|1 * (1 - 12 / 5) + 1 / 2 * (12 / 5)| : ℝ) = 1 / 5 := by norm_num
    have h2 : (|1 * (1 - 12 / 5) + 3 / 4 * (12 / 5)| : ℝ) = 2 / 5 := by norm_num
    rw [h1, h2]
    have hp1 : (1 / 5 : ℝ) ^ s ≤ (1 / 5 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs
    have hp2 : (2 / 5 : ℝ) ^ s ≤ (2 / 5 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs
    rw [Real.rpow_two] at hp1 hp2; linarith
  have hA_cstar : flaggedCStar pA HA = 1 / 10 := by
    apply le_antisymm
    · unfold flaggedCStar
      have hne : { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment pA HA s }.Nonempty := ⟨_, 2, le_rfl, rfl⟩
      apply csSup_le hne; rintro _ ⟨s, hs, rfl⟩; exact hA_ub s hs
    · rw [← hA_c2]
      have hbdd_c : BddAbove { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment pA HA s } := by
        refine ⟨1 / 10, ?_⟩; rintro _ ⟨s, hs, rfl⟩; exact hA_ub s hs
      exact le_csSup hbdd_c ⟨2, le_rfl, rfl⟩
  have hA_Dfl : flaggedDfl pA HA = 13 / 32 := by
    let ρ1 : DensityMatrix 2 := ⟨diagX 1, by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [diagX], fun z => ?_⟩
      simp only [dotProduct, Matrix.mulVec, diagX, Fin.sum_univ_two, Matrix.diagonal_apply, Pi.star_apply]
      simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul, ↓reduceIte, h10, ite_self]
      rw [mul_zero, zero_add, mul_comm, Complex.star_def, Complex.mul_conj, Complex.le_def]
      exact ⟨by simp [Complex.normSq_nonneg], by simp⟩, hdiagX_tr 1⟩
    apply le_antisymm
    · have hval : ∑ j : Fin 2, pA j * (flaggedR (HA j) ρ1.mat) ^ 2 = 13 / 32 := by
        rw [Fin.sum_univ_two]; dsimp only [ρ1]; rw [hHA0_r, hHA1_r]; simp only [pA, ↓reduceIte, h10]; norm_num
      rw [← hval]
      have hbdd_d : BddBelow { v : ℝ | ∃ ρ : DensityMatrix 2, v = ∑ j : Fin 2, pA j * (flaggedR (HA j) ρ.mat) ^ 2 } := by
        refine ⟨0, ?_⟩; rintro _ ⟨ρ, rfl⟩
        exact Finset.sum_nonneg fun j _ => mul_nonneg (by dsimp [pA]; split_ifs <;> norm_num) (sq_nonneg _)
      exact csInf_le hbdd_d ⟨ρ1, rfl⟩
    · unfold flaggedDfl
      have hne : { v : ℝ | ∃ ρ : DensityMatrix 2, v = ∑ j : Fin 2, pA j * (flaggedR (HA j) ρ.mat) ^ 2 }.Nonempty := ⟨_, ρ1, rfl⟩
      apply le_csInf hne
      rintro _ ⟨ρ, rfl⟩
      rw [Fin.sum_univ_two]; simp only [pA, HA, ↓reduceIte, h10]
      have ⟨hx0, hx1⟩ := hstate_x ρ
      have h0 := diag2_flaggedR_ge 1 (1 / 2) ρ.mat ρ.trace_one
      have h1 := diag2_flaggedR_ge 1 (3 / 4) ρ.mat ρ.trace_one
      have hsq0 : (1 - (ρ.mat 1 1).re / 2) ^ 2 ≤ (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else ((1 / 2 : ℝ) : ℂ)) ρ.mat) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h0 2; rw [sq_abs] at this; convert this using 2; ring
      have hsq1 : (1 - (ρ.mat 1 1).re / 4) ^ 2 ≤ (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else ((3 / 4 : ℝ) : ℂ)) ρ.mat) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rw [sq_abs] at this; convert this using 2; ring
      nlinarith
  have hA_FA : sInf {r : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 1 ∧ r = ∑ j : Fin 2, pA j * flaggedR (HA j) X} = 1 / 4 := by
    apply le_antisymm
    · have hval : ∑ j : Fin 2, pA j * flaggedR (HA j) (diagX 2) = 1 / 4 := by
        rw [Fin.sum_univ_two, hHA0_r, hHA1_r]; simp only [pA, ↓reduceIte, h10]; norm_num
      rw [← hval]
      have hbdd_f : BddBelow {r : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 1 ∧ r = ∑ j : Fin 2, pA j * flaggedR (HA j) X} := by
        refine ⟨0, ?_⟩; rintro _ ⟨X, _, rfl⟩
        exact Finset.sum_nonneg fun j _ => mul_nonneg (by dsimp [pA]; split_ifs <;> norm_num) (norm_nonneg _)
      exact csInf_le hbdd_f ⟨diagX 2, hdiagX_tr 2, rfl⟩
    · have hne : {r : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 1 ∧ r = ∑ j : Fin 2, pA j * flaggedR (HA j) X}.Nonempty :=
        ⟨_, diagX 2, hdiagX_tr 2, rfl⟩
      apply le_csInf hne
      rintro _ ⟨X, hX, rfl⟩
      rw [Fin.sum_univ_two]; simp only [pA, HA, ↓reduceIte, h10]
      have h0 : |1 * (1 - (X 1 1).re) + 1 / 2 * (X 1 1).re| ≤
          flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else ((1 / 2 : ℝ) : ℂ)) X := by
        simpa using diag2_flaggedR_ge 1 (1 / 2) X hX
      have h1 : |1 * (1 - (X 1 1).re) + 3 / 4 * (X 1 1).re| ≤
          flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else ((3 / 4 : ℝ) : ℂ)) X := by
        simpa using diag2_flaggedR_ge 1 (3 / 4) X hX
      have htri : (1 / 2 : ℝ) ≤ |1 * (1 - (X 1 1).re) + 1 / 2 * (X 1 1).re| + |1 * (1 - (X 1 1).re) + 3 / 4 * (X 1 1).re| := by
        have h1' := le_abs_self (1 * (1 - (X 1 1).re) + 3 / 4 * (X 1 1).re)
        have h2' := neg_le_abs (1 * (1 - (X 1 1).re) + 1 / 2 * (X 1 1).re)
        have h3' := le_abs_self (1 * (1 - (X 1 1).re) + 1 / 2 * (X 1 1).re)
        linarith
      linarith
  -- Part (b)
  have hB_c2 : flaggedMoment pB HB 2 = 256 / 4369 := by
    apply le_antisymm
    · have hval : ∑ j : Fin 2, pB j * (flaggedR (HB j) (diagX (64 / 17))) ^ (2 : ℝ) = 256 / 4369 := by
        rw [Fin.sum_univ_two, hHB0_r, hHB1_r]; simp only [pB, ↓reduceIte, h10, Real.rpow_two]; norm_num
      rw [← hval]
      exact csInf_le (hbdd_B 2) ⟨diagX (64 / 17), hdiagX_tr _, rfl⟩
    · unfold flaggedMoment
      have hne : { v : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 1 ∧
          v = ∑ j : Fin 2, pB j * (flaggedR (HB j) X) ^ (2 : ℝ) }.Nonempty := ⟨_, diagX (64 / 17), hdiagX_tr _, rfl⟩
      apply le_csInf hne
      rintro _ ⟨X, hX, rfl⟩
      rw [Fin.sum_univ_two]; simp only [pB, HB, ↓reduceIte, h10, Real.rpow_two]
      have h0 := diag2_flaggedR_ge 1 (3 / 4) X hX
      have h1 := diag2_flaggedR_ge 0 1 X hX
      have hsq0 : (1 - (X 1 1).re / 4) ^ 2 ≤ (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else ((3 / 4 : ℝ) : ℂ)) X) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h0 2; rw [sq_abs] at this; convert this using 2; ring
      have hsq1 : ((X 1 1).re) ^ 2 ≤ (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (0 : ℂ) else (1 : ℂ)) X) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rw [sq_abs] at this; convert this using 2; ring
      nlinarith [sq_nonneg ((X 1 1).re - 64 / 17)]
  have hB_Dfl : flaggedDfl pB HB = 145 / 257 := by
    let ρ1 : DensityMatrix 2 := ⟨diagX 1, by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [diagX], fun z => ?_⟩
      simp only [dotProduct, Matrix.mulVec, diagX, Fin.sum_univ_two, Matrix.diagonal_apply, Pi.star_apply]
      simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul, ↓reduceIte, h10, ite_self]
      rw [mul_zero, zero_add, mul_comm, Complex.star_def, Complex.mul_conj, Complex.le_def]
      exact ⟨by simp [Complex.normSq_nonneg], by simp⟩, hdiagX_tr 1⟩
    apply le_antisymm
    · have hval : ∑ j : Fin 2, pB j * (flaggedR (HB j) ρ1.mat) ^ 2 = 145 / 257 := by
        rw [Fin.sum_univ_two]; dsimp only [ρ1]; rw [hHB0_r, hHB1_r]; simp only [pB, ↓reduceIte, h10]; norm_num
      rw [← hval]
      have hbdd_d : BddBelow { v : ℝ | ∃ ρ : DensityMatrix 2, v = ∑ j : Fin 2, pB j * (flaggedR (HB j) ρ.mat) ^ 2 } := by
        refine ⟨0, ?_⟩; rintro _ ⟨ρ, rfl⟩
        exact Finset.sum_nonneg fun j _ => mul_nonneg (by dsimp [pB]; split_ifs <;> norm_num) (sq_nonneg _)
      exact csInf_le hbdd_d ⟨ρ1, rfl⟩
    · unfold flaggedDfl
      have hne : { v : ℝ | ∃ ρ : DensityMatrix 2, v = ∑ j : Fin 2, pB j * (flaggedR (HB j) ρ.mat) ^ 2 }.Nonempty := ⟨_, ρ1, rfl⟩
      apply le_csInf hne
      rintro _ ⟨ρ, rfl⟩
      rw [Fin.sum_univ_two]; simp only [pB, HB, ↓reduceIte, h10]
      have ⟨hx0, hx1⟩ := hstate_x ρ
      have h0 := diag2_flaggedR_ge 1 (3 / 4) ρ.mat ρ.trace_one
      have h1 := diag2_flaggedR_ge 0 1 ρ.mat ρ.trace_one
      have hsq0 : (1 - (ρ.mat 1 1).re / 4) ^ 2 ≤ (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else ((3 / 4 : ℝ) : ℂ)) ρ.mat) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h0 2; rw [sq_abs] at this; convert this using 2; ring
      have hsq1 : ((ρ.mat 1 1).re) ^ 2 ≤ (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (0 : ℂ) else (1 : ℂ)) ρ.mat) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rw [sq_abs] at this; convert this using 2; ring
      nlinarith
  have hB_FA : sInf {r : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 1 ∧ r = ∑ j : Fin 2, pB j * flaggedR (HB j) X} = 4 / 257 := by
    apply le_antisymm
    · have hval : ∑ j : Fin 2, pB j * flaggedR (HB j) (diagX 4) = 4 / 257 := by
        rw [Fin.sum_univ_two, hHB0_r, hHB1_r]; simp only [pB, ↓reduceIte, h10]; norm_num
      rw [← hval]
      have hbdd_f : BddBelow {r : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 1 ∧ r = ∑ j : Fin 2, pB j * flaggedR (HB j) X} := by
        refine ⟨0, ?_⟩; rintro _ ⟨X, _, rfl⟩
        exact Finset.sum_nonneg fun j _ => mul_nonneg (by dsimp [pB]; split_ifs <;> norm_num) (norm_nonneg _)
      exact csInf_le hbdd_f ⟨diagX 4, hdiagX_tr 4, rfl⟩
    · have hne : {r : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 1 ∧ r = ∑ j : Fin 2, pB j * flaggedR (HB j) X}.Nonempty :=
        ⟨_, diagX 4, hdiagX_tr 4, rfl⟩
      apply le_csInf hne
      rintro _ ⟨X, hX, rfl⟩
      rw [Fin.sum_univ_two]; simp only [pB, HB, ↓reduceIte, h10]
      have h0 : |1 * (1 - (X 1 1).re) + 3 / 4 * (X 1 1).re| ≤
          flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else ((3 / 4 : ℝ) : ℂ)) X := by
        simpa using diag2_flaggedR_ge 1 (3 / 4) X hX
      have h1 : |0 * (1 - (X 1 1).re) + 1 * (X 1 1).re| ≤
          flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (0 : ℂ) else (1 : ℂ)) X := by
        simpa using diag2_flaggedR_ge 0 1 X hX
      have htri : (4 : ℝ) ≤ 4 * |1 * (1 - (X 1 1).re) + 3 / 4 * (X 1 1).re| + |0 * (1 - (X 1 1).re) + 1 * (X 1 1).re| := by
        have h1' := le_abs_self (1 * (1 - (X 1 1).re) + 3 / 4 * (X 1 1).re)
        have h2' := le_abs_self (0 * (1 - (X 1 1).re) + 1 * (X 1 1).re)
        linarith
      linarith [abs_nonneg (1 * (1 - (X 1 1).re) + 3 / 4 * (X 1 1).re)]
  have hB_c2_lt_c4 : flaggedMoment pB HB 2 < flaggedMoment pB HB 4 := by
    have hpB_pos : ∀ j : Fin 2, 0 < pB j := fun j => by fin_cases j <;> simp [pB]
    obtain ⟨X4, hX4_tr, hX4_eq⟩ := exists_min_flaggedMoment (by norm_num) pB hpB_pos HB 4 (by norm_num)
    by_contra hle; push Not at hle
    rw [hB_c2] at hle
    have h4 : ∑ j : Fin 2, pB j * (flaggedR (HB j) X4) ^ (4 : ℝ) ≤ 256 / 4369 := hX4_eq.symm ▸ hle
    rw [Fin.sum_univ_two] at h4
    simp only [pB, HB, ↓reduceIte, h10] at h4
    have hu4 : (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else ((3 / 4 : ℝ) : ℂ)) X4) ^ 4 ≤ 1 / 17 := by
      have hpos : 0 ≤ (1 / 257 : ℝ) * (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (0 : ℂ) else (1 : ℂ)) X4) ^ (4 : ℝ) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
      have hpow : (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else ((3 / 4 : ℝ) : ℂ)) X4) ^ (4 : ℝ) =
          (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else ((3 / 4 : ℝ) : ℂ)) X4) ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow] at h4; linarith
    have hv4 : (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (0 : ℂ) else (1 : ℂ)) X4) ^ 4 ≤ 256 / 17 := by
      have hpos : 0 ≤ (256 / 257 : ℝ) * (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else ((3 / 4 : ℝ) : ℂ)) X4) ^ (4 : ℝ) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
      have hpow : (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (0 : ℂ) else (1 : ℂ)) X4) ^ (4 : ℝ) =
          (flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (0 : ℂ) else (1 : ℂ)) X4) ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow] at h4; linarith
    have h0 : |1 * (1 - (X4 1 1).re) + 3 / 4 * (X4 1 1).re| ≤
        flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else ((3 / 4 : ℝ) : ℂ)) X4 := by
      simpa using diag2_flaggedR_ge 1 (3 / 4) X4 hX4_tr
    have h1 : |0 * (1 - (X4 1 1).re) + 1 * (X4 1 1).re| ≤
        flaggedR (Matrix.diagonal fun i : Fin 2 => if i = 0 then (0 : ℂ) else (1 : ℂ)) X4 := by
      simpa using diag2_flaggedR_ge 0 1 X4 hX4_tr
    have hu_lt : |1 * (1 - (X4 1 1).re) + 3 / 4 * (X4 1 1).re| < 1 / 2 := by
      have h4' : |1 * (1 - (X4 1 1).re) + 3 / 4 * (X4 1 1).re| ^ 4 ≤ 1 / 17 :=
        (pow_le_pow_left₀ (abs_nonneg _) h0 4).trans hu4
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hge 4
      linarith
    have hv_lt : |0 * (1 - (X4 1 1).re) + 1 * (X4 1 1).re| < 2 := by
      have h4' : |0 * (1 - (X4 1 1).re) + 1 * (X4 1 1).re| ^ 4 ≤ 256 / 17 :=
        (pow_le_pow_left₀ (abs_nonneg _) h1 4).trans hv4
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hge 4
      linarith
    have h1' := le_abs_self (1 * (1 - (X4 1 1).re) + 3 / 4 * (X4 1 1).re)
    have h2' := le_abs_self (0 * (1 - (X4 1 1).re) + 1 * (X4 1 1).re)
    linarith
  have hB_c4_le_cstar : flaggedMoment pB HB 4 ≤ flaggedCStar pB HB := by
    have hpB_pos : ∀ j : Fin 2, 0 < pB j := fun j => by fin_cases j <;> simp [pB]
    have hpB_sum : ∑ j : Fin 2, pB j = 1 := by rw [Fin.sum_univ_two]; simp [pB]; norm_num
    have hHB_op : ∀ j : Fin 2, opNorm (HB j) ≤ 1 := fun j => by
      rw [opNorm_le_iff zero_le_one]; intro x; rw [one_pow, one_mul]
      fin_cases j
      · dsimp [HB]
        simp [vecNormSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]
        nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
      · dsimp [HB]
        simp [vecNormSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]
    have hbdd_c : BddAbove { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment pB HB s } := by
      refine ⟨1, ?_⟩; rintro _ ⟨s, hs, rfl⟩
      exact (flaggedMoment_bounds (by norm_num) pB hpB_pos hpB_sum HB hHB_op s hs).2.1.trans
        (flaggedMoment_bounds (by norm_num) pB hpB_pos hpB_sum HB hHB_op s hs).2.2
    exact le_csSup hbdd_c ⟨4, by norm_num, rfl⟩
  have hB_cstar_lt_Dfl : flaggedCStar pB HB < flaggedDfl pB HB := by
    have hub : ∀ s : ℝ, 2 ≤ s → flaggedMoment pB HB s ≤ 110 / 257 := by
      intro s hs
      by_cases hs3 : s ≤ 3
      · have hle : flaggedMoment pB HB s ≤ ∑ j : Fin 2, pB j * (flaggedR (HB j) (diagX (3 / 2))) ^ s :=
          csInf_le (hbdd_B s) ⟨diagX (3 / 2), hdiagX_tr _, rfl⟩
        refine hle.trans ?_
        rw [Fin.sum_univ_two, hHB0_r, hHB1_r]; simp only [pB, ↓reduceIte, h10]
        have h1 : (|1 * (1 - 3 / 2) + 3 / 4 * (3 / 2)| : ℝ) = 5 / 8 := by norm_num
        have h2 : (|0 * (1 - 3 / 2) + 1 * (3 / 2)| : ℝ) = 3 / 2 := by norm_num
        rw [h1, h2]
        have hp1 : (5 / 8 : ℝ) ^ s ≤ (5 / 8 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs
        have hp2 : (3 / 2 : ℝ) ^ s ≤ (3 / 2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs3
        rw [Real.rpow_two] at hp1
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp2
        linarith
      · push Not at hs3
        have hle : flaggedMoment pB HB s ≤ ∑ j : Fin 2, pB j * (flaggedR (HB j) (diagX 1)) ^ s :=
          csInf_le (hbdd_B s) ⟨diagX 1, hdiagX_tr _, rfl⟩
        refine hle.trans ?_
        rw [Fin.sum_univ_two, hHB0_r, hHB1_r]; simp only [pB, ↓reduceIte, h10]
        have h1 : (|1 * (1 - 1) + 3 / 4 * 1| : ℝ) = 3 / 4 := by norm_num
        have h2 : (|0 * (1 - 1) + 1 * 1| : ℝ) = 1 := by norm_num
        rw [h1, h2, Real.one_rpow]
        have hp1 : (3 / 4 : ℝ) ^ s ≤ (3 / 4 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs3.le
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp1
        linarith
    have hle : flaggedCStar pB HB ≤ 110 / 257 := by
      unfold flaggedCStar
      have hne : { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment pB HB s }.Nonempty := ⟨_, 2, le_rfl, rfl⟩
      apply csSup_le hne; rintro _ ⟨s, hs, rfl⟩; exact hub s hs
    rw [hB_Dfl]; linarith
  exact ⟨⟨hA_c2, hA_cstar, hA_Dfl, hA_FA⟩,
    ⟨hB_c2, hB_Dfl, hB_FA, by rw [hB_c2]; norm_num, hB_c2_lt_c4, hB_c4_le_cstar, hB_cstar_lt_Dfl⟩⟩

/-! ## Section 6: Effective Approximability of `c_⋆` (Theorem 2(a) & Appendix A) -/

/-- Exact Gaussian rational `a + b i` represented as `(a, b) : ℚ × ℚ`. -/
abbrev GaussRat := ℚ × ℚ

def grZero : GaussRat := (0, 0)
def grOne : GaussRat := (1, 0)
def grAdd (x y : GaussRat) : GaussRat := (x.1 + y.1, x.2 + y.2)
def grSub (x y : GaussRat) : GaussRat := (x.1 - y.1, x.2 - y.2)
def grMul (x y : GaussRat) : GaussRat := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def grConj (x : GaussRat) : GaussRat := (x.1, -x.2)
def grNormSq (x : GaussRat) : ℚ := x.1 ^ 2 + x.2 ^ 2

/-- Embedding of a Gaussian rational into `ℂ`. -/
noncomputable def grToComplex (x : GaussRat) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * Complex.I

/-- Embedding of a Gaussian-rational matrix into `Matrix (Fin dA) (Fin dA) ℂ`. -/
noncomputable def grMatToComplex {dA : ℕ} (M : Matrix (Fin dA) (Fin dA) GaussRat) :
    Matrix (Fin dA) (Fin dA) ℂ :=
  Matrix.of fun i j => grToComplex (M i j)

/-- Embedding of a Gaussian-rational vector into `Fin n → ℂ`. -/
noncomputable def grVecToComplex {n : ℕ} (u : Fin n → GaussRat) : Fin n → ℂ :=
  fun i => grToComplex (u i)

private lemma grToComplex_inj {x y : GaussRat} (h : grToComplex x = grToComplex y) : x = y := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [grToComplex, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, Complex.ratCast_re, Complex.ratCast_im] at hre him
  exact Prod.ext (Rat.cast_injective hre) (Rat.cast_injective him)

private lemma grToComplex_zero : grToComplex grZero = 0 := by simp [grToComplex, grZero]
private lemma grToComplex_one : grToComplex grOne = 1 := by simp [grToComplex, grOne]

private lemma grToComplex_add (x y : GaussRat) :
    grToComplex (grAdd x y) = grToComplex x + grToComplex y := by
  apply Complex.ext <;> simp [grToComplex, grAdd] <;> ring

private lemma grToComplex_sub (x y : GaussRat) :
    grToComplex (grSub x y) = grToComplex x - grToComplex y := by
  apply Complex.ext <;> simp [grToComplex, grSub] <;> ring

private lemma grToComplex_mul (x y : GaussRat) :
    grToComplex (grMul x y) = grToComplex x * grToComplex y := by
  apply Complex.ext <;> simp [grToComplex, grMul] <;> ring

private lemma grToComplex_conj (x : GaussRat) :
    grToComplex (grConj x) = star (grToComplex x) := by
  apply Complex.ext <;> simp [grToComplex, grConj]

private lemma grToComplex_norm_sq (x : GaussRat) :
    ‖grToComplex x‖ ^ 2 = (grNormSq x : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [grToComplex, grNormSq, Complex.add_re, Complex.mul_re, Complex.ratCast_re,
    Complex.I_re, Complex.ratCast_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, Rat.cast_add, Rat.cast_pow]
  ring

private lemma grNormSq_nonneg (x : GaussRat) : 0 ≤ grNormSq x := by
  dsimp [grNormSq]; positivity

private lemma grNormSq_eq_zero_iff (x : GaussRat) : grNormSq x = 0 ↔ x = grZero := by
  constructor
  · intro h
    dsimp [grNormSq] at h
    have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    have h2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    exact Prod.ext h1 h2
  · rintro rfl; simp [grNormSq, grZero]

/-- Computable sum of a finite family of Gaussian rationals. -/
def grSum {n : ℕ} (f : Fin n → GaussRat) : GaussRat :=
  (∑ i : Fin n, (f i).1, ∑ i : Fin n, (f i).2)

private lemma grToComplex_grSum {n : ℕ} (f : Fin n → GaussRat) :
    grToComplex (grSum f) = ∑ i : Fin n, grToComplex (f i) := by
  apply Complex.ext <;> simp [grToComplex, grSum, Complex.re_sum, Complex.im_sum]

/-- Computable exact decision procedure for `H ∈ 𝕋 I_A` on Gaussian-rational matrices. -/
def isScalarPhaseGR {dA : ℕ} (hdA : 0 < dA) (H : Matrix (Fin dA) (Fin dA) GaussRat) : Bool :=
  let c := H ⟨0, hdA⟩ ⟨0, hdA⟩
  decide (grNormSq c = 1) &&
    (List.finRange dA).all fun i => (List.finRange dA).all fun j =>
      decide (H i j = if i = j then c else grZero)

lemma isScalarPhaseGR_iff {dA : ℕ} (hdA : 0 < dA) (H : Matrix (Fin dA) (Fin dA) GaussRat) :
    isScalarPhaseGR hdA H = true ↔ IsScalarPhase (grMatToComplex H) := by
  unfold isScalarPhaseGR IsScalarPhase
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨hc1, hmat⟩
    refine ⟨grToComplex (H ⟨0, hdA⟩ ⟨0, hdA⟩), ?_, ?_⟩
    · have hsq : ‖grToComplex (H ⟨0, hdA⟩ ⟨0, hdA⟩)‖ ^ 2 = 1 := by
        rw [grToComplex_norm_sq, hc1]; norm_num
      nlinarith [norm_nonneg (grToComplex (H ⟨0, hdA⟩ ⟨0, hdA⟩))]
    · ext i j
      simp only [grMatToComplex, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [hmat i j]
      split_ifs <;> simp [grToComplex_zero]
  · rintro ⟨c, hc_norm, hmat⟩
    have hc_eq : grToComplex (H ⟨0, hdA⟩ ⟨0, hdA⟩) = c := by
      have h00 := congrFun (congrFun hmat ⟨0, hdA⟩) ⟨0, hdA⟩
      simpa [grMatToComplex] using h00
    refine ⟨?_, fun i j => ?_⟩
    · have hsq : (grNormSq (H ⟨0, hdA⟩ ⟨0, hdA⟩) : ℝ) = 1 := by
        rw [← grToComplex_norm_sq, hc_eq, hc_norm, one_pow]
      exact_mod_cast hsq
    · apply grToComplex_inj
      have hij := congrFun (congrFun hmat i) j
      simp only [grMatToComplex, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij
      rw [hij]
      split_ifs <;> simp [hc_eq, grToComplex_zero]

/-- Computable Hermitian inner product and squared norm on `Fin n → GaussRat`. -/
def vecDotGR {n : ℕ} (u v : Fin n → GaussRat) : GaussRat :=
  grSum fun i => grMul (grConj (u i)) (v i)

def vecNormSqGR {n : ℕ} (u : Fin n → GaussRat) : ℚ :=
  ∑ i : Fin n, grNormSq (u i)

def vecSubSmulGR {n : ℕ} (v : Fin n → GaussRat) (c : GaussRat) (u : Fin n → GaussRat) :
    Fin n → GaussRat :=
  fun i => grSub (v i) (grMul c (u i))

def projStepGR {n : ℕ} (u v : Fin n → GaussRat) : Fin n → GaussRat :=
  let nsq := vecNormSqGR u
  if nsq = 0 then v
  else
    let ip := vecDotGR u v
    vecSubSmulGR v (ip.1 / nsq, ip.2 / nsq) u

def orthResidualGR {n : ℕ} (basis : List (Fin n → GaussRat)) (v : Fin n → GaussRat) :
    Fin n → GaussRat :=
  basis.foldl (fun w u => projStepGR u w) v

def gramSchmidtGR {n : ℕ} (L : List (Fin n → GaussRat)) : List (Fin n → GaussRat) :=
  L.foldl (fun basis v =>
    let r := orthResidualGR basis v
    if vecNormSqGR r = 0 then basis else basis ++ [r]) []

private lemma vecDotGR_toComplex {n : ℕ} (u v : Fin n → GaussRat) :
    grToComplex (vecDotGR u v) = vecInner (grVecToComplex u) (grVecToComplex v) := by
  simp only [vecDotGR, grToComplex_grSum, vecInner, grVecToComplex]
  refine Finset.sum_congr rfl fun i _ => by rw [grToComplex_mul, grToComplex_conj]

private lemma vecNormSqGR_toReal {n : ℕ} (u : Fin n → GaussRat) :
    (vecNormSqGR u : ℝ) = vecNormSq (grVecToComplex u) := by
  simp only [vecNormSqGR, vecNormSq, grVecToComplex, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => (grToComplex_norm_sq (u i)).symm

private lemma vecNormSqGR_nonneg {n : ℕ} (u : Fin n → GaussRat) : 0 ≤ vecNormSqGR u :=
  Finset.sum_nonneg fun i _ => grNormSq_nonneg (u i)

private lemma vecNormSqGR_eq_zero_iff {n : ℕ} (u : Fin n → GaussRat) :
    vecNormSqGR u = 0 ↔ grVecToComplex u = 0 := by
  constructor
  · intro h
    ext i
    have hi : grNormSq (u i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => grNormSq_nonneg (u j))).mp h i (Finset.mem_univ i)
    have h0 := (grNormSq_eq_zero_iff (u i)).mp hi
    simp [grVecToComplex, h0, grToComplex_zero]
  · intro h
    apply Finset.sum_eq_zero; intro i _
    have hi : grToComplex (u i) = 0 := congrFun h i
    rw [← grToComplex_zero] at hi
    rw [grToComplex_inj hi]; simp [grNormSq, grZero]

/-- Orthogonal basis predicate over `GaussRat`: every vector has positive norm and distinct
    vectors are mutually orthogonal. -/
private def IsOrthBasisGR {n : ℕ} (B : List (Fin n → GaussRat)) : Prop :=
  (∀ u ∈ B, 0 < vecNormSqGR u) ∧ B.Pairwise (fun u v => vecDotGR u v = grZero)

private lemma projStepGR_toComplex {n : ℕ} (u v : Fin n → GaussRat) (hu : vecNormSqGR u ≠ 0) :
    grVecToComplex (projStepGR u v) =
      grVecToComplex v - (vecInner (grVecToComplex u) (grVecToComplex v) / (vecNormSqGR u : ℂ)) • grVecToComplex u := by
  ext i
  simp only [projStepGR, hu, ↓reduceIte, vecSubSmulGR, grVecToComplex, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, grToComplex_sub, grToComplex_mul]
  congr 2
  rw [← vecDotGR_toComplex]
  have hcast : (vecNormSqGR u : ℂ) ≠ 0 := by exact_mod_cast hu
  apply Complex.ext <;> simp [grToComplex, Complex.div_re, Complex.div_im] <;> field_simp [show (vecNormSqGR u : ℝ) ≠ 0 by exact_mod_cast hu]

private lemma projStepGR_orth_self {n : ℕ} (u v : Fin n → GaussRat) (hu : 0 < vecNormSqGR u) :
    vecDotGR u (projStepGR u v) = grZero := by
  apply grToComplex_inj
  rw [grToComplex_zero, vecDotGR_toComplex, projStepGR_toComplex u v hu.ne']
  have hnsq : vecInner (grVecToComplex u) (grVecToComplex u) = (vecNormSqGR u : ℂ) := by
    rw [vecInner_self, ← vecNormSqGR_toReal]; norm_cast
  have hne : (vecNormSqGR u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  set c : ℂ := vecInner (grVecToComplex u) (grVecToComplex v) / (vecNormSqGR u : ℂ)
  have hsub : vecInner (grVecToComplex u) (grVecToComplex v - c • grVecToComplex u) =
      vecInner (grVecToComplex u) (grVecToComplex v) - c * vecInner (grVecToComplex u) (grVecToComplex u) := by
    simp only [vecInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsub, hnsq]; dsimp only [c]; rw [div_mul_cancel₀ _ hne, sub_self]

private lemma projStepGR_preserves_orth {n : ℕ} (w u v : Fin n → GaussRat) (hu : 0 < vecNormSqGR u)
    (hwu : vecDotGR w u = grZero) (hwv : vecDotGR w v = grZero) :
    vecDotGR w (projStepGR u v) = grZero := by
  apply grToComplex_inj
  rw [grToComplex_zero, vecDotGR_toComplex, projStepGR_toComplex u v hu.ne']
  have h1 : vecInner (grVecToComplex w) (grVecToComplex u) = 0 := by
    rw [← vecDotGR_toComplex, hwu, grToComplex_zero]
  have h2 : vecInner (grVecToComplex w) (grVecToComplex v) = 0 := by
    rw [← vecDotGR_toComplex, hwv, grToComplex_zero]
  set c : ℂ := vecInner (grVecToComplex u) (grVecToComplex v) / (vecNormSqGR u : ℂ)
  have hsub : vecInner (grVecToComplex w) (grVecToComplex v - c • grVecToComplex u) =
      vecInner (grVecToComplex w) (grVecToComplex v) - c * vecInner (grVecToComplex w) (grVecToComplex u) := by
    simp only [vecInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsub, h1, h2, mul_zero, sub_zero]

private lemma orthResidualGR_sub_mem_span {n : ℕ} (B : List (Fin n → GaussRat))
    (hB : ∀ u ∈ B, 0 < vecNormSqGR u) (v : Fin n → GaussRat) :
    grVecToComplex v - grVecToComplex (orthResidualGR B v) ∈
      Submodule.span ℂ (grVecToComplex '' { u | u ∈ B }) := by
  induction B generalizing v with
  | nil => simp [orthResidualGR]
  | cons u rest ih =>
    have hfold : orthResidualGR (u :: rest) v = orthResidualGR rest (projStepGR u v) := rfl
    rw [hfold]
    have hu : 0 < vecNormSqGR u := hB u (by simp)
    have hrest : ∀ w ∈ rest, 0 < vecNormSqGR w := fun w hw => hB w (List.mem_cons_of_mem u hw)
    have h1 := ih hrest (projStepGR u v)
    have hmono : Submodule.span ℂ (grVecToComplex '' { w | w ∈ rest }) ≤
        Submodule.span ℂ (grVecToComplex '' { w | w ∈ u :: rest }) :=
      Submodule.span_mono (Set.image_mono fun w hw => List.mem_cons_of_mem u hw)
    have hstep : grVecToComplex v - grVecToComplex (projStepGR u v) ∈
        Submodule.span ℂ (grVecToComplex '' { w | w ∈ u :: rest }) := by
      rw [projStepGR_toComplex u v hu.ne', sub_sub_cancel]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, by simp, rfl⟩)
    have hcomb : grVecToComplex v - grVecToComplex (orthResidualGR rest (projStepGR u v)) =
        (grVecToComplex v - grVecToComplex (projStepGR u v)) +
        (grVecToComplex (projStepGR u v) - grVecToComplex (orthResidualGR rest (projStepGR u v))) := by
      abel
    rw [hcomb]
    exact Submodule.add_mem _ hstep (hmono h1)

private lemma orthResidualGR_preserves_orth {n : ℕ} (B : List (Fin n → GaussRat))
    (hB : ∀ u ∈ B, 0 < vecNormSqGR u) (w v : Fin n → GaussRat)
    (hwB : ∀ u ∈ B, vecDotGR w u = grZero) (hwv : vecDotGR w v = grZero) :
    vecDotGR w (orthResidualGR B v) = grZero := by
  induction B generalizing v with
  | nil => simpa [orthResidualGR] using hwv
  | cons u rest ih =>
    simp only [orthResidualGR, List.foldl_cons]
    exact ih (fun z hz => hB z (by simp [hz])) (projStepGR u v)
      (fun z hz => hwB z (by simp [hz]))
      (projStepGR_preserves_orth w u v (hB u (by simp)) (hwB u (by simp)) hwv)

private lemma orthResidualGR_orth {n : ℕ} (B : List (Fin n → GaussRat))
    (hB : IsOrthBasisGR B) (v : Fin n → GaussRat) :
    ∀ u ∈ B, vecDotGR u (orthResidualGR B v) = grZero := by
  induction B generalizing v with
  | nil => intro u hu; simp at hu
  | cons u₀ rest ih =>
    intro u hu
    simp only [orthResidualGR, List.foldl_cons]
    have hrest : IsOrthBasisGR rest :=
      ⟨fun w hw => hB.1 w (by simp [hw]), (List.pairwise_cons.mp hB.2).2⟩
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact orthResidualGR_preserves_orth rest hrest.1 u (projStepGR u v)
        (List.pairwise_cons.mp hB.2).1 (projStepGR_orth_self u v (hB.1 u (by simp)))
    · exact ih hrest (projStepGR u₀ v) u hmem

private lemma vecDotGR_symm_zero {n : ℕ} {u v : Fin n → GaussRat} (h : vecDotGR u v = grZero) :
    vecDotGR v u = grZero := by
  apply grToComplex_inj
  rw [grToComplex_zero, vecDotGR_toComplex]
  have h1 : vecInner (grVecToComplex u) (grVecToComplex v) = 0 := by
    rw [← vecDotGR_toComplex, h, grToComplex_zero]
  have h2 : vecInner (grVecToComplex v) (grVecToComplex u) = star (vecInner (grVecToComplex u) (grVecToComplex v)) := by
    simp [vecInner, star_sum, star_mul', mul_comm]
  rw [h2, h1, star_zero]

private lemma gramSchmidtGR_spec {n : ℕ} (L : List (Fin n → GaussRat)) :
    let B := gramSchmidtGR L
    IsOrthBasisGR B ∧
    Submodule.span ℂ (grVecToComplex '' { u | u ∈ B }) =
      Submodule.span ℂ (grVecToComplex '' { v | v ∈ L }) := by
  -- Generalize the foldl accumulator
  suffices hgen : ∀ (L acc : List (Fin n → GaussRat)), IsOrthBasisGR acc →
      let B := L.foldl (fun basis v =>
        let r := orthResidualGR basis v
        if vecNormSqGR r = 0 then basis else basis ++ [r]) acc
      IsOrthBasisGR B ∧
      Submodule.span ℂ (grVecToComplex '' { u | u ∈ B }) =
        Submodule.span ℂ (grVecToComplex '' { u | u ∈ acc } ∪ grVecToComplex '' { v | v ∈ L }) by
    simpa [gramSchmidtGR] using hgen L [] ⟨fun _ h => by simp at h, List.Pairwise.nil⟩
  intro L
  induction L with
  | nil =>
    intro acc hacc
    exact ⟨hacc, by simp⟩
  | cons v rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    set r := orthResidualGR acc v
    have hsub_mem : grVecToComplex v - grVecToComplex r ∈
        Submodule.span ℂ (grVecToComplex '' { u | u ∈ acc }) :=
      orthResidualGR_sub_mem_span acc hacc.1 v
    by_cases hr0 : vecNormSqGR r = 0
    · rw [if_pos hr0]
      obtain ⟨hB_orth, hB_span⟩ := ih acc hacc
      refine ⟨hB_orth, ?_⟩
      rw [hB_span]
      have hv_mem : grVecToComplex v ∈ Submodule.span ℂ (grVecToComplex '' { u | u ∈ acc }) := by
        have hr_zero := (vecNormSqGR_eq_zero_iff r).mp hr0
        simpa [hr_zero] using hsub_mem
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro x (hx | ⟨w, hw, rfl⟩)
        · exact Submodule.subset_span (Or.inl hx)
        · exact Submodule.subset_span (Or.inr ⟨w, List.mem_cons_of_mem v hw, rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro x (hx | ⟨w, hw, rfl⟩)
        · exact Submodule.subset_span (Or.inl hx)
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact Submodule.span_mono Set.subset_union_left hv_mem
          · exact Submodule.subset_span (Or.inr ⟨w, hw', rfl⟩)
    · rw [if_neg hr0]
      have hr_pos : 0 < vecNormSqGR r := lt_of_le_of_ne (vecNormSqGR_nonneg r) (Ne.symm hr0)
      have hacc' : IsOrthBasisGR (acc ++ [r]) := by
        refine ⟨fun u hu => ?_, ?_⟩
        · rcases List.mem_append.mp hu with h1 | h2
          · exact hacc.1 u h1
          · rw [List.mem_singleton.mp h2]; exact hr_pos
        · rw [List.pairwise_append]
          exact ⟨hacc.2, List.pairwise_singleton _ _, fun u hu w hw => by
            rw [List.mem_singleton.mp hw]; exact orthResidualGR_orth acc hacc v u hu⟩
      obtain ⟨hB_orth, hB_span⟩ := ih (acc ++ [r]) hacc'
      refine ⟨hB_orth, ?_⟩
      rw [hB_span]
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro x (⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩)
        · rcases List.mem_append.mp hu with h1 | h2
          · exact Submodule.subset_span (Or.inl ⟨u, h1, rfl⟩)
          · rw [List.mem_singleton.mp h2]
            have hr_eq : grVecToComplex r = grVecToComplex v - (grVecToComplex v - grVecToComplex r) := by abel
            rw [hr_eq]
            exact Submodule.sub_mem _ (Submodule.subset_span (Or.inr ⟨v, List.mem_cons_self, rfl⟩))
              (Submodule.span_mono Set.subset_union_left hsub_mem)
        · exact Submodule.subset_span (Or.inr ⟨w, List.mem_cons_of_mem v hw, rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro x (⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact Submodule.subset_span (Or.inl ⟨u, List.mem_append_left _ hu, rfl⟩)
        · rcases List.mem_cons.mp hw with rfl | hw'
          · have hv_eq : grVecToComplex w = grVecToComplex r + (grVecToComplex w - grVecToComplex r) := by abel
            rw [hv_eq]
            exact Submodule.add_mem _
              (Submodule.subset_span (Or.inl ⟨r, List.mem_append_right _ (List.mem_singleton_self r), rfl⟩))
              (Submodule.span_mono (fun y hy => Or.inl (by rcases hy with ⟨u, hu, rfl⟩; exact ⟨u, List.mem_append_left _ hu, rfl⟩)) hsub_mem)
          · exact Submodule.subset_span (Or.inr ⟨w, hw', rfl⟩)

private lemma orthResidualGR_eq_zero_iff {n : ℕ} (B : List (Fin n → GaussRat))
    (hB : IsOrthBasisGR B) (v : Fin n → GaussRat) :
    vecNormSqGR (orthResidualGR B v) = 0 ↔
      grVecToComplex v ∈ Submodule.span ℂ (grVecToComplex '' { u | u ∈ B }) := by
  set r := orthResidualGR B v
  have hsub := orthResidualGR_sub_mem_span B hB.1 v
  constructor
  · intro hr0
    have h0 := (vecNormSqGR_eq_zero_iff r).mp hr0
    simpa [r, h0] using hsub
  · intro hv_mem
    have hr_mem : grVecToComplex r ∈ Submodule.span ℂ (grVecToComplex '' { u | u ∈ B }) := by
      have : grVecToComplex r = grVecToComplex v - (grVecToComplex v - grVecToComplex r) := by abel
      rw [this]; exact Submodule.sub_mem _ hv_mem hsub
    -- `r` is orthogonal to every generator of the span, hence `⟨r, r⟩ = 0`
    have horth_span : ∀ w ∈ Submodule.span ℂ (grVecToComplex '' { u | u ∈ B }),
        vecInner w (grVecToComplex r) = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨u, hu, rfl⟩
        rw [← vecDotGR_toComplex, orthResidualGR_orth B hB v u hu, grToComplex_zero]
      · simp [vecInner]
      · intro x y _ _ hx hy
        have hadd : vecInner (x + y) (grVecToComplex r) = vecInner x (grVecToComplex r) + vecInner y (grVecToComplex r) := by
          simp only [vecInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
        rw [hadd, hx, hy, add_zero]
      · intro c x _ hx
        simp only [vecInner, Pi.smul_apply, smul_eq_mul, star_mul']
        have hmul : ∑ i : Fin n, star c * star (x i) * grVecToComplex r i =
            star c * vecInner x (grVecToComplex r) := by
          rw [vecInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hmul, hx, mul_zero]
    have hrr : vecInner (grVecToComplex r) (grVecToComplex r) = 0 := horth_span _ hr_mem
    rw [vecInner_self, ← vecNormSqGR_toReal] at hrr
    have hrr_real : (vecNormSqGR r : ℝ) = 0 := by exact_mod_cast hrr
    exact_mod_cast hrr_real

/-- Orthogonal coordinate expansion of any vector in `span B`. -/
private lemma orthBasis_coords {n : ℕ} (B : List (Fin n → GaussRat)) (hB : IsOrthBasisGR B)
    (v : Fin n → ℂ) (hv : v ∈ Submodule.span ℂ (grVecToComplex '' { u | u ∈ B })) :
    let α : Fin B.length → ℂ := fun l =>
      vecInner (grVecToComplex (B.get l)) v / (vecNormSqGR (B.get l) : ℂ)
    (v = fun i => ∑ l : Fin B.length, α l * grVecToComplex (B.get l) i) ∧
    (∑ l : Fin B.length, ‖α l‖ ^ 2 * (vecNormSqGR (B.get l) : ℝ) = vecNormSq v) := by
  intro α
  let w : Fin n → ℂ := fun i => ∑ l : Fin B.length, α l * grVecToComplex (B.get l) i
  have hw_mem : w ∈ Submodule.span ℂ (grVecToComplex '' { u | u ∈ B }) := by
    have heq : w = ∑ l : Fin B.length, α l • grVecToComplex (B.get l) := by
      ext i; simp [w, Finset.sum_apply]
    rw [heq]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨B.get l, List.get_mem B l, rfl⟩)
  have hpair : ∀ l₁ l₂ : Fin B.length, l₁ ≠ l₂ →
      vecInner (grVecToComplex (B.get l₁)) (grVecToComplex (B.get l₂)) = 0 := by
    intro l₁ l₂ hne
    rw [← vecDotGR_toComplex]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · rw [List.pairwise_iff_get.mp hB.2 l₁ l₂ hlt, grToComplex_zero]
    · rw [vecDotGR_symm_zero (List.pairwise_iff_get.mp hB.2 l₂ l₁ hgt), grToComplex_zero]
  have horth_diff : ∀ l : Fin B.length, vecInner (grVecToComplex (B.get l)) (v - w) = 0 := by
    intro l
    have hinner_w : vecInner (grVecToComplex (B.get l)) w = vecInner (grVecToComplex (B.get l)) v := by
      simp only [vecInner, w, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single l]
      · have h1 : ∑ i : Fin n, star (grVecToComplex (B.get l) i) * (α l * grVecToComplex (B.get l) i) =
            α l * vecInner (grVecToComplex (B.get l)) (grVecToComplex (B.get l)) := by
          rw [vecInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, vecInner_self, ← vecNormSqGR_toReal]
        have hpos := hB.1 (B.get l) (List.get_mem B l)
        have hne : (vecNormSqGR (B.get l) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        dsimp only [α]; norm_cast; exact div_mul_cancel₀ _ hne
      · intro l' _ hl'
        have h1 : ∑ i : Fin n, star (grVecToComplex (B.get l) i) * (α l' * grVecToComplex (B.get l') i) =
            α l' * vecInner (grVecToComplex (B.get l)) (grVecToComplex (B.get l')) := by
          rw [vecInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, hpair l l' hl'.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [vecInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    change vecInner (grVecToComplex (B.get l)) v - vecInner (grVecToComplex (B.get l)) w = 0
    rw [hinner_w, sub_self]
  have hdiff_zero : v - w = 0 := by
    have hmem : v - w ∈ Submodule.span ℂ (grVecToComplex '' { u | u ∈ B }) := Submodule.sub_mem _ hv hw_mem
    have hinner0 : ∀ z ∈ Submodule.span ℂ (grVecToComplex '' { u | u ∈ B }), vecInner z (v - w) = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨u, hu, rfl⟩
        obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hu
        exact horth_diff l
      · simp [vecInner]
      · intro x y _ _ hx hy
        have hadd : vecInner (x + y) (v - w) = vecInner x (v - w) + vecInner y (v - w) := by
          simp only [vecInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
        rw [hadd, hx, hy, add_zero]
      · intro c x _ hx
        simp only [vecInner, Pi.smul_apply, smul_eq_mul, star_mul']
        have hmul : ∑ i : Fin n, star c * star (x i) * (v - w) i = star c * vecInner x (v - w) := by
          rw [vecInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hmul, hx, mul_zero]
    have hself := hinner0 (v - w) hmem
    rw [vecInner_self] at hself
    have hnorm0 : vecNormSq (v - w) = 0 := by exact_mod_cast hself
    ext i
    have hi : ‖(v - w) i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖(v - w) j‖)).mp hnorm0 i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  have hvw : v = w := sub_eq_zero.mp hdiff_zero
  refine ⟨hvw, ?_⟩
  have hpyth : (vecNormSq v : ℂ) = ∑ l : Fin B.length, ((‖α l‖ ^ 2 * (vecNormSqGR (B.get l) : ℝ) : ℝ) : ℂ) := by
    rw [← vecInner_self, hvw]
    simp only [vecInner, w, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single l]
    · have h1 : ∑ i : Fin n, star (α l) * star (grVecToComplex (B.get l) i) * (α l * grVecToComplex (B.get l) i) =
          (star (α l) * α l) * vecInner (grVecToComplex (B.get l)) (grVecToComplex (B.get l)) := by
        rw [vecInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, vecInner_self, ← vecNormSqGR_toReal]
      have hsq : star (α l) * α l = ((‖α l‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq]; push_cast; ring
    · intro l' _ hl'
      have h1 : ∑ i : Fin n, star (α l') * star (grVecToComplex (B.get l') i) * (α l * grVecToComplex (B.get l) i) =
          (star (α l') * α l) * vecInner (grVecToComplex (B.get l')) (grVecToComplex (B.get l)) := by
        rw [vecInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hpair l' l hl', mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← Complex.ofReal_sum] at hpyth
  exact (Complex.ofReal_injective hpyth).symm

/-- Vectorization of a `dA × dA` Gaussian-rational matrix. -/
def matToVecGR {dA : ℕ} (M : Matrix (Fin dA) (Fin dA) GaussRat) : Fin (dA * dA) → GaussRat :=
  fun idx => let q := finProdFinEquiv.symm idx; M q.1 q.2

/-- Computable exact decision procedure for `I_A ∉ span{H_1, ..., H_m}` (i.e., `c_⋆ = 0`). -/
def zeroTestGR {m dA : ℕ} (H : Fin m → Matrix (Fin dA) (Fin dA) GaussRat) : Bool :=
  let B := gramSchmidtGR (List.ofFn fun j => matToVecGR (H j))
  let idM : Matrix (Fin dA) (Fin dA) GaussRat := Matrix.of fun i j => if i = j then grOne else grZero
  decide (vecNormSqGR (orthResidualGR B (matToVecGR idM)) ≠ 0)

lemma zeroTestGR_iff {m dA : ℕ} (hdA : 0 < dA)
    (p : Fin m → ℚ) (hp : ∀ j, 0 < p j) (hsum : ∑ j : Fin m, p j = 1)
    (H : Fin m → Matrix (Fin dA) (Fin dA) GaussRat)
    (hH : ∀ j, opNorm (grMatToComplex (H j)) ≤ 1) :
    zeroTestGR H = true ↔
      flaggedCStar (fun j => (p j : ℝ)) (fun j => grMatToComplex (H j)) = 0 := by
  have hp_r : ∀ j, (0 : ℝ) < (p j : ℝ) := fun j => by exact_mod_cast hp j
  have hsum_r : ∑ j : Fin m, (p j : ℝ) = 1 := by exact_mod_cast hsum
  have hzero := appendixA_zero_test hdA (fun j => (p j : ℝ)) hp_r hsum_r (fun j => grMatToComplex (H j)) hH
  rw [hzero.1, hzero.2]
  unfold zeroTestGR
  simp only [decide_eq_true_eq, ne_eq]
  set L := List.ofFn fun j => matToVecGR (H j)
  set B := gramSchmidtGR L
  set idM : Matrix (Fin dA) (Fin dA) GaussRat := Matrix.of fun i j => if i = j then grOne else grZero
  obtain ⟨hB_orth, hB_span⟩ := gramSchmidtGR_spec L
  rw [orthResidualGR_eq_zero_iff B hB_orth (matToVecGR idM), hB_span]
  -- Linear equivalence between `Matrix (Fin dA) (Fin dA) ℂ` and `Fin (dA * dA) → ℂ`
  let e : Matrix (Fin dA) (Fin dA) ℂ ≃ₗ[ℂ] (Fin (dA * dA) → ℂ) :=
    { toFun := fun M idx => let q := finProdFinEquiv.symm idx; M q.1 q.2
      invFun := fun v => Matrix.of fun i j => v (finProdFinEquiv (i, j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun M => by ext i j; simp [Equiv.symm_apply_apply]
      right_inv := fun v => by
        ext idx
        change v (finProdFinEquiv (finProdFinEquiv.symm idx)) = v idx
        rw [Equiv.apply_symm_apply] }
  have he_id : grVecToComplex (matToVecGR idM) = e 1 := by
    ext idx
    change grToComplex (idM (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) =
      (1 : Matrix (Fin dA) (Fin dA) ℂ) (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
    dsimp [idM]; rw [Matrix.one_apply]
    split_ifs <;> simp [grToComplex_one, grToComplex_zero]
  have he_set : grVecToComplex '' { v | v ∈ L } = (e.toLinearMap) '' Set.range (fun j => grMatToComplex (H j)) := by
    ext x; constructor
    · rintro ⟨v, hv, rfl⟩
      rw [Set.mem_setOf_eq, List.mem_ofFn] at hv
      rcases hv with ⟨j, rfl⟩
      exact ⟨grMatToComplex (H j), ⟨j, rfl⟩, rfl⟩
    · rintro ⟨M, ⟨j, rfl⟩, rfl⟩
      exact ⟨matToVecGR (H j), by rw [Set.mem_setOf_eq, List.mem_ofFn]; exact ⟨j, rfl⟩, rfl⟩
  rw [he_id, he_set, ← Submodule.map_span]
  constructor
  · intro hnot hmem
    exact hnot (Submodule.mem_map_of_mem hmem)
  · intro hnot hmem
    rcases Submodule.mem_map.mp hmem with ⟨M, hM, hMeq⟩
    exact hnot (e.injective hMeq ▸ hM)

/-- Computable rational bisection for the `k`-th root of `target ≥ 0` on `[lo, hi]`. -/
def bisectRoot (target : ℚ) (k : ℕ) : ℕ → ℚ → ℚ → ℚ
  | 0, lo, hi => (lo + hi) / 2
  | n + 1, lo, hi =>
      let mid := (lo + hi) / 2
      if mid ^ k ≤ target then bisectRoot target k n mid hi
      else bisectRoot target k n lo mid

private lemma bisectRoot_spec (target : ℚ) (k : ℕ) (hk : 0 < k) :
    ∀ (n : ℕ) (lo hi : ℚ), 0 ≤ lo → lo ≤ hi → lo ^ k ≤ target → target ≤ hi ^ k →
      let r := bisectRoot target k n lo hi
      lo ≤ r ∧ r ≤ hi ∧ |(r : ℝ) - (target : ℝ) ^ (1 / (k : ℝ))| ≤ ((hi - lo : ℚ) : ℝ) / 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro lo hi hlo hle hlo_pow hhi_pow
    dsimp [bisectRoot]
    have ht_nn : (0 : ℝ) ≤ (target : ℝ) := by
      have h1 : (0 : ℚ) ≤ target := (pow_nonneg hlo k).trans hlo_pow
      exact_mod_cast h1
    have hroot_lo : (lo : ℝ) ≤ (target : ℝ) ^ (1 / (k : ℝ)) := by
      have h1 : ((lo : ℝ) ^ k) ^ (1 / (k : ℝ)) ≤ (target : ℝ) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg (by exact_mod_cast hlo) k) (by exact_mod_cast hlo_pow) (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast hlo), mul_one_div_cancel (by positivity),
        Real.rpow_one] at h1
      exact h1
    have hroot_hi : (target : ℝ) ^ (1 / (k : ℝ)) ≤ (hi : ℝ) := by
      have h1 : (target : ℝ) ^ (1 / (k : ℝ)) ≤ ((hi : ℝ) ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow ht_nn (by exact_mod_cast hhi_pow) (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast (hlo.trans hle)),
        mul_one_div_cancel (by positivity), Real.rpow_one] at h1
      exact h1
    refine ⟨by linarith, by linarith, ?_⟩
    rw [abs_le]; push_cast; constructor <;> linarith
  | succ n ih =>
    intro lo hi hlo hle hlo_pow hhi_pow
    dsimp only [bisectRoot]
    set mid := (lo + hi) / 2
    have hmid_lo : lo ≤ mid := by dsimp [mid]; linarith
    have hmid_hi : mid ≤ hi := by dsimp [mid]; linarith
    split_ifs with hmid
    · obtain ⟨hr1, hr2, hr3⟩ := ih mid hi (hlo.trans hmid_lo) hmid_hi hmid hhi_pow
      refine ⟨hmid_lo.trans hr1, hr2, hr3.trans_eq ?_⟩
      have hsub : ((hi - mid : ℚ) : ℝ) = ((hi - lo : ℚ) : ℝ) / 2 := by dsimp [mid]; push_cast; ring
      rw [hsub, div_div, ← pow_succ']
    · push Not at hmid
      obtain ⟨hr1, hr2, hr3⟩ := ih lo mid hlo hmid_lo hlo_pow hmid.le
      refine ⟨hr1, hr2.trans hmid_hi, hr3.trans_eq ?_⟩
      have hsub : ((mid - lo : ℚ) : ℝ) = ((hi - lo : ℚ) : ℝ) / 2 := by dsimp [mid]; push_cast; ring
      rw [hsub, div_div, ← pow_succ']

/-- Computable rational approximation of `q ^ (a / (2 * b))` to within `δ > 0`. -/
def approxRpowQ (q : ℚ) (a b : ℕ) (δ : ℚ) : ℚ :=
  let target := q ^ a
  let M := max 1 target
  let n := Nat.ceil (M / δ)
  bisectRoot target (2 * b) n 0 M

private lemma approxRpowQ_spec (q : ℚ) (hq : 0 ≤ q) (a b : ℕ) (hb : 0 < b) (δ : ℚ) (hδ : 0 < δ) :
    |(approxRpowQ q a b δ : ℝ) - (q : ℝ) ^ ((a : ℝ) / (2 * (b : ℝ)))| ≤ (δ : ℝ) := by
  unfold approxRpowQ
  set target := q ^ a
  set M := max 1 target
  set n := Nat.ceil (M / δ)
  have ht_nn : 0 ≤ target := pow_nonneg hq a
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  have hM_pow : target ≤ M ^ (2 * b) := by
    have h1 : M ≤ M ^ (2 * b) := le_self_pow₀ hM1 (by omega)
    exact (le_max_right 1 target).trans h1
  have h0_pow : (0 : ℚ) ^ (2 * b) ≤ target := by rw [zero_pow (by omega)]; exact ht_nn
  obtain ⟨_, _, herr⟩ := bisectRoot_spec target (2 * b) (by omega) n 0 M le_rfl hM0 h0_pow hM_pow
  have hrpow_eq : (target : ℝ) ^ (1 / ((2 * b : ℕ) : ℝ)) = (q : ℝ) ^ ((a : ℝ) / (2 * (b : ℝ))) := by
    dsimp [target]; push_cast
    rw [← Real.rpow_natCast (q : ℝ) a, ← Real.rpow_mul (by exact_mod_cast hq)]
    congr 1; ring
  rw [hrpow_eq] at herr
  refine herr.trans ?_
  have hsub : ((M - 0 : ℚ) : ℝ) = (M : ℝ) := by simp
  rw [hsub]
  have h2n : (M : ℝ) / (δ : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    have hceil : (M / δ : ℚ) ≤ (n : ℚ) := Nat.le_ceil _
    have hceil_r : (M : ℝ) / (δ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hceil
    have hnat : (n + 1 : ℕ) ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le
    have hnat_r : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hnat
    linarith
  have hδ_r : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1))]
  have hmul := (div_le_iff₀ hδ_r).mp h2n
  linarith

/-- Explicit computable tail cutoff `S : ℕ` (`2 ≤ S`) using Bernoulli's inequality on `r_j(X_0)^2 ∈ ℚ`. -/
def tailCutoffGR {m dA : ℕ} (hdA : 0 < dA) (p : Fin m → ℚ)
    (H : Fin m → Matrix (Fin dA) (Fin dA) GaussRat) (η : ℚ) : ℕ :=
  let kMax := Finset.univ.sup fun j : Fin m =>
    if isScalarPhaseGR hdA (H j) then 1
    else
      let trH : GaussRat := grSum fun a : Fin dA => H j a a
      let q : ℚ := grNormSq trH / ((dA : ℚ) ^ 2)
      if q = 0 then 1 else Nat.ceil (2 / (η * (1 - q)))
  max 2 (2 * kMax)

private lemma tailCutoffGR_spec {m dA : ℕ} (hdA : 0 < dA)
    (p : Fin m → ℚ) (hp : ∀ j, 0 < p j) (hsum : ∑ j : Fin m, p j = 1)
    (H : Fin m → Matrix (Fin dA) (Fin dA) GaussRat)
    (hH : ∀ j, opNorm (grMatToComplex (H j)) ≤ 1)
    (η : ℚ) (hη : 0 < η) :
    let S := tailCutoffGR hdA p H η
    let pr : Fin m → ℝ := fun j => (p j : ℝ)
    let Hr : Fin m → Matrix (Fin dA) (Fin dA) ℂ := fun j => grMatToComplex (H j)
    2 ≤ S ∧ ∀ s : ℝ, (S : ℝ) ≤ s →
      scalarPhaseWeight pr Hr ≤ flaggedMoment pr Hr s ∧
      flaggedMoment pr Hr s ≤ scalarPhaseWeight pr Hr + (η : ℝ) / 2 := by
  classical
  intro S pr Hr
  have hp_r : ∀ j, 0 < pr j := fun j => by dsimp [pr]; exact_mod_cast hp j
  have hsum_r : ∑ j : Fin m, pr j = 1 := by dsimp [pr]; exact_mod_cast hsum
  have hS2 : 2 ≤ S := le_max_left _ _
  refine ⟨hS2, fun s hs => ?_⟩
  have hs2 : 2 ≤ s := le_trans (by exact_mod_cast hS2) hs
  have hb := flaggedMoment_bounds hdA pr hp_r hsum_r Hr hH s hs2
  refine ⟨hb.1, hb.2.1.trans ?_⟩
  let X₀ : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) • 1
  have hsplit : ∑ j : Fin m, pr j * (flaggedR (Hr j) X₀) ^ s =
      scalarPhaseWeight pr Hr +
      ∑ j : Fin m, if IsScalarPhase (Hr j) then 0 else pr j * (flaggedR (Hr j) X₀) ^ s := by
    unfold scalarPhaseWeight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [(flaggedR_maximallyMixed_le_one hdA (Hr j) (hH j)).2.mpr hj, Real.one_rpow, mul_one, add_zero]
    · rw [zero_add]
  rw [hsplit]
  have htail_le : ∑ j : Fin m, (if IsScalarPhase (Hr j) then 0 else pr j * (flaggedR (Hr j) X₀) ^ s) ≤
      (η : ℝ) / 2 := by
    have hterm : ∀ j : Fin m, (if IsScalarPhase (Hr j) then 0 else pr j * (flaggedR (Hr j) X₀) ^ s) ≤
        pr j * ((η : ℝ) / 2) := by
      intro j
      split_ifs with hj
      · exact mul_nonneg (hp_r j).le (by exact_mod_cast (by linarith : (0 : ℚ) ≤ η / 2))
      · refine mul_le_mul_of_nonneg_left ?_ (hp_r j).le
        have hfalse : isScalarPhaseGR hdA (H j) = false :=
          Bool.eq_false_iff.mpr fun ht => hj ((isScalarPhaseGR_iff hdA (H j)).mp ht)
        set trH : GaussRat := grSum fun a : Fin dA => H j a a
        set q : ℚ := grNormSq trH / ((dA : ℚ) ^ 2)
        have hr_sq : (flaggedR (Hr j) X₀) ^ 2 = (q : ℝ) := by
          unfold flaggedR
          have htr : (Hr j * X₀).trace = ((1 / (dA : ℝ) : ℝ) : ℂ) * grToComplex trH := by
            dsimp only [X₀]
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
            congr 1
            simp [Matrix.trace, Matrix.diag_apply, Hr, grMatToComplex, trH, grToComplex_grSum]
          rw [htr, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            grToComplex_norm_sq]
          dsimp [q]; push_cast; ring
        have hlt1 : flaggedR (Hr j) X₀ < 1 :=
          lt_of_le_of_ne (flaggedR_maximallyMixed_le_one hdA (Hr j) (hH j)).1
            (fun heq => hj ((flaggedR_maximallyMixed_le_one hdA (Hr j) (hH j)).2.mp heq))
        have hq_lt1 : (q : ℝ) < 1 := by
          have hnn : 0 ≤ flaggedR (Hr j) X₀ := norm_nonneg _
          rw [← hr_sq]; nlinarith
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by rw [← hr_sq]; positivity
        set k_j := if q = 0 then 1 else Nat.ceil (2 / (η * (1 - q)))
        have hk_le : 2 * k_j ≤ S := by
          dsimp only [S, tailCutoffGR]
          refine le_trans ?_ (le_max_right 2 _)
          have hle_sup : k_j ≤ Finset.univ.sup (fun i : Fin m =>
              if isScalarPhaseGR hdA (H i) then 1
              else
                let trHi : GaussRat := grSum fun a : Fin dA => H i a a
                let qi : ℚ := grNormSq trHi / ((dA : ℚ) ^ 2)
                if qi = 0 then 1 else Nat.ceil (2 / (η * (1 - qi)))) := by
            have hmem := Finset.le_sup (f := fun i : Fin m =>
              if isScalarPhaseGR hdA (H i) then 1
              else
                let trHi : GaussRat := grSum fun a : Fin dA => H i a a
                let qi : ℚ := grNormSq trHi / ((dA : ℚ) ^ 2)
                if qi = 0 then 1 else Nat.ceil (2 / (η * (1 - qi)))) (Finset.mem_univ j)
            simpa [hfalse, k_j, trH, q] using hmem
          exact Nat.mul_le_mul_left 2 hle_sup
        by_cases hq0 : q = 0
        · have hr0 : flaggedR (Hr j) X₀ = 0 := by
            have : (flaggedR (Hr j) X₀) ^ 2 = 0 := by rw [hr_sq, hq0]; norm_num
            exact sq_eq_zero_iff.mp this
          rw [hr0, Real.zero_rpow (by linarith)]; exact_mod_cast (by linarith : (0 : ℚ) ≤ η / 2)
        · have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_le_of_ne hq_nn (by exact_mod_cast Ne.symm hq0)
          have hr_pos : 0 < flaggedR (Hr j) X₀ := lt_of_le_of_ne (norm_nonneg _) (fun h => by
            rw [← h, zero_pow two_ne_zero] at hr_sq; linarith)
          have hpow_le : (flaggedR (Hr j) X₀) ^ s ≤ (q : ℝ) ^ k_j := by
            have h1 : (flaggedR (Hr j) X₀) ^ s ≤ (flaggedR (Hr j) X₀) ^ ((2 * k_j : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hr_pos hlt1.le (le_trans (by exact_mod_cast hk_le) hs)
            refine h1.trans_eq ?_
            rw [Real.rpow_natCast, pow_mul, hr_sq]
          refine hpow_le.trans ?_
          -- Bernoulli: `(q⁻¹)^k = (1 + (1 - q)/q)^k ≥ 1 + k * (1 - q) / q ≥ k * (1 - q)`
          have hbern : (1 : ℝ) + (k_j : ℝ) * ((1 - (q : ℝ)) / (q : ℝ)) ≤ ((q : ℝ)⁻¹) ^ k_j := by
            have hbase : (q : ℝ)⁻¹ = 1 + (1 - (q : ℝ)) / (q : ℝ) := by field_simp [hq_pos.ne']; ring
            rw [hbase]
            have hnn : (-2 : ℝ) ≤ (1 - (q : ℝ)) / (q : ℝ) := by
              have : (0 : ℝ) ≤ (1 - (q : ℝ)) / (q : ℝ) := div_nonneg (by linarith) hq_pos.le
              linarith
            exact one_add_mul_le_pow hnn k_j
          have hinv_ge : (k_j : ℝ) * (1 - (q : ℝ)) ≤ ((q : ℝ)⁻¹) ^ k_j := by
            have h1 : (1 - (q : ℝ)) ≤ (1 - (q : ℝ)) / (q : ℝ) := by
              rw [le_div_iff₀ hq_pos]; nlinarith
            have h2 : (k_j : ℝ) * (1 - (q : ℝ)) ≤ (k_j : ℝ) * ((1 - (q : ℝ)) / (q : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
            linarith
          have hk_ge : (2 : ℝ) / ((η : ℝ) * (1 - (q : ℝ))) ≤ (k_j : ℝ) := by
            have hceil : (2 / (η * (1 - q)) : ℚ) ≤ (Nat.ceil (2 / (η * (1 - q))) : ℚ) := Nat.le_ceil _
            have : (2 / (η * (1 - q)) : ℚ) ≤ (k_j : ℚ) := by simpa [k_j, hq0] using hceil
            exact_mod_cast this
          have hη_r : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
          have hprod_ge : 2 / (η : ℝ) ≤ (k_j : ℝ) * (1 - (q : ℝ)) := by
            have := (div_le_iff₀ (mul_pos hη_r (by linarith : 0 < 1 - (q : ℝ)))).mp hk_ge
            rw [div_le_iff₀ hη_r]; linarith
          have hinv_ge2 : 2 / (η : ℝ) ≤ ((q : ℝ) ^ k_j)⁻¹ := by
            rw [← inv_pow]; exact hprod_ge.trans hinv_ge
          have hqp_pos : 0 < (q : ℝ) ^ k_j := pow_pos hq_pos k_j
          rw [le_inv_comm₀ (by positivity) hqp_pos] at hinv_ge2
          simpa [inv_div] using hinv_ge2
    calc ∑ j : Fin m, (if IsScalarPhase (Hr j) then 0 else pr j * (flaggedR (Hr j) X₀) ^ s)
        ≤ ∑ j : Fin m, pr j * ((η : ℝ) / 2) := Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin m, pr j) * ((η : ℝ) / 2) := by rw [← Finset.sum_mul]
      _ = (η : ℝ) / 2 := by rw [hsum_r, one_mul]
  linarith

/-- Spanning list of the traceless transfer image `W = {T(Y) : Tr Y = 0} ⊂ (ℚ[i])^m`. -/
def transferSubspaceGensGR {m dA : ℕ} (hdA : 0 < dA)
    (H : Fin m → Matrix (Fin dA) (Fin dA) GaussRat) : List (Fin m → GaussRat) :=
  let offDiag := (List.finRange dA).flatMap fun a =>
    (List.finRange dA).filterMap fun b =>
      if a = b then none else some (fun j => H j b a)
  let diagDiff := (List.finRange dA).filterMap fun a =>
    if a = ⟨0, hdA⟩ then none else some (fun j => grSub (H j a a) (H j ⟨0, hdA⟩ ⟨0, hdA⟩))
  offDiag ++ diagDiff

/-- Base vector `v₀ = T(I_A / dA) ∈ (ℚ[i])^m`. -/
def transferBaseGR {m dA : ℕ} (H : Fin m → Matrix (Fin dA) (Fin dA) GaussRat) :
    Fin m → GaussRat :=
  fun j =>
    let tr := grSum fun a : Fin dA => H j a a
    (tr.1 / (dA : ℚ), tr.2 / (dA : ℚ))

private lemma transferBaseGR_eq {m dA : ℕ} (hdA : 0 < dA)
    (H : Fin m → Matrix (Fin dA) (Fin dA) GaussRat) (j : Fin m) :
    grToComplex (transferBaseGR H j) =
      (grMatToComplex (H j) * (((1 / (dA : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ))).trace := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  have htr : (grMatToComplex (H j)).trace = grToComplex (grSum fun a : Fin dA => H j a a) := by
    simp [Matrix.trace, Matrix.diag_apply, grMatToComplex, grToComplex_grSum]
  rw [htr]
  have hdA_ne : (dA : ℝ) ≠ 0 := by exact_mod_cast hdA.ne'
  apply Complex.ext <;> simp [transferBaseGR, grToComplex] <;> field_simp [hdA_ne]

private lemma transferSubspaceGensGR_span {m dA : ℕ} (hdA : 0 < dA)
    (H : Fin m → Matrix (Fin dA) (Fin dA) GaussRat) :
    let W := Submodule.span ℂ (grVecToComplex '' { v | v ∈ transferSubspaceGensGR hdA H })
    ∀ v : Fin m → ℂ,
      v ∈ W ↔ ∃ Y : Matrix (Fin dA) (Fin dA) ℂ, Y.trace = 0 ∧
        ∀ j : Fin m, (grMatToComplex (H j) * Y).trace = v j := by
  intro W v
  let T : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun Y j => (grMatToComplex (H j) * Y).trace
      map_add' := fun Y₁ Y₂ => by ext j; simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c Y => by ext j; simp [Matrix.trace_smul] }
  let kerTr : Submodule ℂ (Matrix (Fin dA) (Fin dA) ℂ) :=
    { carrier := { Y | Y.trace = 0 }
      add_mem' := fun {Y₁ Y₂} h₁ h₂ => by
        change (Y₁ + Y₂).trace = 0
        rw [Matrix.trace_add, show Y₁.trace = 0 from h₁, show Y₂.trace = 0 from h₂, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {Y} h => by
        change (c • Y).trace = 0
        rw [Matrix.trace_smul, show Y.trace = 0 from h, smul_zero] }
  have hT_single : ∀ (a b : Fin dA) (j : Fin m),
      (grMatToComplex (H j) * Matrix.single a b (1 : ℂ)).trace = grToComplex (H j b a) := by
    intro a b j
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
      grMatToComplex, Matrix.of_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; apply Finset.sum_eq_zero; intro k _; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hW_eq : W = kerTr.map T := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, hg, rfl⟩
      rw [Set.mem_setOf_eq, transferSubspaceGensGR, List.mem_append] at hg
      rcases hg with h1 | h2
      · rw [List.mem_flatMap] at h1
        rcases h1 with ⟨a, _, hb⟩
        rw [List.mem_filterMap] at hb
        rcases hb with ⟨b, _, hopt⟩
        by_cases hab : a = b
        · simp [hab] at hopt
        · simp only [hab, ↓reduceIte, Option.some.injEq] at hopt
          refine ⟨Matrix.single a b (1 : ℂ), ?_, ?_⟩
          · change (Matrix.single a b (1 : ℂ)).trace = 0
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
            apply Finset.sum_eq_zero; intro i _
            have hne : ¬ (a = i ∧ b = i) := fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)
            simp [hne]
          · ext j; rw [← hopt]; exact hT_single a b j
      · rw [List.mem_filterMap] at h2
        rcases h2 with ⟨a, _, hopt⟩
        by_cases ha0 : a = ⟨0, hdA⟩
        · simp [ha0] at hopt
        · simp only [ha0, ↓reduceIte, Option.some.injEq] at hopt
          let E : Matrix (Fin dA) (Fin dA) ℂ := Matrix.single a a 1 - Matrix.single ⟨0, hdA⟩ ⟨0, hdA⟩ 1
          refine ⟨E, ?_, ?_⟩
          · change E.trace = 0
            have htr1 : ∀ c : Fin dA, (Matrix.single c c (1 : ℂ)).trace = 1 := fun c => by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
              rw [Finset.sum_eq_single c]
              · simp
              · intro i _ hi; simp [Ne.symm hi]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp [E, Matrix.trace_sub, htr1]
          · ext j; rw [← hopt]
            change (grMatToComplex (H j) * (Matrix.single a a (1 : ℂ) - Matrix.single (⟨0, hdA⟩ : Fin dA) (⟨0, hdA⟩ : Fin dA) 1)).trace =
              grToComplex (grSub (H j a a) (H j ⟨0, hdA⟩ ⟨0, hdA⟩))
            rw [Matrix.mul_sub, Matrix.trace_sub, hT_single, hT_single, grToComplex_sub]
    · rintro _ ⟨Y, hY, rfl⟩
      have hY_decomp : Y = (∑ a : Fin dA, ∑ b : Fin dA, if a = b then 0 else Y a b • Matrix.single a b 1) +
          ∑ a : Fin dA, if a = ⟨0, hdA⟩ then 0 else Y a a • (Matrix.single a a 1 - Matrix.single ⟨0, hdA⟩ ⟨0, hdA⟩ 1) := by
        ext i j
        simp only [Matrix.add_apply, Matrix.sum_apply]
        by_cases hij : i = j
        · subst hij
          have h1 : (∑ a : Fin dA, ∑ b : Fin dA, (if a = b then (0 : Matrix (Fin dA) (Fin dA) ℂ) else Y a b • Matrix.single a b 1) i i) = 0 := by
            apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
            split_ifs with hab
            · simp
            · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
              split_ifs with h
              · exact absurd (h.1.trans h.2.symm) hab
              · simp
          rw [h1, zero_add]
          by_cases hi0 : i = ⟨0, hdA⟩
          · subst hi0
            have htr : Y ⟨0, hdA⟩ ⟨0, hdA⟩ = -(∑ a : Fin dA, if a = ⟨0, hdA⟩ then 0 else Y a a) := by
              have h0 : Y.trace = 0 := hY
              simp only [Matrix.trace, Matrix.diag_apply] at h0
              have hsplit := Finset.add_sum_erase Finset.univ (fun a : Fin dA => Y a a) (Finset.mem_univ ⟨0, hdA⟩)
              have herase : ∑ a ∈ Finset.univ.erase ⟨0, hdA⟩, Y a a = ∑ a : Fin dA, if a = ⟨0, hdA⟩ then 0 else Y a a := by
                have hfilt : Finset.univ.erase ⟨0, hdA⟩ = Finset.univ.filter (fun a : Fin dA => a ≠ ⟨0, hdA⟩) := by
                  ext a; simp [Finset.mem_erase, Finset.mem_filter]
                rw [hfilt, Finset.sum_filter]
                refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp_all
              rw [herase] at hsplit; linear_combination hsplit + h0
            rw [htr, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha0 : a = ⟨0, hdA⟩
            · simp [ha0]
            · simp [ha0, Matrix.single_apply]
          · rw [Finset.sum_eq_single i]
            · simp [hi0, Matrix.single_apply, Ne.symm hi0]
            · intro a _ hai
              by_cases ha0 : a = ⟨0, hdA⟩
              · simp [ha0]
              · simp [ha0, Matrix.single_apply, hai, Ne.symm hi0]
            · intro h; exact absurd (Finset.mem_univ _) h
        · have h2 : (∑ a : Fin dA, (if a = ⟨0, hdA⟩ then (0 : Matrix (Fin dA) (Fin dA) ℂ) else
              Y a a • (Matrix.single a a 1 - Matrix.single ⟨0, hdA⟩ ⟨0, hdA⟩ 1)) i j) = 0 := by
            apply Finset.sum_eq_zero; intro a _
            split_ifs with ha0
            · simp
            · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
              have hne1 : ¬ (a = i ∧ a = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
              have hne2 : ¬ (⟨0, hdA⟩ = i ∧ ⟨0, hdA⟩ = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
              simp [hne1, hne2]
          rw [h2, add_zero]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp [hij, Matrix.single_apply]
            · intro b _ hbj; split_ifs <;> simp [Matrix.single_apply, hbj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ hai; apply Finset.sum_eq_zero; intro b _
            split_ifs <;> simp [Matrix.single_apply, hai]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hY_decomp, map_add, map_sum, map_sum]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ => ?_) (Submodule.sum_mem _ fun a _ => ?_)
      · rw [map_sum]
        refine Submodule.sum_mem _ fun b _ => ?_
        split_ifs with hab
        · simp
        · rw [map_smul]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j => H j b a, ?_, ?_⟩)
          · rw [Set.mem_setOf_eq, transferSubspaceGensGR, List.mem_append]
            left; rw [List.mem_flatMap]; refine ⟨a, List.mem_finRange a, ?_⟩
            rw [List.mem_filterMap]; exact ⟨b, List.mem_finRange b, by simp [hab]⟩
          · ext j; exact (hT_single a b j).symm
      · split_ifs with ha0
        · simp
        · rw [map_smul]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j => grSub (H j a a) (H j ⟨0, hdA⟩ ⟨0, hdA⟩), ?_, ?_⟩)
          · rw [Set.mem_setOf_eq, transferSubspaceGensGR, List.mem_append]
            right; rw [List.mem_filterMap]; exact ⟨a, List.mem_finRange a, by simp [ha0]⟩
          · ext j
            change grToComplex (grSub (H j a a) (H j ⟨0, hdA⟩ ⟨0, hdA⟩)) =
              (grMatToComplex (H j) * (Matrix.single a a (1 : ℂ) - Matrix.single (⟨0, hdA⟩ : Fin dA) (⟨0, hdA⟩ : Fin dA) 1)).trace
            rw [Matrix.mul_sub, Matrix.trace_sub, hT_single, hT_single, grToComplex_sub]
  rw [hW_eq]
  constructor
  · rintro ⟨Y, hY, rfl⟩; exact ⟨Y, hY, fun j => rfl⟩
  · rintro ⟨Y, hY, hv_eq⟩; exact ⟨Y, hY, funext hv_eq⟩

/-- 1-D rational grid on `[-A, A]` with mesh `δ`. -/
def grid1D (A δ : ℚ) : List ℚ :=
  let N := Nat.ceil (A / δ)
  (List.range (2 * N + 1)).map fun k : ℕ => ((k : ℚ) - (N : ℚ)) * δ

private lemma grid1D_cover (A δ : ℚ) (hδ : 0 < δ) (x : ℝ) (hx : |x| ≤ (A : ℝ)) :
    ∃ g ∈ grid1D A δ, |x - (g : ℝ)| ≤ (δ : ℝ) := by
  set N := Nat.ceil (A / δ)
  have hδ_r : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hN_ge : (A : ℝ) / (δ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_ceil (A / δ)
  have hxN : |x / (δ : ℝ)| ≤ (N : ℝ) := by
    rw [abs_div, abs_of_pos hδ_r]
    exact (div_le_div_of_nonneg_right hx hδ_r.le).trans hN_ge
  let z : ℤ := max (-(N : ℤ)) (min (N : ℤ) (⌊x / (δ : ℝ)⌋))
  have hz_lo : -(N : ℤ) ≤ z := le_max_left _ _
  have hz_hi : z ≤ (N : ℤ) := max_le (by omega) (min_le_left _ _)
  have hk_lt : (z + (N : ℤ)).toNat < 2 * N + 1 := by omega
  refine ⟨(((z + (N : ℤ)).toNat : ℚ) - (N : ℚ)) * δ, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨(z + (N : ℤ)).toNat, List.mem_range.mpr hk_lt, rfl⟩
  · have hcast : (((z + (N : ℤ)).toNat : ℚ) - (N : ℚ)) = (z : ℚ) := by
      have h1 : ((z + (N : ℤ)).toNat : ℤ) = z + (N : ℤ) := Int.toNat_of_nonneg (by omega)
      have h2 : ((z + (N : ℤ)).toNat : ℤ) - (N : ℤ) = z := by omega
      exact_mod_cast h2
    rw [hcast]
    have hfl_lo : (⌊x / (δ : ℝ)⌋ : ℝ) ≤ x / (δ : ℝ) := Int.floor_le _
    have hfl_hi : x / (δ : ℝ) < (⌊x / (δ : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hfl_le_N : (⌊x / (δ : ℝ)⌋ : ℤ) ≤ (N : ℤ) := by
      have : (⌊x / (δ : ℝ)⌋ : ℝ) ≤ (N : ℝ) := hfl_lo.trans (le_trans (le_abs_self _) hxN)
      exact_mod_cast this
    have hfl_ge_negN : -(N : ℤ) - 1 ≤ (⌊x / (δ : ℝ)⌋ : ℤ) := by
      have hneg : -(N : ℝ) ≤ x / (δ : ℝ) := by linarith [(abs_le.mp hxN).1]
      have : (-(N : ℤ) - 1 : ℝ) < (⌊x / (δ : ℝ)⌋ : ℝ) := by push_cast; linarith
      have : -(N : ℤ) - 1 < (⌊x / (δ : ℝ)⌋ : ℤ) := by exact_mod_cast this
      omega
    have hz_dist : |x / (δ : ℝ) - (z : ℝ)| ≤ 1 := by
      rw [abs_le]
      by_cases hlow : (⌊x / (δ : ℝ)⌋ : ℤ) = -(N : ℤ) - 1
      · have hz_eq : z = -(N : ℤ) := by dsimp [z]; omega
        rw [hz_eq]; push_cast
        have hneg : -(N : ℝ) ≤ x / (δ : ℝ) := by linarith [(abs_le.mp hxN).1]
        have hhi : x / (δ : ℝ) < -(N : ℝ) := by
          have : (⌊x / (δ : ℝ)⌋ : ℝ) = -(N : ℝ) - 1 := by exact_mod_cast hlow
          linarith
        linarith
      · have hz_eq : z = ⌊x / (δ : ℝ)⌋ := by dsimp [z]; omega
        rw [hz_eq]; constructor <;> linarith
    have hmul : |x - ((z : ℚ) * δ : ℚ)| = |x / (δ : ℝ) - (z : ℝ)| * (δ : ℝ) := by
      push_cast
      have h1 : x - (z : ℝ) * (δ : ℝ) = (x / (δ : ℝ) - (z : ℝ)) * (δ : ℝ) := by
        field_simp [hδ_r.ne']
      rw [h1, abs_mul, abs_of_pos hδ_r]
    rw [hmul]; nlinarith

/-- 2-D Gaussian-rational grid covering `{z ∈ ℂ : ‖z‖ ≤ A}` with complex distance `≤ 2 δ`. -/
def gridComplex (A δ : ℚ) : List GaussRat :=
  (grid1D A δ).flatMap fun r => (grid1D A δ).map fun im => (r, im)

private lemma gridComplex_cover (A δ : ℚ) (hδ : 0 < δ) (z : ℂ) (hz : ‖z‖ ≤ (A : ℝ)) :
    ∃ g ∈ gridComplex A δ, ‖z - grToComplex g‖ ≤ 2 * (δ : ℝ) := by
  obtain ⟨r, hr_mem, hr⟩ := grid1D_cover A δ hδ z.re ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨im, him_mem, him⟩ := grid1D_cover A δ hδ z.im ((Complex.abs_im_le_norm z).trans hz)
  refine ⟨(r, im), ?_, ?_⟩
  · unfold gridComplex; rw [List.mem_flatMap]; exact ⟨r, hr_mem, List.mem_map.mpr ⟨im, him_mem, rfl⟩⟩
  · have hnorm : ‖z - grToComplex (r, im)‖ ≤ |(z - grToComplex (r, im)).re| + |(z - grToComplex (r, im)).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    have hre : (z - grToComplex (r, im)).re = z.re - (r : ℝ) := by simp [grToComplex]
    have him' : (z - grToComplex (r, im)).im = z.im - (im : ℝ) := by simp [grToComplex]
    rw [hre, him'] at hnorm
    linarith

/-- Finite list of Gaussian-rational affine combinations `v₀ + ∑ c_l u_l` over an orthogonal basis `U`. -/
def gridAffineGR {m : ℕ} (v₀ : Fin m → GaussRat) :
    List (Fin m → GaussRat) → ℚ → ℚ → List (Fin m → GaussRat)
  | [], _, _ => [v₀]
  | u :: rest, B2, δ =>
      let A := 1 + B2 / vecNormSqGR u
      (gridComplex A δ).flatMap fun c =>
        (gridAffineGR v₀ rest B2 δ).map fun w => fun j => grAdd (w j) (grMul c (u j))

private lemma gridAffineGR_mem_span {m : ℕ} (v₀ : Fin m → GaussRat) (U : List (Fin m → GaussRat))
    (B2 δ : ℚ) :
    ∀ v ∈ gridAffineGR v₀ U B2 δ,
      grVecToComplex v - grVecToComplex v₀ ∈
        Submodule.span ℂ (grVecToComplex '' { u | u ∈ U }) := by
  induction U with
  | nil =>
    intro v hv
    simp only [gridAffineGR, List.mem_singleton] at hv
    subst hv; simp
  | cons u rest ih =>
    intro v hv
    simp only [gridAffineGR, List.mem_flatMap, List.mem_map] at hv
    rcases hv with ⟨c, _, w, hw, rfl⟩
    have hrest := ih w hw
    have hmono : Submodule.span ℂ (grVecToComplex '' { z | z ∈ rest }) ≤
        Submodule.span ℂ (grVecToComplex '' { z | z ∈ u :: rest }) :=
      Submodule.span_mono (Set.image_mono fun z hz => List.mem_cons_of_mem u hz)
    have heq : grVecToComplex (fun j => grAdd (w j) (grMul c (u j))) - grVecToComplex v₀ =
        (grVecToComplex w - grVecToComplex v₀) + grToComplex c • grVecToComplex u := by
      ext j; simp [grVecToComplex, grToComplex_add, grToComplex_mul]; ring
    rw [heq]
    exact Submodule.add_mem _ (hmono hrest)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, by simp, rfl⟩))

private lemma gridAffineGR_cover {m : ℕ} (v₀ : Fin m → GaussRat) (U : List (Fin m → GaussRat))
    (B2 δ : ℚ) (hδ : 0 < δ) :
    ∀ (α : Fin U.length → ℂ),
      (∀ l : Fin U.length, ‖α l‖ ≤ (1 + B2 / vecNormSqGR (U.get l) : ℚ)) →
      ∃ v ∈ gridAffineGR v₀ U B2 δ,
        ∀ j : Fin m,
          ‖(grToComplex (v₀ j) + ∑ l : Fin U.length, α l * grToComplex ((U.get l) j)) -
            grToComplex (v j)‖ ≤
            2 * (δ : ℝ) * ∑ l : Fin U.length, (1 + (vecNormSqGR (U.get l) : ℝ)) := by
  induction U with
  | nil =>
    intro α _
    refine ⟨v₀, by simp [gridAffineGR], fun j => by simp⟩
  | cons u rest ih =>
    intro α hα
    let α₀ : ℂ := α ⟨0, Nat.succ_pos _⟩
    let α_rest : Fin rest.length → ℂ := fun l => α l.succ
    have hα₀ : ‖α₀‖ ≤ ((1 + B2 / vecNormSqGR u : ℚ) : ℝ) := hα ⟨0, Nat.succ_pos _⟩
    have hα_rest : ∀ l : Fin rest.length, ‖α_rest l‖ ≤ ((1 + B2 / vecNormSqGR (rest.get l) : ℚ) : ℝ) :=
      fun l => hα l.succ
    obtain ⟨c, hc_mem, hc_dist⟩ := gridComplex_cover (1 + B2 / vecNormSqGR u) δ hδ α₀ hα₀
    obtain ⟨w, hw_mem, hw_dist⟩ := ih α_rest hα_rest
    refine ⟨fun j => grAdd (w j) (grMul c (u j)), ?_, fun j => ?_⟩
    · simp only [gridAffineGR, List.mem_flatMap, List.mem_map]
      exact ⟨c, hc_mem, w, hw_mem, rfl⟩
    · have hsum_split : ∑ l : Fin (u :: rest).length, α l * grToComplex (((u :: rest).get l) j) =
          α₀ * grToComplex (u j) + ∑ l : Fin rest.length, α_rest l * grToComplex ((rest.get l) j) :=
        Fin.sum_univ_succ _
      have hbound_split : ∑ l : Fin (u :: rest).length, (1 + (vecNormSqGR ((u :: rest).get l) : ℝ)) =
          (1 + (vecNormSqGR u : ℝ)) + ∑ l : Fin rest.length, (1 + (vecNormSqGR (rest.get l) : ℝ)) :=
        Fin.sum_univ_succ _
      rw [hsum_split, hbound_split, grToComplex_add, grToComplex_mul]
      have hrearr : (grToComplex (v₀ j) + (α₀ * grToComplex (u j) +
            ∑ l : Fin rest.length, α_rest l * grToComplex ((rest.get l) j))) -
            (grToComplex (w j) + grToComplex c * grToComplex (u j)) =
          ((grToComplex (v₀ j) + ∑ l : Fin rest.length, α_rest l * grToComplex ((rest.get l) j)) -
            grToComplex (w j)) + (α₀ - grToComplex c) * grToComplex (u j) := by ring
      rw [hrearr]
      have huj : ‖grToComplex (u j)‖ ≤ 1 + (vecNormSqGR u : ℝ) := by
        have hsq : ‖grToComplex (u j)‖ ^ 2 ≤ (vecNormSqGR u : ℝ) := by
          rw [grToComplex_norm_sq]
          exact_mod_cast Finset.single_le_sum (fun i _ => grNormSq_nonneg (u i)) (Finset.mem_univ j)
        nlinarith [sq_nonneg (‖grToComplex (u j)‖ - 1), norm_nonneg (grToComplex (u j))]
      have hterm1 := hw_dist j
      have hterm2 : ‖(α₀ - grToComplex c) * grToComplex (u j)‖ ≤ 2 * (δ : ℝ) * (1 + (vecNormSqGR u : ℝ)) := by
        rw [norm_mul]
        exact mul_le_mul hc_dist huj (norm_nonneg _) (by positivity)
      calc ‖((grToComplex (v₀ j) + ∑ l : Fin rest.length, α_rest l * grToComplex ((rest.get l) j)) -
              grToComplex (w j)) + (α₀ - grToComplex c) * grToComplex (u j)‖
          ≤ ‖(grToComplex (v₀ j) + ∑ l : Fin rest.length, α_rest l * grToComplex ((rest.get l) j)) -
              grToComplex (w j)‖ + ‖(α₀ - grToComplex c) * grToComplex (u j)‖ := norm_add_le _ _
        _ ≤ 2 * (δ : ℝ) * (∑ l : Fin rest.length, (1 + (vecNormSqGR (rest.get l) : ℝ))) +
              2 * (δ : ℝ) * (1 + (vecNormSqGR u : ℝ)) := add_le_add hterm1 hterm2
        _ = 2 * (δ : ℝ) * ((1 + (vecNormSqGR u : ℝ)) +
              ∑ l : Fin rest.length, (1 + (vecNormSqGR (rest.get l) : ℝ))) := by ring

/-- Lipschitz bound for `r ↦ r^s` on `[0, R]` when `1 ≤ R` and `2 ≤ s ≤ S`. -/
private lemma rpow_lip_base {x y R s : ℝ} {S : ℕ}
    (hx0 : 0 ≤ x) (hxR : x ≤ R) (hy0 : 0 ≤ y) (hyR : y ≤ R) (hR1 : 1 ≤ R)
    (hs2 : 2 ≤ s) (hsS : s ≤ (S : ℝ)) :
    |x ^ s - y ^ s| ≤ (S : ℝ) * R ^ S * |x - y| := by
  have hderiv : ∀ t : ℝ, 0 < t → t ≤ R → |s * t ^ (s - 1)| ≤ (S : ℝ) * R ^ S := by
    intro t ht0 htR
    rw [abs_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos ht0 _))]
    have h1 : t ^ (s - 1) ≤ R ^ (s - 1) := Real.rpow_le_rpow ht0.le htR (by linarith)
    have h2 : R ^ (s - 1) ≤ R ^ (S : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
    rw [Real.rpow_natCast] at h2
    exact mul_le_mul hsS (h1.trans h2) (Real.rpow_nonneg ht0.le _) (Nat.cast_nonneg _)
  have hmvt : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ R → |b ^ s - a ^ s| ≤ (S : ℝ) * R ^ S * (b - a) := by
    intro a b ha0 hab hbR
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ => t ^ s) (Set.Icc a b) :=
        (continuous_id.rpow_const fun _ => Or.inr (by linarith)).continuousOn
      have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ => t ^ s) (s * t ^ (s - 1)) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_le_of_lt ha0 ht.1
        have h1 : HasDerivAt (fun u : ℝ => u ^ s) (s * t ^ (s - 1)) t := by
          have heq : (fun u : ℝ => u ^ s) =ᶠ[nhds t] (fun u : ℝ => Real.exp (s * Real.log u)) := by
            filter_upwards [eventually_gt_nhds ht_pos] with u hu
            rw [Real.rpow_def_of_pos hu, mul_comm]
          have hd : HasDerivAt (fun u : ℝ => Real.exp (s * Real.log u))
              (Real.exp (s * Real.log t) * (s * t⁻¹)) t :=
            (Real.hasDerivAt_exp _).comp t ((Real.hasDerivAt_log ht_pos.ne').const_mul s)
          have hval : Real.exp (s * Real.log t) * (s * t⁻¹) = s * t ^ (s - 1) := by
            rw [mul_comm s (Real.log t), ← Real.rpow_def_of_pos ht_pos,
              Real.rpow_sub ht_pos, Real.rpow_one, div_eq_mul_inv]; ring
          rw [hval] at hd
          exact hd.congr_of_eventuallyEq heq
        exact h1
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ s)
        (fun t : ℝ => s * t ^ (s - 1)) hlt hcont hdiff
      have hsub : b ^ s - a ^ s = (s * c ^ (s - 1)) * (b - a) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right
        (hderiv c (lt_of_le_of_lt ha0 hc.1) (le_trans hc.2.le hbR)) (sub_pos.mpr hlt).le
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (x ^ s), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hmvt x y hx0 hxy hyR
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hmvt y x hy0 hyx hxR

/-- Computable inner `ℓ_s`-minimization for `s = a / b ∈ [2, S]` to accuracy `η > 0`. -/
def approxFlaggedMomentQ {m dA : ℕ} (hdA : 0 < dA)
    (p : Fin m → ℚ) (H : Fin m → Matrix (Fin dA) (Fin dA) GaussRat)
    (S a b : ℕ) (η : ℚ) : ℚ :=
  let v₀ := transferBaseGR H
  let U := gramSchmidtGR (transferSubspaceGensGR hdA H)
  let B2 : ℚ := 2 * ((∑ j : Fin m, (p j)⁻¹) + (m : ℚ))
  let R₀ : ℚ := 1 + ∑ j : Fin m, (p j)⁻¹
  let Rmax : ℚ := R₀ + 1
  let KU : ℚ := 1 + (U.map fun u => 1 + vecNormSqGR u).sum
  let δ_grid : ℚ := min (1 / (2 * KU)) (η / (4 * ((max 1 S : ℕ) : ℚ) * Rmax ^ S * KU))
  let pts := gridAffineGR v₀ U B2 δ_grid
  let evalPt (v : Fin m → GaussRat) : ℚ :=
    ∑ j : Fin m, p j * approxRpowQ (grNormSq (v j)) a b (η / 2)
  pts.foldl (fun best v => min best (evalPt v)) (evalPt v₀)

private lemma list_foldl_min_le {α : Type*} (f : α → ℚ) (L : List α) (init : ℚ) :
    L.foldl (fun best x => min best (f x)) init ≤ init ∧
    ∀ x ∈ L, L.foldl (fun best x => min best (f x)) init ≤ f x := by
  induction L generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (min init (f a))
    refine ⟨h1.trans (min_le_left _ _), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h1.trans (min_le_right _ _)
    · exact h2 x hmem

private lemma le_list_foldl_min {α : Type*} (f : α → ℚ) (L : List α) (init c : ℚ)
    (hinit : c ≤ init) (hL : ∀ x ∈ L, c ≤ f x) :
    c ≤ L.foldl (fun best x => min best (f x)) init := by
  induction L generalizing init with
  | nil => simpa using hinit
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (min init (f a)) (le_min hinit (hL a (by simp))) (fun x hx => hL x (by simp [hx]))

set_option maxHeartbeats 400000 in
private lemma approxFlaggedMomentQ_spec {m dA : ℕ} (hdA : 0 < dA)
    (p : Fin m → ℚ) (hp : ∀ j, 0 < p j) (hsum : ∑ j : Fin m, p j = 1)
    (H : Fin m → Matrix (Fin dA) (Fin dA) GaussRat)
    (hH : ∀ j, opNorm (grMatToComplex (H j)) ≤ 1)
    (S a b : ℕ) (hb : 0 < b) (hs2 : 2 ≤ (a : ℝ) / (b : ℝ)) (hsS : (a : ℝ) / (b : ℝ) ≤ (S : ℝ))
    (η : ℚ) (hη : 0 < η) :
    let pr : Fin m → ℝ := fun j => (p j : ℝ)
    let Hr : Fin m → Matrix (Fin dA) (Fin dA) ℂ := fun j => grMatToComplex (H j)
    |(approxFlaggedMomentQ hdA p H S a b η : ℝ) - flaggedMoment pr Hr ((a : ℝ) / (b : ℝ))| ≤ (η : ℝ) := by
  intro pr Hr
  have hp_r : ∀ j, 0 < pr j := fun j => by dsimp [pr]; exact_mod_cast hp j
  have hsum_r : ∑ j : Fin m, pr j = 1 := by dsimp [pr]; exact_mod_cast hsum
  have hη_r : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  set s : ℝ := (a : ℝ) / (b : ℝ)
  set v₀ := transferBaseGR H
  set U := gramSchmidtGR (transferSubspaceGensGR hdA H)
  set B2 : ℚ := 2 * ((∑ j : Fin m, (p j)⁻¹) + (m : ℚ))
  set R₀ : ℚ := 1 + ∑ j : Fin m, (p j)⁻¹
  set Rmax : ℚ := R₀ + 1
  set KU : ℚ := 1 + (U.map fun u => 1 + vecNormSqGR u).sum
  set δ_grid : ℚ := min (1 / (2 * KU)) (η / (4 * ((max 1 S : ℕ) : ℚ) * Rmax ^ S * KU))
  set pts := gridAffineGR v₀ U B2 δ_grid
  let evalPt (v : Fin m → GaussRat) : ℚ :=
    ∑ j : Fin m, p j * approxRpowQ (grNormSq (v j)) a b (η / 2)
  have hS_pos : 0 < S := by
    have : (2 : ℝ) ≤ (S : ℝ) := hs2.trans hsS
    have : 2 ≤ S := by exact_mod_cast this
    omega
  have hmaxS : max 1 S = S := max_eq_right hS_pos
  have hKU_pos : 0 < KU := by
    have hnn : 0 ≤ (U.map fun u => 1 + vecNormSqGR u).sum := by
      apply List.sum_nonneg; intro x hx
      rw [List.mem_map] at hx; rcases hx with ⟨u, _, rfl⟩
      linarith [vecNormSqGR_nonneg u]
    dsimp [KU]; linarith
  have hR₀_ge1 : 1 ≤ R₀ := by
    have hnn : 0 ≤ ∑ j : Fin m, (p j)⁻¹ := Finset.sum_nonneg fun j _ => inv_nonneg.mpr (hp j).le
    dsimp [R₀]; linarith
  have hRmax_ge1 : 1 ≤ Rmax := by dsimp [Rmax]; linarith
  have hδ_pos : 0 < δ_grid := by
    dsimp [δ_grid]
    refine lt_min (by positivity) ?_
    have hS1 : (0 : ℚ) < ((max 1 S : ℕ) : ℚ) := by positivity
    positivity
  -- Evaluation error for any rational vector `v`
  have heval_err : ∀ v : Fin m → GaussRat,
      |(evalPt v : ℝ) - ∑ j : Fin m, pr j * ‖grToComplex (v j)‖ ^ s| ≤ (η : ℝ) / 2 := by
    intro v
    have h1 : (evalPt v : ℝ) - ∑ j : Fin m, pr j * ‖grToComplex (v j)‖ ^ s =
        ∑ j : Fin m, pr j * ((approxRpowQ (grNormSq (v j)) a b (η / 2) : ℝ) - ‖grToComplex (v j)‖ ^ s) := by
      dsimp [evalPt, pr]; push_cast
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    calc |∑ j : Fin m, pr j * ((approxRpowQ (grNormSq (v j)) a b (η / 2) : ℝ) - ‖grToComplex (v j)‖ ^ s)|
        ≤ ∑ j : Fin m, |pr j * ((approxRpowQ (grNormSq (v j)) a b (η / 2) : ℝ) - ‖grToComplex (v j)‖ ^ s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, pr j * ((η : ℝ) / 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_pos (hp_r j)]
          refine mul_le_mul_of_nonneg_left ?_ (hp_r j).le
          have hrpow : ‖grToComplex (v j)‖ ^ s = ((grNormSq (v j) : ℝ)) ^ ((a : ℝ) / (2 * (b : ℝ))) := by
            rw [← grToComplex_norm_sq, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
            congr 1; dsimp [s]; ring
          rw [hrpow]
          simpa using approxRpowQ_spec (grNormSq (v j)) (grNormSq_nonneg _) a b hb (η / 2) (by linarith)
      _ = (η : ℝ) / 2 := by rw [← Finset.sum_mul, hsum_r, one_mul]
  obtain ⟨hU_orth, hU_span⟩ := gramSchmidtGR_spec (transferSubspaceGensGR hdA H)
  -- Every point in `pts` (and `v₀`) represents `T(X)` for some `X` with `Tr X = 1`
  have hpt_admissible : ∀ v : Fin m → GaussRat,
      grVecToComplex v - grVecToComplex v₀ ∈ Submodule.span ℂ (grVecToComplex '' { u | u ∈ U }) →
      flaggedMoment pr Hr s ≤ ∑ j : Fin m, pr j * ‖grToComplex (v j)‖ ^ s := by
    intro v hv
    rw [hU_span, transferSubspaceGensGR_span hdA H] at hv
    obtain ⟨Y, hY_tr, hY_eq⟩ := hv
    let X₀ : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) • 1
    let X : Matrix (Fin dA) (Fin dA) ℂ := X₀ + Y
    have hX_tr : X.trace = 1 := by
      simp only [X, X₀, Matrix.trace_add, hY_tr, add_zero, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul]
      have hdA_ne : (dA : ℂ) ≠ 0 := by exact_mod_cast hdA.ne'
      push_cast; field_simp [hdA_ne]
    have hX_r : ∀ j : Fin m, flaggedR (Hr j) X = ‖grToComplex (v j)‖ := by
      intro j
      unfold flaggedR
      have htr : (Hr j * X).trace = grToComplex (v j) := by
        simp only [X, Matrix.mul_add, Matrix.trace_add]
        have h1 : (Hr j * X₀).trace = grToComplex (v₀ j) := (transferBaseGR_eq hdA H j).symm
        have h2 : (Hr j * Y).trace = grToComplex (v j) - grToComplex (v₀ j) := hY_eq j
        rw [h1, h2]; ring
      rw [htr]
    have hbdd : BddBelow { w : ℝ | ∃ X : Matrix (Fin dA) (Fin dA) ℂ, X.trace = 1 ∧
        w = ∑ j : Fin m, pr j * (flaggedR (Hr j) X) ^ s } :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun j _ => mul_nonneg (hp_r j).le (Real.rpow_nonneg (norm_nonneg _) _)⟩
    exact (csInf_le hbdd ⟨X, hX_tr, rfl⟩).trans_eq (Finset.sum_congr rfl fun j _ => by rw [hX_r j])
  -- Lower bound: `c_s - η ≤ approxFlaggedMomentQ`
  have hlo : flaggedMoment pr Hr s - (η : ℝ) ≤ (approxFlaggedMomentQ hdA p H S a b η : ℝ) := by
    have hmin_ge : ∀ v : Fin m → GaussRat,
        grVecToComplex v - grVecToComplex v₀ ∈ Submodule.span ℂ (grVecToComplex '' { u | u ∈ U }) →
        flaggedMoment pr Hr s - (η : ℝ) / 2 ≤ (evalPt v : ℝ) := by
      intro v hv
      have h1 := hpt_admissible v hv
      have h2 := (abs_le.mp (heval_err v)).1
      linarith
    -- Cast through the foldl minimum: `approxFlaggedMomentQ = min of evalPt`
    have hfold : ∀ (L : List (Fin m → GaussRat)) (init : ℚ) (c : ℝ),
        c ≤ (init : ℝ) → (∀ v ∈ L, c ≤ (evalPt v : ℝ)) →
        c ≤ ((L.foldl (fun best v => min best (evalPt v)) init : ℚ) : ℝ) := by
      intro L
      induction L with
      | nil => intro init c hi _; exact hi
      | cons x rest ih =>
        intro init c hi hL
        simp only [List.foldl_cons]
        exact ih (min init (evalPt x)) c (by rw [Rat.cast_min]; exact le_min hi (hL x List.mem_cons_self))
          (fun v hv => hL v (List.mem_cons_of_mem x hv))
    have hge := hfold pts (evalPt v₀) (flaggedMoment pr Hr s - (η : ℝ) / 2)
      (hmin_ge v₀ (by simp)) (fun v hv => hmin_ge v (gridAffineGR_mem_span v₀ U B2 δ_grid v hv))
    have hdef : approxFlaggedMomentQ hdA p H S a b η = pts.foldl (fun best v => min best (evalPt v)) (evalPt v₀) := rfl
    rw [hdef]
    linarith
  -- Upper bound: `approxFlaggedMomentQ ≤ c_s + η`
  have hhi : (approxFlaggedMomentQ hdA p H S a b η : ℝ) ≤ flaggedMoment pr Hr s + (η : ℝ) := by
    obtain ⟨Xstar, hXstar_tr, hXstar_eq⟩ := exists_min_flaggedMoment hdA pr hp_r Hr s hs2
    have hXstar_le1 : ∑ j : Fin m, pr j * (flaggedR (Hr j) Xstar) ^ s ≤ 1 := by
      rw [hXstar_eq]
      exact (flaggedMoment_bounds hdA pr hp_r hsum_r Hr hH s hs2).2.1.trans
        (flaggedMoment_bounds hdA pr hp_r hsum_r Hr hH s hs2).2.2
    let vstar : Fin m → ℂ := fun j => (Hr j * Xstar).trace
    let X₀ : Matrix (Fin dA) (Fin dA) ℂ := ((1 / (dA : ℝ) : ℝ) : ℂ) • 1
    have hX₀_tr : X₀.trace = 1 := by
      simp only [X₀, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      have hdA_ne : (dA : ℂ) ≠ 0 := by exact_mod_cast hdA.ne'
      push_cast; field_simp [hdA_ne]
    have hdiff_mem : vstar - grVecToComplex v₀ ∈ Submodule.span ℂ (grVecToComplex '' { u | u ∈ U }) := by
      rw [hU_span, transferSubspaceGensGR_span hdA H]
      refine ⟨Xstar - X₀, by rw [Matrix.trace_sub, hXstar_tr, hX₀_tr, sub_self], fun j => ?_⟩
      simp only [Matrix.mul_sub, Matrix.trace_sub, Pi.sub_apply, vstar, grVecToComplex]
      rw [transferBaseGR_eq hdA H j]
    obtain ⟨hcoords_eq, hpyth⟩ := orthBasis_coords U hU_orth (vstar - grVecToComplex v₀) hdiff_mem
    let α : Fin U.length → ℂ := fun l =>
      vecInner (grVecToComplex (U.get l)) (vstar - grVecToComplex v₀) / (vecNormSqGR (U.get l) : ℂ)
    -- Norm bounds: `‖vstar j‖^2 ≤ (p j)⁻¹`, `‖v₀ j‖^2 ≤ 1`, so `vecNormSq (vstar - v₀) ≤ B2`
    have hvstar_j : ∀ j : Fin m, ‖vstar j‖ ^ 2 ≤ ((p j)⁻¹ : ℝ) := by
      intro j
      have hterm : pr j * ‖vstar j‖ ^ s ≤ 1 :=
        (Finset.single_le_sum (fun k _ => mul_nonneg (hp_r k).le (Real.rpow_nonneg (norm_nonneg _) _))
          (Finset.mem_univ j)).trans hXstar_le1
      have hpow : ‖vstar j‖ ^ s ≤ (pr j)⁻¹ := by
        have h := (le_inv_mul_iff₀ (hp_r j)).mpr (by simpa [mul_one] using hterm)
        simpa [mul_one] using h
      have hp_le1 : pr j ≤ 1 := (Finset.single_le_sum (fun k _ => (hp_r k).le) (Finset.mem_univ j)).trans hsum_r.le
      have hinv_ge1 : 1 ≤ (pr j)⁻¹ := one_le_inv₀ (hp_r j) |>.mpr hp_le1
      have hr_le : ‖vstar j‖ ^ (2 : ℝ) ≤ (pr j)⁻¹ := by
        by_cases h1 : ‖vstar j‖ ≤ 1
        · exact (Real.rpow_le_one (norm_nonneg _) h1 (by norm_num)).trans hinv_ge1
        · push Not at h1
          exact (Real.rpow_le_rpow_of_exponent_le h1.le hs2).trans hpow
      rw [Real.rpow_two] at hr_le; simpa [pr] using hr_le
    have hv₀_j : ∀ j : Fin m, ‖grToComplex (v₀ j)‖ ^ 2 ≤ 1 := by
      intro j
      have h1 : ‖grToComplex (v₀ j)‖ = flaggedR (Hr j) X₀ := by
        unfold flaggedR; rw [transferBaseGR_eq hdA H j]
      rw [h1]
      have hle : flaggedR (Hr j) X₀ ≤ 1 := (flaggedR_maximallyMixed_le_one hdA (Hr j) (hH j)).1
      have hnn : 0 ≤ flaggedR (Hr j) X₀ := norm_nonneg _
      nlinarith
    have hnorm_diff : vecNormSq (vstar - grVecToComplex v₀) ≤ (B2 : ℝ) := by
      unfold vecNormSq
      have hterm : ∀ j : Fin m, ‖vstar j - grToComplex (v₀ j)‖ ^ 2 ≤ 2 * (((p j)⁻¹ : ℝ) + 1) := by
        intro j
        have h1 : ‖vstar j - grToComplex (v₀ j)‖ ≤ ‖vstar j‖ + ‖grToComplex (v₀ j)‖ := norm_sub_le _ _
        have h2 : ‖vstar j - grToComplex (v₀ j)‖ ^ 2 ≤ (‖vstar j‖ + ‖grToComplex (v₀ j)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h3 : (‖vstar j‖ + ‖grToComplex (v₀ j)‖) ^ 2 ≤ 2 * (‖vstar j‖ ^ 2 + ‖grToComplex (v₀ j)‖ ^ 2) := by
          nlinarith [sq_nonneg (‖vstar j‖ - ‖grToComplex (v₀ j)‖)]
        linarith [hvstar_j j, hv₀_j j]
      calc ∑ j : Fin m, ‖(vstar - grVecToComplex v₀) j‖ ^ 2
          ≤ ∑ j : Fin m, 2 * (((p j)⁻¹ : ℝ) + 1) := Finset.sum_le_sum fun j _ => hterm j
        _ = (B2 : ℝ) := by
            dsimp [B2]; push_cast
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hα_bound : ∀ l : Fin U.length, ‖α l‖ ≤ ((1 + B2 / vecNormSqGR (U.get l) : ℚ) : ℝ) := by
      intro l
      have hpos : (0 : ℝ) < (vecNormSqGR (U.get l) : ℝ) := by exact_mod_cast hU_orth.1 _ (List.get_mem U l)
      have hle_sum : ‖α l‖ ^ 2 * (vecNormSqGR (U.get l) : ℝ) ≤
          ∑ k : Fin U.length, ‖α k‖ ^ 2 * (vecNormSqGR (U.get k) : ℝ) :=
        Finset.single_le_sum (f := fun k : Fin U.length => ‖α k‖ ^ 2 * (vecNormSqGR (U.get k) : ℝ))
          (fun k _ => mul_nonneg (sq_nonneg _) (by exact_mod_cast (hU_orth.1 _ (List.get_mem U k)).le))
          (Finset.mem_univ l)
      have hpyth' : ∑ k : Fin U.length, ‖α k‖ ^ 2 * (vecNormSqGR (U.get k) : ℝ) =
          vecNormSq (vstar - grVecToComplex v₀) := hpyth
      have hterm : ‖α l‖ ^ 2 * (vecNormSqGR (U.get l) : ℝ) ≤ (B2 : ℝ) :=
        hle_sum.trans (hpyth'.trans_le hnorm_diff)
      have hsq : ‖α l‖ ^ 2 ≤ (B2 : ℝ) / (vecNormSqGR (U.get l) : ℝ) := (le_div_iff₀ hpos).mpr hterm
      rw [Rat.cast_add, Rat.cast_one, Rat.cast_div]
      nlinarith [sq_nonneg (‖α l‖ - 1), norm_nonneg (α l)]
    have hcover := gridAffineGR_cover v₀ U B2 δ_grid hδ_pos α hα_bound
    rcases hcover with ⟨vg, hvg_mem, hvg_dist⟩
    have hvstar_eq : ∀ j : Fin m, vstar j = grToComplex (v₀ j) + ∑ l : Fin U.length, α l * grToComplex ((U.get l) j) := by
      intro j
      have h := congrFun hcoords_eq j
      simp only [Pi.sub_apply, grVecToComplex] at h
      linear_combination h
    -- Bound the sum `∑ l, (1 + vecNormSqGR (U.get l)) ≤ KU`
    have hsum_le_KU : ∑ l : Fin U.length, (1 + (vecNormSqGR (U.get l) : ℝ)) ≤ (KU : ℝ) := by
      have hlist_r : ∀ (L : List (Fin m → GaussRat)),
          (∑ l : Fin L.length, (1 + (vecNormSqGR (L.get l) : ℝ))) =
          ((L.map fun u => 1 + vecNormSqGR u).sum : ℝ) := by
        intro L
        induction L with
        | nil => simp
        | cons u rest ih =>
          have hstep : ∑ l : Fin (u :: rest).length, (1 + (vecNormSqGR ((u :: rest).get l) : ℝ)) =
              (1 + (vecNormSqGR u : ℝ)) + ∑ l : Fin rest.length, (1 + (vecNormSqGR (rest.get l) : ℝ)) :=
            Fin.sum_univ_succ _
          rw [hstep, ih]
          simp [Rat.cast_add, Rat.cast_one]
      rw [hlist_r U]; dsimp [KU]; push_cast; linarith
    -- Distance bound `Δ := 2 * δ_grid * KU ≤ min 1 (η / (2 * S * Rmax^S))`
    have hΔ_le1 : 2 * (δ_grid : ℝ) * (KU : ℝ) ≤ 1 := by
      have h1 : (δ_grid : ℝ) ≤ 1 / (2 * (KU : ℝ)) := by exact_mod_cast min_le_left _ _
      have hKU_r : (0 : ℝ) < (KU : ℝ) := by exact_mod_cast hKU_pos
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (KU : ℝ))).mp h1
      linarith
    have hΔ_le_η : (S : ℝ) * (Rmax : ℝ) ^ S * (2 * (δ_grid : ℝ) * (KU : ℝ)) ≤ (η : ℝ) / 2 := by
      have h1 : (δ_grid : ℝ) ≤ (η : ℝ) / (4 * (S : ℝ) * (Rmax : ℝ) ^ S * (KU : ℝ)) := by
        have hm : δ_grid ≤ η / (4 * ((max 1 S : ℕ) : ℚ) * Rmax ^ S * KU) := min_le_right _ _
        rw [hmaxS] at hm
        exact_mod_cast hm
      have hKU_r : (0 : ℝ) < (KU : ℝ) := by exact_mod_cast hKU_pos
      have hRmax_r : (0 : ℝ) < (Rmax : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) < Rmax)
      have hden : 0 < 4 * (S : ℝ) * (Rmax : ℝ) ^ S * (KU : ℝ) := by positivity
      have hmul := (le_div_iff₀ hden).mp h1
      linarith
    have hvg_obj : ∑ j : Fin m, pr j * ‖grToComplex (vg j)‖ ^ s ≤ flaggedMoment pr Hr s + (η : ℝ) / 2 := by
      rw [← hXstar_eq]
      have hterm : ∀ j : Fin m, ‖grToComplex (vg j)‖ ^ s - (flaggedR (Hr j) Xstar) ^ s ≤ (η : ℝ) / 2 := by
        intro j
        have hdist_j : |‖grToComplex (vg j)‖ - ‖vstar j‖| ≤ 2 * (δ_grid : ℝ) * (KU : ℝ) := by
          have h1 : |‖grToComplex (vg j)‖ - ‖vstar j‖| ≤ ‖vstar j - grToComplex (vg j)‖ := by
            rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
          have h2 : ‖vstar j - grToComplex (vg j)‖ ≤
              2 * (δ_grid : ℝ) * ∑ l : Fin U.length, (1 + (vecNormSqGR (U.get l) : ℝ)) := by
            rw [hvstar_eq j]; exact hvg_dist j
          have h3 : 2 * (δ_grid : ℝ) * ∑ l : Fin U.length, (1 + (vecNormSqGR (U.get l) : ℝ)) ≤
              2 * (δ_grid : ℝ) * (KU : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le_KU (by exact_mod_cast (by linarith : (0 : ℚ) ≤ 2 * δ_grid))
          exact h1.trans (h2.trans h3)
        have hvstar_le_R₀ : ‖vstar j‖ ≤ (R₀ : ℝ) := by
          have hsq : ‖vstar j‖ ^ 2 ≤ ((p j)⁻¹ : ℝ) := hvstar_j j
          have hle : ((p j)⁻¹ : ℝ) ≤ ∑ k : Fin m, ((p k)⁻¹ : ℝ) :=
            Finset.single_le_sum (fun k _ => inv_nonneg.mpr (hp_r k).le) (Finset.mem_univ j)
          have hR₀_r : (R₀ : ℝ) = 1 + ∑ k : Fin m, ((p k)⁻¹ : ℝ) := by dsimp [R₀]; push_cast; rfl
          nlinarith [sq_nonneg (‖vstar j‖ - 1), norm_nonneg (vstar j)]
        have hvstar_le_Rmax : ‖vstar j‖ ≤ (Rmax : ℝ) := by
          have : (Rmax : ℝ) = (R₀ : ℝ) + 1 := by dsimp [Rmax]; push_cast; rfl
          linarith
        have hvg_le_Rmax : ‖grToComplex (vg j)‖ ≤ (Rmax : ℝ) := by
          have h1 := (abs_le.mp hdist_j).2
          have : (Rmax : ℝ) = (R₀ : ℝ) + 1 := by dsimp [Rmax]; push_cast; rfl
          linarith
        have hlip := rpow_lip_base (norm_nonneg (grToComplex (vg j))) hvg_le_Rmax
          (norm_nonneg (vstar j)) hvstar_le_Rmax (by exact_mod_cast hRmax_ge1) hs2 hsS
        have hprod : (S : ℝ) * (Rmax : ℝ) ^ S * |‖grToComplex (vg j)‖ - ‖vstar j‖| ≤ (η : ℝ) / 2 :=
          (mul_le_mul_of_nonneg_left hdist_j (by positivity)).trans hΔ_le_η
        exact ((le_abs_self _).trans hlip).trans hprod
      have hdiff : ∑ j : Fin m, pr j * ‖grToComplex (vg j)‖ ^ s -
          ∑ j : Fin m, pr j * (flaggedR (Hr j) Xstar) ^ s ≤ (η : ℝ) / 2 := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ j : Fin m, (pr j * ‖grToComplex (vg j)‖ ^ s - pr j * (flaggedR (Hr j) Xstar) ^ s)
            = ∑ j : Fin m, pr j * (‖grToComplex (vg j)‖ ^ s - (flaggedR (Hr j) Xstar) ^ s) :=
              Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ j : Fin m, pr j * ((η : ℝ) / 2) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm j) (hp_r j).le
          _ = (η : ℝ) / 2 := by rw [← Finset.sum_mul, hsum_r, one_mul]
      linarith
    have hmin_le : (approxFlaggedMomentQ hdA p H S a b η : ℝ) ≤ (evalPt vg : ℝ) := by
      have h := (list_foldl_min_le evalPt pts (evalPt v₀)).2 vg hvg_mem
      exact_mod_cast h
    have herr_vg := (abs_le.mp (heval_err vg)).2
    linarith
  rw [abs_le]; constructor <;> linarith

/-- Computable rational approximation of `c_⋆ = sup_{s ≥ 2} c_s` to arbitrary precision `ε > 0`. -/
def approxFlaggedCStarQ {m dA : ℕ} (hdA : 0 < dA) (hm : 0 < m)
    (p : Fin m → ℚ) (H : Fin m → Matrix (Fin dA) (Fin dA) GaussRat) (ε : ℚ) : ℚ :=
  let S := tailCutoffGR hdA p H (ε / 2)
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let Λ_rat : ℚ := 1 + Finset.univ.sup' hne (fun j : Fin m => (p j)⁻¹ ^ ((S + 1) / 2 + 1))
  let N_grid : ℕ := max 1 (Nat.ceil (4 * Λ_rat * ((S - 2 : ℕ) : ℚ) / ε))
  let vals : List ℚ := (List.range (N_grid + 1)).map fun i =>
    approxFlaggedMomentQ hdA p H S (2 * N_grid + i * (S - 2)) N_grid (ε / 2)
  vals.foldl max 0

/-- **Theorem 2(a) & Appendix A (Effective Approximability of `c_⋆`)**:
    For any exact Gaussian-rational flagged-isometry data `(p, H)` with `p_j > 0`, `∑ p_j = 1`,
    and `‖H_j‖_op ≤ 1`:
    1. `zeroTestGR H` computably decides `c_⋆ = 0` (`I_A ∉ span{H_j}`);
    2. `isScalarPhaseGR hdA (H j)` computably decides `H_j ∈ 𝕋 I_A`;
    3. `approxFlaggedCStarQ hdA hm p H ε : ℚ` computably approximates `c_⋆` within `ε`
       for every rational precision `ε > 0` (via effective tail cutoff, certified rational grid,
       and certified computable inner `ℓ_s`-minimization). -/
theorem theorem2_a_effective {m dA : ℕ} (hdA : 0 < dA) (hm : 0 < m)
    (p : Fin m → ℚ) (hp : ∀ j, 0 < p j) (hsum : ∑ j : Fin m, p j = 1)
    (H : Fin m → Matrix (Fin dA) (Fin dA) GaussRat)
    (hH : ∀ j, opNorm (grMatToComplex (H j)) ≤ 1) :
    let pr : Fin m → ℝ := fun j => (p j : ℝ)
    let Hr : Fin m → Matrix (Fin dA) (Fin dA) ℂ := fun j => grMatToComplex (H j)
    (zeroTestGR H = true ↔ flaggedCStar pr Hr = 0) ∧
    (∀ j : Fin m, isScalarPhaseGR hdA (H j) = true ↔ IsScalarPhase (Hr j)) ∧
    (∀ ε : ℚ, 0 < ε →
      |(approxFlaggedCStarQ hdA hm p H ε : ℝ) - flaggedCStar pr Hr| ≤ (ε : ℝ)) := by
  intro pr Hr
  refine ⟨zeroTestGR_iff hdA p hp hsum H hH, fun j => isScalarPhaseGR_iff hdA (H j), fun ε hε => ?_⟩
  have hp_r : ∀ j, 0 < pr j := fun j => by dsimp [pr]; exact_mod_cast hp j
  have hsum_r : ∑ j : Fin m, pr j = 1 := by dsimp [pr]; exact_mod_cast hsum
  have hε_r : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  set S := tailCutoffGR hdA p H (ε / 2)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set Λ_rat : ℚ := 1 + Finset.univ.sup' hne (fun j : Fin m => (p j)⁻¹ ^ ((S + 1) / 2 + 1))
  set N_grid : ℕ := max 1 (Nat.ceil (4 * Λ_rat * ((S - 2 : ℕ) : ℚ) / ε))
  have hN_pos : 0 < N_grid := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  obtain ⟨hS2, htail⟩ := tailCutoffGR_spec hdA p hp hsum H hH (ε / 2) (by linarith)
  have hS_real : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS2
  have hlip := (appendixA_tail_and_lipschitz hdA pr hp_r hsum_r Hr hH).2 (S : ℝ) hS_real
  -- Compare exact Lipschitz constant `Λ` to computable rational bound `Λ_rat`
  have hΛ_le : 1 + Finset.univ.sup' (Finset.nonempty_of_ne_empty (fun h => by simp [h] at hsum_r))
      (fun j : Fin m => (pr j) ^ (-((S : ℝ) + 1) / 2)) ≤ (Λ_rat : ℝ) := by
    have hcast_Λ : (Λ_rat : ℝ) = 1 + ((Finset.univ.sup' hne (fun j : Fin m => (p j)⁻¹ ^ ((S + 1) / 2 + 1)) : ℚ) : ℝ) := by
      dsimp [Λ_rat]; push_cast; rfl
    rw [hcast_Λ]
    refine add_le_add_right ?_ 1
    rw [Finset.sup'_le_iff]
    intro j hj
    have hp_le1 : pr j ≤ 1 := (Finset.single_le_sum (fun k _ => (hp_r k).le) hj).trans hsum_r.le
    have hinv_ge1 : 1 ≤ (pr j)⁻¹ := (one_le_inv₀ (hp_r j)).mpr hp_le1
    have hexp_le : ((S : ℝ) + 1) / 2 ≤ (((S + 1) / 2 + 1 : ℕ) : ℝ) := by
      have : S + 1 < 2 * ((S + 1) / 2 + 1) := by omega
      have hcast : (S : ℝ) + 1 < 2 * (((S + 1) / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hterm : (pr j) ^ (-((S : ℝ) + 1) / 2) ≤ ((p j)⁻¹ ^ ((S + 1) / 2 + 1) : ℚ) := by
      have h1 : (pr j) ^ (-((S : ℝ) + 1) / 2) = ((pr j)⁻¹) ^ (((S : ℝ) + 1) / 2) := by
        rw [Real.inv_rpow (hp_r j).le, ← Real.rpow_neg (hp_r j).le]; congr 1; ring
      rw [h1]
      have h2 := Real.rpow_le_rpow_of_exponent_le hinv_ge1 hexp_le
      rw [Real.rpow_natCast] at h2
      simpa [pr] using h2
    exact hterm.trans (by exact_mod_cast Finset.le_sup' (fun k : Fin m => (p k)⁻¹ ^ ((S + 1) / 2 + 1)) hj)
  have hΛ_rat_pos : (0 : ℝ) < (Λ_rat : ℝ) := by
    have hge_q : (0 : ℚ) ≤ Finset.univ.sup' hne (fun j : Fin m => (p j)⁻¹ ^ ((S + 1) / 2 + 1)) :=
      (pow_nonneg (inv_nonneg.mpr (hp ⟨0, hm⟩).le) _).trans
        (Finset.le_sup' (f := fun j : Fin m => (p j)⁻¹ ^ ((S + 1) / 2 + 1)) (Finset.mem_univ ⟨0, hm⟩))
    have hpos_q : (0 : ℚ) < Λ_rat := by dsimp [Λ_rat]; linarith
    exact_mod_cast hpos_q
  -- Grid points `s_i = 2 + i * (S - 2) / N_grid`
  let fgrid (i : ℕ) : ℚ := approxFlaggedMomentQ hdA p H S (2 * N_grid + i * (S - 2)) N_grid (ε / 2)
  have hgrid_err : ∀ i : ℕ, i ≤ N_grid →
      |(fgrid i : ℝ) - flaggedMoment pr Hr ((2 * N_grid + i * (S - 2) : ℕ) / (N_grid : ℝ))| ≤ (ε : ℝ) / 2 := by
    intro i hi
    have hsi_lo : 2 ≤ ((2 * N_grid + i * (S - 2) : ℕ) : ℝ) / (N_grid : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hN_pos)]
      push_cast; nlinarith [Nat.zero_le (i * (S - 2))]
    have hsi_hi : ((2 * N_grid + i * (S - 2) : ℕ) : ℝ) / (N_grid : ℝ) ≤ (S : ℝ) := by
      rw [div_le_iff₀ (by exact_mod_cast hN_pos)]
      have hnat : 2 * N_grid + i * (S - 2) ≤ S * N_grid := by
        have h1 : i * (S - 2) ≤ N_grid * (S - 2) := Nat.mul_le_mul_right _ hi
        have h2 : 2 * N_grid + N_grid * (S - 2) = S * N_grid := by
          have : 2 + (S - 2) = S := by omega
          calc 2 * N_grid + N_grid * (S - 2) = (2 + (S - 2)) * N_grid := by ring
            _ = S * N_grid := by rw [this]
        omega
      exact_mod_cast hnat
    simpa [fgrid] using approxFlaggedMomentQ_spec hdA p hp hsum H hH S
      (2 * N_grid + i * (S - 2)) N_grid hN_pos hsi_lo hsi_hi (ε / 2) (by linarith)
  -- Helper lemmas for `List.foldl max`
  have hfold_le : ∀ (L : List ℚ) (init : ℚ) (u : ℝ),
      (init : ℝ) ≤ u → (∀ x ∈ L, (x : ℝ) ≤ u) → ((L.foldl max init : ℚ) : ℝ) ≤ u := by
    intro L; induction L with
    | nil => intro init u hi _; exact hi
    | cons x rest ih =>
      intro init u hi hL; simp only [List.foldl_cons]
      exact ih (max init x) u (by rw [Rat.cast_max]; exact max_le hi (hL x List.mem_cons_self))
        (fun y hy => hL y (List.mem_cons_of_mem x hy))
  have hle_fold : ∀ (L : List ℚ) (init : ℚ) (x : ℚ),
      x ∈ L → (x : ℝ) ≤ ((L.foldl max init : ℚ) : ℝ) := by
    intro L; induction L with
    | nil => intro _ _ h; simp at h
    | cons a rest ih =>
      intro init x hx; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hmon : ∀ (M : List ℚ) (z : ℚ), z ≤ M.foldl max z := by
          intro M; induction M with
          | nil => intro z; exact le_rfl
          | cons b bs ihb => intro z; exact (le_max_left z b).trans (ihb (max z b))
        exact_mod_cast (le_max_right init x).trans (hmon rest (max init x))
      · exact ih (max init a) x hmem
  have hbdd_c : BddAbove { v : ℝ | ∃ s : ℝ, 2 ≤ s ∧ v = flaggedMoment pr Hr s } := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hb := flaggedMoment_bounds hdA pr hp_r hsum_r Hr hH s hs
    exact hb.2.1.trans hb.2.2
  have hcstar_nn : 0 ≤ flaggedCStar pr Hr := by
    have h2 : 0 ≤ flaggedMoment pr Hr 2 := by
      have hsc_nn : 0 ≤ scalarPhaseWeight pr Hr :=
        Finset.sum_nonneg fun j _ => by split_ifs <;> [exact (hp_r j).le; exact le_rfl]
      exact hsc_nn.trans (flaggedMoment_bounds hdA pr hp_r hsum_r Hr hH 2 le_rfl).1
    exact h2.trans (le_csSup hbdd_c ⟨2, le_rfl, rfl⟩)
  have hdef_cstar : approxFlaggedCStarQ hdA hm p H ε = ((List.range (N_grid + 1)).map fgrid).foldl max 0 := rfl
  -- Upper bound: `approxFlaggedCStarQ ≤ c_⋆ + ε`
  have hub : (approxFlaggedCStarQ hdA hm p H ε : ℝ) ≤ flaggedCStar pr Hr + (ε : ℝ) := by
    rw [hdef_cstar]
    refine hfold_le _ 0 (flaggedCStar pr Hr + (ε : ℝ)) (by simp; linarith) ?_
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨i, hi_mem, rfl⟩
    rw [List.mem_range] at hi_mem
    have hi : i ≤ N_grid := by omega
    have herr := (abs_le.mp (hgrid_err i hi)).2
    have hsi_lo : 2 ≤ ((2 * N_grid + i * (S - 2) : ℕ) : ℝ) / (N_grid : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hN_pos)]
      push_cast; nlinarith [Nat.zero_le (i * (S - 2))]
    have hle_cstar : flaggedMoment pr Hr (((2 * N_grid + i * (S - 2) : ℕ) : ℝ) / (N_grid : ℝ)) ≤
        flaggedCStar pr Hr := le_csSup hbdd_c ⟨_, hsi_lo, rfl⟩
    linarith
  -- Lower bound: `c_⋆ - ε ≤ approxFlaggedCStarQ`
  have hlb : flaggedCStar pr Hr - (ε : ℝ) ≤ (approxFlaggedCStarQ hdA hm p H ε : ℝ) := by
    have hgoal : flaggedCStar pr Hr ≤ (approxFlaggedCStarQ hdA hm p H ε : ℝ) + (ε : ℝ) := by
      unfold flaggedCStar
      refine csSup_le ⟨_, 2, le_rfl, rfl⟩ ?_
      rintro _ ⟨s, hs2, rfl⟩
      by_cases hsS : s ≤ (S : ℝ)
      · -- `s ∈ [2, S]`: pick nearest grid point `i`
        by_cases hS_eq2 : S = 2
        · have hs_eq2 : s = 2 := le_antisymm (by rw [hS_eq2] at hsS; exact_mod_cast hsS) hs2
          rw [hs_eq2]
          have herr := (abs_le.mp (hgrid_err 0 (Nat.zero_le _))).1
          have hval : ((2 * N_grid + 0 * (S - 2) : ℕ) : ℝ) / (N_grid : ℝ) = 2 := by
            have hneN : (N_grid : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
            push_cast; field_simp [hneN]; ring
          rw [hval] at herr
          have hmem : fgrid 0 ∈ (List.range (N_grid + 1)).map fgrid :=
            List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), rfl⟩
          have hle := hle_fold _ 0 (fgrid 0) hmem
          rw [hdef_cstar]
          linarith
        · have hSm2_pos : (0 : ℝ) < ((S - 2 : ℕ) : ℝ) := by
            have : 0 < S - 2 := by omega
            exact_mod_cast this
          let t : ℝ := (s - 2) * (N_grid : ℝ) / ((S - 2 : ℕ) : ℝ)
          have ht0 : 0 ≤ t := by positivity
          have htN : t ≤ (N_grid : ℝ) := by
            dsimp [t]; rw [div_le_iff₀ hSm2_pos]
            have h1 : s - 2 ≤ ((S - 2 : ℕ) : ℝ) := by
              rw [Nat.cast_sub hS2]; norm_num; linarith
            nlinarith
          let i : ℕ := min N_grid (Nat.floor t)
          have hi : i ≤ N_grid := min_le_left _ _
          let s_i : ℝ := ((2 * N_grid + i * (S - 2) : ℕ) : ℝ) / (N_grid : ℝ)
          have hsi_lo : 2 ≤ s_i := by
            dsimp [s_i]; rw [le_div_iff₀ (by exact_mod_cast hN_pos)]
            push_cast; nlinarith [Nat.zero_le (i * (S - 2))]
          have hsi_hi : s_i ≤ (S : ℝ) := by
            dsimp [s_i]; rw [div_le_iff₀ (by exact_mod_cast hN_pos)]
            have hnat : 2 * N_grid + i * (S - 2) ≤ S * N_grid := by
              have h1 : i * (S - 2) ≤ N_grid * (S - 2) := Nat.mul_le_mul_right _ hi
              have h2 : 2 * N_grid + N_grid * (S - 2) = S * N_grid := by
                have : 2 + (S - 2) = S := by omega
                calc 2 * N_grid + N_grid * (S - 2) = (2 + (S - 2)) * N_grid := by ring
                  _ = S * N_grid := by rw [this]
              omega
            exact_mod_cast hnat
          have hdist_s : |s - s_i| ≤ ((S - 2 : ℕ) : ℝ) / (N_grid : ℝ) := by
            have hsi_eq : s_i = 2 + (i : ℝ) * ((S - 2 : ℕ) : ℝ) / (N_grid : ℝ) := by
              dsimp [s_i]; have hneN : (N_grid : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
              push_cast; field_simp [hneN]
            have hs_eq : s = 2 + t * ((S - 2 : ℕ) : ℝ) / (N_grid : ℝ) := by
              dsimp [t]; have hneN : (N_grid : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
              field_simp [hneN, hSm2_pos.ne']; ring
            have hti : |t - (i : ℝ)| ≤ 1 := by
              have hfl_le : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
              have hfl_lt : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
              have hfl_le_N : Nat.floor t ≤ N_grid := Nat.floor_le_of_le htN
              have hi_eq : i = Nat.floor t := min_eq_right hfl_le_N
              rw [hi_eq, abs_le]; constructor <;> linarith
            rw [hs_eq, hsi_eq]
            have hsub : 2 + t * ((S - 2 : ℕ) : ℝ) / (N_grid : ℝ) - (2 + (i : ℝ) * ((S - 2 : ℕ) : ℝ) / (N_grid : ℝ)) =
                (t - (i : ℝ)) * (((S - 2 : ℕ) : ℝ) / (N_grid : ℝ)) := by ring
            have hN_r_pos : (0 : ℝ) < (N_grid : ℝ) := by exact_mod_cast hN_pos
            rw [hsub, abs_mul, abs_of_pos (div_pos hSm2_pos hN_r_pos)]
            nlinarith [div_pos hSm2_pos hN_r_pos]
          have hmesh : (Λ_rat : ℝ) * (((S - 2 : ℕ) : ℝ) / (N_grid : ℝ)) ≤ (ε : ℝ) / 4 := by
            have hN_ge : 4 * (Λ_rat : ℝ) * ((S - 2 : ℕ) : ℝ) / (ε : ℝ) ≤ (N_grid : ℝ) := by
              have h1 : (4 * Λ_rat * ((S - 2 : ℕ) : ℚ) / ε : ℚ) ≤ (Nat.ceil (4 * Λ_rat * ((S - 2 : ℕ) : ℚ) / ε) : ℚ) :=
                Nat.le_ceil _
              have h2 : (Nat.ceil (4 * Λ_rat * ((S - 2 : ℕ) : ℚ) / ε) : ℚ) ≤ (N_grid : ℚ) := by
                exact_mod_cast le_max_right 1 _
              exact_mod_cast h1.trans h2
            have hN_r : (0 : ℝ) < (N_grid : ℝ) := by exact_mod_cast hN_pos
            have hmul := (div_le_iff₀ hε_r).mp hN_ge
            rw [mul_div_assoc', div_le_iff₀ hN_r]; linarith
          have hlip_s := hlip s s_i hs2 hsS hsi_lo hsi_hi
          have hdiff_c : flaggedMoment pr Hr s - flaggedMoment pr Hr s_i ≤ (ε : ℝ) / 4 := by
            have h1 := (le_abs_self _).trans hlip_s
            have h2 := mul_le_mul hΛ_le hdist_s (abs_nonneg _) hΛ_rat_pos.le
            linarith
          have herr := (abs_le.mp (hgrid_err i hi)).1
          have hmem : fgrid i ∈ (List.range (N_grid + 1)).map fgrid :=
            List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
          have hle := hle_fold _ 0 (fgrid i) hmem
          rw [hdef_cstar]
          linarith
      · -- `s > S`: tail truncation gives `c_s ≤ w_sc + ε/4 ≤ c_2 + ε/4 ≤ fgrid 0 + 3ε/4`
        push Not at hsS
        have htail_s := (htail s hsS.le).2
        have hw_le_c2 : scalarPhaseWeight pr Hr ≤ flaggedMoment pr Hr 2 :=
          (flaggedMoment_bounds hdA pr hp_r hsum_r Hr hH 2 le_rfl).1
        have herr := (abs_le.mp (hgrid_err 0 (Nat.zero_le _))).1
        have hval : ((2 * N_grid + 0 * (S - 2) : ℕ) : ℝ) / (N_grid : ℝ) = 2 := by
          have hneN : (N_grid : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
          push_cast; field_simp [hneN]; ring
        rw [hval] at herr
        have hmem : fgrid 0 ∈ (List.range (N_grid + 1)).map fgrid :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), rfl⟩
        have hle := hle_fold _ 0 (fgrid 0) hmem
        rw [hdef_cstar]
        have hε_div : ((ε / 2 : ℚ) : ℝ) / 2 = (ε : ℝ) / 4 := by push_cast; ring
        rw [hε_div] at htail_s
        linarith
    linarith
  rw [abs_le]; constructor <;> linarith

end InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
