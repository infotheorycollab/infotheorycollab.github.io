import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.PlugIn
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.RareBlock

/-! Operational copy and purified-query plug-in reductions for Theorem 3(b).
Given any finite-output infidelity tomographer (in the copy model on `S` copies
or in the adaptive purified-query model on `Q` queries) with failure at most
`1/6` at tolerance `η = ε²/(400κ)`, running it independently on `ρ` and `σ`
and evaluating the classical hockey-stick quadrature `estimate` yields an
`ε`-accurate relative entropy estimator with failure at most `1/3`, using `S`
pairs of copies (or `2Q` total queries). -/
noncomputable section
open Matrix Finset Real InfoTheory InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.HockeyPlugin
open Recovery (Op Hist power)
open Product RareBlock Adaptive Simulate

/-- The confidence bookkeeping uses only the two independent output laws. -/
theorem independent_failure {r : ℕ} {ι : Type} [Fintype ι]
    {κ ε δ : ℝ} (hk : 1 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (est : ι → DensityMatrix r) (ρ σ : DensityMatrix r) (D : ℝ)
    (htail : |truncated ρ σ κ ε - D| ≤ ε / 4)
    (pρ pσ : ι → ℝ) (hpρ_nn : ∀ i, 0 ≤ pρ i) (hpσ_nn : ∀ j, 0 ≤ pσ j)
    (hpρ_sum : ∑ i, pρ i = 1) (hpσ_sum : ∑ j, pσ j = 1)
    (hρ : (∑ i, if ε ^ 2 / (400 * κ) < 1 - rootFidelity (est i) ρ then pρ i else 0) ≤ δ)
    (hσ : (∑ i, if ε ^ 2 / (400 * κ) < 1 - rootFidelity (est i) σ then pσ i else 0) ≤ δ) :
    let n : ℕ := ⌈10 * κ / ε⌉₊
    let m : ℕ := ⌈40 / ε ^ 2⌉₊
    let out (p : ι × ι) : ℝ := estimate (est p.1) (est p.2) κ ε n m
    (∑ p : ι × ι, if ε < |out p - D| then pρ p.1 * pσ p.2 else 0) ≤ δ + δ := by
  intro n m out
  rw [Fintype.sum_prod_type]
  have hpt (i j : ι) :
      (if ε < |out (i, j) - D| then pρ i * pσ j else 0) ≤
        (if ε ^ 2 / (400 * κ) < 1 - rootFidelity (est i) ρ then pρ i * pσ j else 0) +
        (if ε ^ 2 / (400 * κ) < 1 - rootFidelity (est j) σ then pρ i * pσ j else 0) := by
    by_cases hbad : ε < |out (i, j) - D|
    · simp only [hbad, ↓reduceIte]
      by_cases h1 : ε ^ 2 / (400 * κ) < 1 - rootFidelity (est i) ρ
      · simp only [h1, ↓reduceIte]
        have h2 : 0 ≤ if ε ^ 2 / (400 * κ) < 1 - rootFidelity (est j) σ then pρ i * pσ j else 0 := by
          split_ifs
          · exact mul_nonneg (hpρ_nn i) (hpσ_nn j)
          · exact le_rfl
        linarith
      · by_cases h2 : ε ^ 2 / (400 * κ) < 1 - rootFidelity (est j) σ
        · simp only [h1, h2, ↓reduceIte, zero_add, le_refl]
        · exfalso
          have herr := estimate_error ρ σ (est i) (est j) hk hε hε'
            (le_of_not_gt h1) (le_of_not_gt h2) htail (Nat.le_ceil _) (Nat.le_ceil _)
          dsimp only [out] at hbad
          linarith
    · simp only [hbad, ↓reduceIte]
      exact add_nonneg
        (by split_ifs; exact mul_nonneg (hpρ_nn i) (hpσ_nn j); exact le_rfl)
        (by split_ifs; exact mul_nonneg (hpρ_nn i) (hpσ_nn j); exact le_rfl)
  calc
    ∑ i, ∑ j, (if ε < |out (i, j) - D| then pρ i * pσ j else 0)
      ≤ ∑ i, ∑ j, ((if ε ^ 2 / (400 * κ) < 1 - rootFidelity (est i) ρ then pρ i * pσ j else 0) +
          (if ε ^ 2 / (400 * κ) < 1 - rootFidelity (est j) σ then pρ i * pσ j else 0)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = (∑ i, if ε ^ 2 / (400 * κ) < 1 - rootFidelity (est i) ρ then pρ i else 0) +
        (∑ j, if ε ^ 2 / (400 * κ) < 1 - rootFidelity (est j) σ then pσ j else 0) := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : ε ^ 2 / (400 * κ) < 1 - rootFidelity (est i) ρ
        · simp only [h1, ↓reduceIte, ← Finset.mul_sum, hpσ_sum, mul_one]
        · simp [h1]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h2 : ε ^ 2 / (400 * κ) < 1 - rootFidelity (est j) σ
        · simp only [h2, ↓reduceIte, ← Finset.sum_mul, hpρ_sum, one_mul]
        · simp [h2]
    _ ≤ δ + δ := add_le_add hρ hσ

theorem copy_at {r S : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {κ ε δ : ℝ} (hk : 1 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (M : ι → Op (Hist S (Fin r))) (est : ι → DensityMatrix r)
    (hMpos : ∀ i, (M i).PosSemidef) (hMsum : ∑ i, M i = 1)
    (hTomo : ∀ τ : DensityMatrix r,
      (∑ i, if ε ^ 2 / (400 * κ) < 1 - rootFidelity (est i) τ then
        (M i * power S τ.mat).trace.re else 0) ≤ δ) :
    ∃ (N : (ι × ι) → Op (Hist S (Fin r × Fin r))) (out : (ι × ι) → ℝ),
      (∀ p, (N p).PosSemidef) ∧ ∑ p, N p = 1 ∧
      ∀ (ρ σ : DensityMatrix r) (D : ℝ),
        |truncated ρ σ κ ε - D| ≤ ε / 4 →
        (∑ p, if ε < |out p - D| then
          (N p * power S (ρ.mat ⊗ₖ σ.mat)).trace.re else 0) ≤ δ + δ := by
  let n : ℕ := ⌈10 * κ / ε⌉₊
  let m : ℕ := ⌈40 / ε ^ 2⌉₊
  let N (p : ι × ι) : Op (Hist S (Fin r × Fin r)) :=
    (M p.1 ⊗ₖ M p.2).submatrix (pairEquiv S (Fin r)) (pairEquiv S (Fin r))
  let out (p : ι × ι) : ℝ := estimate (est p.1) (est p.2) κ ε n m
  refine ⟨N, out, ?_, ?_, ?_⟩
  · intro p
    exact ((hMpos p.1).kronecker (hMpos p.2)).submatrix _
  · have hsum : ∑ p : ι × ι, (M p.1 ⊗ₖ M p.2) = (1 : Op (Hist S (Fin r) × Hist S (Fin r))) := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ a : ι, ∑ b : ι, (M a ⊗ₖ M b) = M a ⊗ₖ ∑ b : ι, M b := by
        intro a; ext x y; simp [Matrix.kroneckerMap_apply, Finset.mul_sum]
      simp_rw [h1, hMsum]
      have h2 : ∑ a : ι, (M a ⊗ₖ (1 : Op (Hist S (Fin r)))) = (∑ a : ι, M a) ⊗ₖ 1 := by
        ext x y; simp [Matrix.kroneckerMap_apply, Finset.sum_mul]
      rw [h2, hMsum, Matrix.one_kronecker_one]
    have hsub : ∑ p : ι × ι, N p =
        (∑ p : ι × ι, (M p.1 ⊗ₖ M p.2)).submatrix (pairEquiv S (Fin r)) (pairEquiv S (Fin r)) := by
      ext x y; simp [N]
    rw [hsub, hsum]
    ext x y; simp [Matrix.one_apply]
  · intro ρ σ D htail
    have hprob (p : ι × ι) :
        (N p * power S (ρ.mat ⊗ₖ σ.mat)).trace.re =
          (M p.1 * power S ρ.mat).trace.re * (M p.2 * power S σ.mat).trace.re := by
      have hp : power S (ρ.mat ⊗ₖ σ.mat) =
          (power S ρ.mat ⊗ₖ power S σ.mat).submatrix (pairEquiv S (Fin r)) (pairEquiv S (Fin r)) := by
        ext x y
        simp only [power, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
          pairEquiv, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
      dsimp only [N]
      rw [hp, trace_submatrix_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
      have h1 := Product.trace_prob (hMpos p.1) (power_pos ρ.posSemidef S)
      have h2 := Product.trace_prob (hMpos p.2) (power_pos σ.posSemidef S)
      rw [← h1, ← h2]
      simp [Complex.mul_re]
    let pρ (i : ι) : ℝ := (M i * power S ρ.mat).trace.re
    let pσ (j : ι) : ℝ := (M j * power S σ.mat).trace.re
    have hpρ_nn (i : ι) : 0 ≤ pρ i :=
      Observation.expectation_nonneg (hMpos i).nonneg (power_pos ρ.posSemidef S)
    have hpσ_nn (j : ι) : 0 ≤ pσ j :=
      Observation.expectation_nonneg (hMpos j).nonneg (power_pos σ.posSemidef S)
    have hpρ_sum : ∑ i, pρ i = 1 := by
      simp only [pρ, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hMsum, Matrix.one_mul]
      have htr : (power S ρ.mat).trace = 1 := by
        change (tensor (H := fun _ : Fin S => Fin r) (fun _ => ρ.mat)).trace = 1
        rw [tensor_trace]; simp [ρ.trace_one]
      rw [htr, Complex.one_re]
    have hpσ_sum : ∑ j, pσ j = 1 := by
      simp only [pσ, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hMsum, Matrix.one_mul]
      have htr : (power S σ.mat).trace = 1 := by
        change (tensor (H := fun _ : Fin S => Fin r) (fun _ => σ.mat)).trace = 1
        rw [tensor_trace]; simp [σ.trace_one]
      rw [htr, Complex.one_re]
    simp_rw [hprob]
    exact independent_failure hk hε hε' est ρ σ D htail pρ pσ hpρ_nn hpσ_nn hpρ_sum hpσ_sum
      (hTomo ρ) (hTomo σ)

/-- Operational copy plug-in reduction of Theorem 3(b):
any `S`-copy POVM infidelity tomographer at tolerance `ε²/(400κ)` and failure
`≤ 1/6` yields an `S`-pair POVM relative entropy estimator at tolerance `ε` and
failure `≤ 1/3`, conditional on the truncated integral representation of
Hirche and Tomamichel (Corollary 2.3). -/
theorem copy_plugin {r S : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {κ ε : ℝ} (hk : 1 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (M : ι → Op (Hist S (Fin r))) (est : ι → DensityMatrix r)
    (hMpos : ∀ i, (M i).PosSemidef) (hMsum : ∑ i, M i = 1)
    (hTomo : ∀ τ : DensityMatrix r,
      (∑ i, if ε ^ 2 / (400 * κ) < 1 - rootFidelity (est i) τ then
        (M i * power S τ.mat).trace.re else 0) ≤ 1 / 6) :
    ∃ (N : (ι × ι) → Op (Hist S (Fin r × Fin r))) (out : (ι × ι) → ℝ),
      (∀ p, (N p).PosSemidef) ∧ ∑ p, N p = 1 ∧
      ∀ (ρ σ : DensityMatrix r) (D : ℝ),
        |truncated ρ σ κ ε - D| ≤ ε / 4 →
        (∑ p, if ε < |out p - D| then
          (N p * power S (ρ.mat ⊗ₖ σ.mat)).trace.re else 0) ≤ 1 / 3 := by
  simpa only [show (1:ℝ)/6+1/6 = 1/3 by norm_num] using
    copy_at hk hε hε' M est hMpos hMsum hTomo

/-- Operational purified-query plug-in reduction of Theorem 3(b):
given any `Q`-query infidelity tomographer on `ℂ^r` with failure `≤ 1/6` at
tolerance `ε²/(400κ)`, running it independently on `U_ρ` and `U_σ` (total
cost `2Q` queries) and evaluating `estimate` achieves additive error `≤ ε`
with failure `≤ 1/3`. -/
theorem query_plugin {r Q : ℕ} {A_w H ι : Type}
    [Fintype A_w] [DecidableEq A_w] [Fintype H] [DecidableEq H]
    [Fintype ι] [DecidableEq ι]
    {κ ε : ℝ} (hk : 1 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 1)
    {F : Op H → Op (A_w × H) → Op (A_w × H)}
    (hr : Run A_w H Q F)
    (T : Op (A_w × H)) (hT : T.PosSemidef) (hT1 : T.trace = 1)
    (M : ι → Op (A_w × H)) (est : ι → DensityMatrix r)
    (hMpos : ∀ i, (M i).PosSemidef) (hMsum : ∑ i, M i = 1)
    (Valid : DensityMatrix r → Op H → Prop)
    (hValidProj : ∀ τ P, Valid τ P → IsStarProjection P)
    (hTomo : ∀ (τ : DensityMatrix r) (P : Op H), Valid τ P →
      (∑ i, if ε ^ 2 / (400 * κ) < 1 - rootFidelity (est i) τ then
        (F P (M i) * T).trace.re else 0) ≤ 1 / 6) :
    ∃ (out : (ι × ι) → ℝ),
      ∀ (ρ σ : DensityMatrix r) (Pρ Pσ : Op H) (D : ℝ),
        Valid ρ Pρ → Valid σ Pσ → |truncated ρ σ κ ε - D| ≤ ε / 4 →
        (∑ p : ι × ι, if ε < |out p - D| then
          (F Pρ (M p.1) * T).trace.re * (F Pσ (M p.2) * T).trace.re else 0) ≤ 1 / 3 := by
  let n : ℕ := ⌈10 * κ / ε⌉₊
  let m : ℕ := ⌈40 / ε ^ 2⌉₊
  let out (p : ι × ι) : ℝ := estimate (est p.1) (est p.2) κ ε n m
  refine ⟨out, ?_⟩
  intro ρ σ Pρ Pσ D hPρ hPσ htail
  have hF_nn : ∀ {k : ℕ} {G : Op H → Op (A_w × H) → Op (A_w × H)},
      Run A_w H k G → ∀ P X, X.PosSemidef → (G P X).PosSemidef := by
    intro k G hrun
    induction hrun with
    | start => intro _ _ hX; exact hX
    | step K _ _ ih =>
      intro P X hX
      exact ih P _ (Matrix.posSemidef_sum univ fun i _ => hX.conjTranspose_mul_mul_same _)
    | query _ _ _ ih =>
      intro P X hX
      exact ih P _ (hX.conjTranspose_mul_mul_same _)
  have hF_one : ∀ {k : ℕ} {G : Op H → Op (A_w × H) → Op (A_w × H)},
      Run A_w H k G → ∀ P, IsStarProjection P → G P 1 = 1 := by
    intro k G hrun
    induction hrun with
    | start => intro _ _; rfl
    | step K hk _ ih =>
      intro P hP
      dsimp only
      rw [hk]
      exact ih P hP
    | query T₀ hT₀ _ ih =>
      intro P hP
      dsimp only
      have hpr := Swap.project_tensor hT₀ hP
      have hu : (1 - 2 * (T₀ ⊗ₖ P))ᴴ * (1 - 2 * (T₀ ⊗ₖ P)) = 1 := by
        rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
          show (2 : Op (A_w × H))ᴴ = 2 from by simp, ← star_eq_conjTranspose, hpr.isSelfAdjoint.star_eq]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc]
        noncomm_ring
        rw [hpr.isIdempotentElem.eq]
        module
      rw [Matrix.mul_one, hu]
      exact ih P hP
  have hF_sum : ∀ {k : ℕ} {G : Op H → Op (A_w × H) → Op (A_w × H)},
      Run A_w H k G → ∀ P (f : ι → Op (A_w × H)), G P (∑ i, f i) = ∑ i, G P (f i) := by
    intro k G hrun
    induction hrun with
    | start => intro _ _; rfl
    | step K _ _ ih =>
      intro P f
      have hpull : pull K (∑ i, f i) = ∑ i, pull K (f i) := by
        simp only [pull, Matrix.mul_sum, Matrix.sum_mul]; exact Finset.sum_comm
      dsimp only
      rw [hpull, ih]
    | query _ _ _ ih =>
      intro P f
      dsimp only
      simp only [Matrix.mul_sum, Matrix.sum_mul, ih]
  let pρ (i : ι) : ℝ := (F Pρ (M i) * T).trace.re
  let pσ (j : ι) : ℝ := (F Pσ (M j) * T).trace.re
  have hpρ_nn (i : ι) : 0 ≤ pρ i :=
    Observation.expectation_nonneg (hF_nn hr Pρ (M i) (hMpos i)).nonneg hT
  have hpσ_nn (j : ι) : 0 ≤ pσ j :=
    Observation.expectation_nonneg (hF_nn hr Pσ (M j) (hMpos j)).nonneg hT
  have hpρ_sum : ∑ i, pρ i = 1 := by
    simp only [pρ, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ← hF_sum hr Pρ M,
      hMsum, hF_one hr Pρ (hValidProj ρ Pρ hPρ), Matrix.one_mul, hT1, Complex.one_re]
  have hpσ_sum : ∑ j, pσ j = 1 := by
    simp only [pσ, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ← hF_sum hr Pσ M,
      hMsum, hF_one hr Pσ (hValidProj σ Pσ hPσ), Matrix.one_mul, hT1, Complex.one_re]
  simpa only [show (1:ℝ)/6+1/6 = 1/3 by norm_num] using
    independent_failure hk hε hε' est ρ σ D htail pρ pσ hpρ_nn hpσ_nn hpρ_sum hpσ_sum
      (hTomo ρ Pρ hPρ) (hTomo σ Pσ hPσ)


/-- Event form of joint dimension reduction. A single measurement is
pulled back before the unknown pair or the event is chosen. Its event
probability is bounded by the common-isometry worst case plus 1/24.
This is the only property used of the channel of Lowe and Tan. -/
def Compress (d r S : ℕ) (κ : ℝ) :=
  ∀ (Y : Type) [Fintype Y] (M : Y → Op (Hist S (Fin r × Fin r))),
    (∀ i, (M i).PosSemidef) → ∑ i, M i = 1 →
    ∃ N : Y → Op (Hist S (Fin d × Fin d)), (∀ i, (N i).PosSemidef) ∧ ∑ i, N i = 1 ∧
    ∀ ρ σ : DensityMatrix d, ρ.mat ≤ (κ:ℂ) • σ.mat → σ.mat.rank ≤ r →
    ∀ (B : Y → Prop) [DecidablePred B] (u : ℝ),
      (∀ a b : DensityMatrix r, a.mat ≤ (κ:ℂ) • b.mat → entropyD a b = entropyD ρ σ →
        (∑ i, if B i then (M i * power S (a.mat ⊗ₖ b.mat)).trace.re else 0) ≤ u) →
      (∑ i, if B i then (N i * power S (ρ.mat ⊗ₖ σ.mat)).trace.re else 0) ≤ u + 1/24

def Tail (r : ℕ) (κ ε : ℝ) :=
  ∀ a b : DensityMatrix r, a.mat ≤ (κ:ℂ) • b.mat →
    |truncated a b κ ε - entropyD a b| ≤ ε/4

theorem ambient {d r S : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {κ ε : ℝ} (hk : 1 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hcompress : Compress d r S κ) (htail : Tail r κ ε)
    (M : ι → Op (Hist S (Fin r))) (est : ι → DensityMatrix r)
    (hMpos : ∀ i, (M i).PosSemidef) (hMsum : ∑ i, M i = 1)
    (hTomo : ∀ τ : DensityMatrix r,
      (∑ i, if ε ^ 2 / (400 * κ) < 1 - rootFidelity (est i) τ then
        (M i * power S τ.mat).trace.re else 0) ≤ 1 / 8) :
    ∃ (N : (ι × ι) → Op (Hist S (Fin d × Fin d))) (out : (ι × ι) → ℝ),
      (∀ p, (N p).PosSemidef) ∧ ∑ p, N p = 1 ∧
      ∀ ρ σ : DensityMatrix d, ρ.mat ≤ (κ:ℂ) • σ.mat → σ.mat.rank ≤ r →
        (∑ p, if ε < |out p - entropyD ρ σ| then
          (N p * power S (ρ.mat ⊗ₖ σ.mat)).trace.re else 0) ≤ 1 / 3 := by
  obtain ⟨R,out,hR,hR',h⟩ := copy_at hk hε hε' M est hMpos hMsum hTomo
  obtain ⟨N,hN,hN',hn⟩ := hcompress _ R hR hR'
  refine ⟨N,out,hN,hN',?_⟩
  intro ρ σ hd hr
  apply (hn ρ σ hd hr (fun p => ε < |out p - entropyD ρ σ|) (1/8+1/8) ?_).trans (by norm_num)
  intro a b hab he
  rw [← he]
  exact h a b _ (htail a b hab)

/-- Single-run infidelity tomography on arbitrary purified unitaries.
The oracle contains its marginal as a specification only. Its gate
is the sole input read by the circuit. -/
structure Tomographer (r : ℕ) (E : Type) [Fintype E] [DecidableEq E]
    (j : Fin r × E) (Q : ℕ) (η : ℝ) where
  dim : ℕ
  size : ℕ
  init : Fin dim
  circuit : (Unit → Op (Fin r × E)) → Op (Fin dim)
  budget : Batch.Circuit Unit (Fin r × E) Q circuit
  measurement : Fin size → Op (Fin dim)
  physical : Batch.POVM measurement
  est : Fin size → DensityMatrix r
  prob : Batch.Oracle r E j → Fin size → ℝ
  born : ∀ u i, prob u i = Batch.Born init (measurement i) (circuit (fun _ => u.gate))
  pos : ∀ u i, 0 ≤ prob u i
  norm : ∀ u, ∑ i, prob u i = 1
  accuracy : ∀ u, (∑ i, if η < 1 - rootFidelity (est i) u.state then prob u i else 0) ≤ 1 / 6

/-- Two independent runs on the same auxiliary size, each with Q
calls, followed by a fixed classical readout. No relation between
the two completions or involutivity of either gate is required. -/
theorem purified {r Q : ℕ} {E : Type} [Fintype E] [DecidableEq E] {j : Fin r × E}
    {κ ε : ℝ} (hk : 1 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 1) (htail : Tail r κ ε)
    (T : Tomographer r E j Q (ε^2/(400*κ))) :
    ∃ out : (Fin T.size × Fin T.size) → ℝ,
      ∀ u v : Batch.Oracle r E j, u.state.mat ≤ (κ:ℂ) • v.state.mat →
        (∑ p, if ε < |out p - entropyD u.state v.state| then
          Batch.Born T.init (T.measurement p.1) (T.circuit (fun _ => u.gate)) *
          Batch.Born T.init (T.measurement p.2) (T.circuit (fun _ => v.gate)) else 0) ≤ 1 / 3 := by
  refine ⟨fun p => estimate (T.est p.1) (T.est p.2) κ ε ⌈10*κ/ε⌉₊ ⌈40/ε^2⌉₊,?_⟩
  intro u v h
  have ha := independent_failure hk hε hε' T.est u.state v.state _ (htail _ _ h)
    (T.prob u) (T.prob v) (T.pos u) (T.pos v) (T.norm u) (T.norm v)
    (T.accuracy u) (T.accuracy v)
  simpa only [T.born,show (1:ℝ)/6+1/6 = 1/3 by norm_num] using ha

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.HockeyPlugin
