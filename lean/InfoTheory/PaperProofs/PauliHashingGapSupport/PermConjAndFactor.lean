import InfoTheory.PaperProofs.PauliHashingGapSupport.Lemma1AndCapacity

/-!
# Permutation Conjugation, Partial-Trace Factoring, and Channel Tensor Factoring

Compact support utilities for `Lemma1Inductive`:
- `permConj` and its preservation of `PosSemidef`, `trace`, `vnEntropyNat`, `relEntropyNat`.
- `support_of_le_four`, `relEntropyNat_kron_maxMixed2_eq`, `relEntropyNat_maxMixedN_eq`.
- `partialTraceB_channelLeftExt` and `partialTraceA_channelLeftExt`.
- `swapLeftMid`, `assocMulEquiv`, `channelLeftExt_tensor_factor`, `channelLeftExt_tensor_factor_rev`,
  `pauliPowerChannel_succ_factor`, `compPowerChannel_succ_factor`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Permutation conjugation utilities -/

/-- Reindex a square matrix by an equivalence `e : Fin a ≃ Fin b`. -/
def permConj {a b : ℕ} (e : Fin a ≃ Fin b) (M : Matrix (Fin a) (Fin a) ℂ) :
    Matrix (Fin b) (Fin b) ℂ :=
  Matrix.of fun i j => M (e.symm i) (e.symm j)

theorem permConj_posSemidef {a b : ℕ} (e : Fin a ≃ Fin b) {M : Matrix (Fin a) (Fin a) ℂ}
    (hM : M.PosSemidef) : (permConj e M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have h := congrFun (congrFun hM.1.eq (e.symm i)) (e.symm j)
    simpa [permConj, Matrix.conjTranspose_apply] using h
  · let y : Fin a → ℂ := fun k => x (e k)
    have hdot : star x ⬝ᵥ (permConj e M).mulVec x = star y ⬝ᵥ M.mulVec y := by
      simp only [dotProduct, Matrix.mulVec, permConj, Matrix.of_apply, Pi.star_apply, y]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [hdot]; exact hM.2 y

theorem permConj_trace {a b : ℕ} (e : Fin a ≃ Fin b) (M : Matrix (Fin a) (Fin a) ℂ) :
    (permConj e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, permConj, Matrix.of_apply]
  exact Equiv.sum_comp e.symm (fun k => M k k)

theorem permConj_sum {a b : ℕ} (e : Fin a ≃ Fin b) {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin a) (Fin a) ℂ) :
    permConj e (∑ i ∈ s, f i) = ∑ i ∈ s, permConj e (f i) := by
  ext r c; simp [permConj, Matrix.sum_apply]

theorem permConj_eq_unitary_conj {d : ℕ} (e : Fin d ≃ Fin d) (M : Matrix (Fin d) (Fin d) ℂ) :
    let P : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => if j = e.symm i then 1 else 0
    Pᴴ * P = 1 ∧ permConj e M = P * M * Pᴴ := by
  intro P
  have hPU : Pᴴ * P = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e a)]
    · simp [eq_comm]
    · intro x _ hx
      have hne : a ≠ e.symm x := fun h => hx (by rw [h, e.apply_symm_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hPU, ?_⟩
  ext i j
  simp only [permConj, Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem vnEntropyNat_permConj {a b : ℕ} (e : Fin a ≃ Fin b) (M : Matrix (Fin a) (Fin a) ℂ) :
    vnEntropyNat (permConj e M) = vnEntropyNat M := by
  have hab : a = b := by simpa using Fintype.card_congr e
  subst hab
  obtain ⟨hPU, hconj⟩ := permConj_eq_unitary_conj e M
  rw [hconj]; unfold vnEntropyNat; rw [matEntropy_unitary_conj _ hPU]

theorem relEntropyNat_permConj {a b : ℕ} (e : Fin a ≃ Fin b)
    (V W : Matrix (Fin a) (Fin a) ℂ) (hW : W.IsHermitian) :
    relEntropyNat (permConj e V) (permConj e W) = relEntropyNat V W := by
  have hab : a = b := by simpa using Fintype.card_congr e
  subst hab
  obtain ⟨hPU, hV⟩ := permConj_eq_unitary_conj e V
  obtain ⟨_, hW'⟩ := permConj_eq_unitary_conj e W
  rw [hV, hW']; exact relEntropyNat_unitary_conj _ V W hPU hW

/-- Support condition for `PartialTraceDPI`: if `0 ≤ V ≤ 4 W`, then every zero-eigenvalue
eigenvector of `W` annihilates `V`. -/
theorem support_of_le_four {d : ℕ} {V W : Matrix (Fin d) (Fin d) ℂ}
    (hV : V.PosSemidef) (hle : ((4 : ℂ) • W - V).PosSemidef)
    (hWH : W.IsHermitian) (i : Fin d) (hi : hWH.eigenvalues i = 0) :
    (((hWH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * V *
      (hWH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i i).re = 0 := by
  let U : Matrix (Fin d) (Fin d) ℂ := hWH.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hWH.eigenvectorUnitary.2
  have hW_diag : Uᴴ * W * U = Matrix.diagonal (fun j => (hWH.eigenvalues j : ℂ)) := by
    have hspec : W = U * Matrix.diagonal (fun j => (hWH.eigenvalues j : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hWH.spectral_theorem
    calc Uᴴ * W * U = Uᴴ * (U * Matrix.diagonal (fun j => (hWH.eigenvalues j : ℂ)) * Uᴴ) * U := by
          conv_lhs => rw [hspec]
      _ = (Uᴴ * U) * Matrix.diagonal (fun j => (hWH.eigenvalues j : ℂ)) * (Uᴴ * U) := by
          simp [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp
  have hconj_V : (Uᴴ * V * U).PosSemidef := by
    have h := hV.mul_mul_conjTranspose_same Uᴴ; simpa using h
  have hconj_le : ((4 : ℂ) • (Uᴴ * W * U) - (Uᴴ * V * U)).PosSemidef := by
    have h := hle.mul_mul_conjTranspose_same Uᴴ
    have heq : Uᴴ * ((4 : ℂ) • W - V) * U = (4 : ℂ) • (Uᴴ * W * U) - (Uᴴ * V * U) := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    simpa [heq] using h
  have hnn : 0 ≤ ((Uᴴ * V * U) i i).re := by
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hconj_V).2 (Pi.single i 1)
    have hdot : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Uᴴ * V * U).mulVec (Pi.single i 1) = (Uᴴ * V * U) i i := by
      simp [Matrix.mulVec_single]
    rw [hdot] at hv; exact (Complex.le_def.mp hv).1
  have hup : 0 ≤ (((4 : ℂ) • (Uᴴ * W * U) - (Uᴴ * V * U)) i i).re := by
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hconj_le).2 (Pi.single i 1)
    have hdot : star (Pi.single i (1 : ℂ)) ⬝ᵥ ((4 : ℂ) • (Uᴴ * W * U) - (Uᴴ * V * U)).mulVec (Pi.single i 1) =
        ((4 : ℂ) • (Uᴴ * W * U) - (Uᴴ * V * U)) i i := by
      simp [Matrix.mulVec_single]
    rw [hdot] at hv; exact (Complex.le_def.mp hv).1
  rw [hW_diag] at hup
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
    hi, Complex.ofReal_zero, mul_zero, zero_sub, Complex.neg_re] at hup
  linarith

/-! ### Exact chain rule for `D(β_{n+1} ‖ π_{2^{n+1}})` -/

theorem relEntropyNat_kron_maxMixed2_eq {d : ℕ} (hd : 0 < d)
    {V : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ} (hV : V.PosSemidef) (hVtr : V.trace = 1) :
    relEntropyNat V (kronMat maxMixed2 (partialTraceA V)) =
      -vnEntropyNat V + vnEntropyNat (partialTraceA V) + Real.log 2 := by
  have hprod := relEntropyNat_product_target (by norm_num : (0 : ℕ) < 2) hd hV
    (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => by norm_num)
    (fun _ : Fin d => (1 : ℝ)) (fun _ => by norm_num)
    (fun _ _ h => by
      rcases h with h1 | h2
      · norm_num at h1
      · norm_num at h2)
  dsimp only at hprod
  have hmax : maxMixed2 = Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) := by
    ext a b; by_cases h : a = b <;> simp [maxMixed2, h]
  have h1_diag : kronMat (Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)))
      (Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ))) =
      Matrix.diagonal (fun _ : Fin (2 * d) => ((1 / 2 : ℝ) : ℂ)) := by
    ext r c; simp only [kronMat, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp only [hrc, ↓reduceIte]
      by_cases hdiv : r.1 / d = c.1 / d
      · have hmod : r.1 % d ≠ c.1 % d := by
          intro hm; apply hrc; ext
          have hr := Nat.div_add_mod r.1 d
          have hc := Nat.div_add_mod c.1 d
          rw [hdiv, hm] at hr; linarith
        have hfin : (⟨r.1 % d, Nat.mod_lt _ hd⟩ : Fin d) ≠ ⟨c.1 % d, Nat.mod_lt _ hd⟩ :=
          fun h => hmod (congrArg Fin.val h)
        simp [hfin]
      · have hfin : (⟨r.1 / d, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 2) ≠
            ⟨c.1 / d, Nat.div_lt_of_lt_mul (by omega)⟩ :=
          fun h => hdiv (congrArg Fin.val h)
        simp [hfin]
  have hLHS : relEntropyNat V
      (kronMat (Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)))
               (Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)))) =
      -vnEntropyNat V + Real.log 2 := by
    rw [h1_diag, relEntropyNat_diag_general]
    have htr : ∑ i : Fin (2 * d), (V i i).re = 1 := by
      have := congrArg Complex.re hVtr
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
    rw [← Finset.sum_mul, htr, one_mul, one_div, Real.log_inv]; ring
  have hRHS2 : relEntropyNat (partialTraceA V) (Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ))) =
      -vnEntropyNat (partialTraceA V) := by
    rw [relEntropyNat_diag_general]; simp
  rw [hmax]; linarith

theorem relEntropyNat_maxMixedN_eq (n : ℕ) {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hMtr : M.trace = 1) :
    relEntropyNat M (maxMixedN n).mat = -vnEntropyNat M + (n : ℝ) * Real.log 2 := by
  have hdiag : (maxMixedN n).mat = Matrix.diagonal (fun _ : Fin (2 ^ n) => (((1 / (2 ^ n : ℝ)) : ℝ) : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [maxMixedN, h]
  rw [hdiag, relEntropyNat_diag_general]
  have htr : ∑ i : Fin (2 ^ n), (M i i).re = 1 := by
    have := congrArg Complex.re hMtr
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
  rw [← Finset.sum_mul, htr, one_mul, one_div, Real.log_inv, Real.log_pow]; ring

/-! ### Entrywise Kronecker helpers -/

theorem kronMat_mk_add {m₁ n₁ m₂ n₂ : ℕ} (hm₂ : 0 < m₂) (hn₂ : 0 < n₂)
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    (r₁ : Fin m₁) (r₂ : Fin m₂) (c₁ : Fin n₁) (c₂ : Fin n₂) :
    kronMat A B ⟨r₁.1 * m₂ + r₂.1, by nlinarith [r₁.2, r₂.2]⟩
                ⟨c₁.1 * n₂ + c₂.1, by nlinarith [c₁.2, c₂.2]⟩ = A r₁ c₁ * B r₂ c₂ := by
  have h1 : (r₁.1 * m₂ + r₂.1) / m₂ = r₁.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm₂, Nat.div_eq_of_lt r₂.2, zero_add]
  have h2 : (r₁.1 * m₂ + r₂.1) % m₂ = r₂.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₂.2]
  have h3 : (c₁.1 * n₂ + c₂.1) / n₂ = c₁.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn₂, Nat.div_eq_of_lt c₂.2, zero_add]
  have h4 : (c₁.1 * n₂ + c₂.1) % n₂ = c₂.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c₂.2]
  simp only [kronMat, Matrix.of_apply, h1, h2, h3, h4, Fin.eta]

theorem kronMat_finProdFinEquiv {m₁ n₁ m₂ n₂ : ℕ} (hm₂ : 0 < m₂) (hn₂ : 0 < n₂)
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    (r : Fin m₁ × Fin m₂) (c : Fin n₁ × Fin n₂) :
    kronMat A B (finProdFinEquiv r) (finProdFinEquiv c) = A r.1 c.1 * B r.2 c.2 := by
  have hr : finProdFinEquiv r = ⟨r.1.1 * m₂ + r.2.1, by nlinarith [r.1.2, r.2.2]⟩ := by
    ext; simp [finProdFinEquiv]; ring
  have hc : finProdFinEquiv c = ⟨c.1.1 * n₂ + c.2.1, by nlinarith [c.1.2, c.2.2]⟩ := by
    ext; simp [finProdFinEquiv]; ring
  rw [hr, hc, kronMat_mk_add hm₂ hn₂]

/-! ### Partial-trace interaction with `channelLeftExt` -/

/-- Tracing out the ancilla `B` commutes with a channel `C` acting on `A`:
`partialTraceB (channelLeftExt C m M) = C.applyMat (partialTraceB M)`. -/
theorem partialTraceB_channelLeftExt {d e m : ℕ} (hm : 0 < m)
    (C : QuantumChannel d e) (M : Matrix (Fin (d * m)) (Fin (d * m)) ℂ) :
    partialTraceB (dA := e) (dB := m) (channelLeftExt C m M) =
      C.applyMat (partialTraceB (dA := d) (dB := m) M) := by
  ext r c
  simp only [partialTraceB, channelLeftExt, QuantumChannel.applyMat, Matrix.of_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hreidx : ∀ f : Fin (d * m) → ℂ,
      ∑ idx : Fin (d * m), f idx =
      ∑ u : Fin d, ∑ v : Fin m, f ⟨u.1 * m + v.1, by nlinarith [u.2, v.2]⟩ := by
    intro f
    rw [← Equiv.sum_comp (finProdFinEquiv (m := d) (n := m)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    congr 1; ext; simp [finProdFinEquiv]; ring
  have hterm : ∀ j : Fin m,
      ∑ y : Fin (d * m),
        (∑ x : Fin (d * m),
          kronMat (C.kraus a) (1 : Matrix (Fin m) (Fin m) ℂ)
            ⟨r.1 * m + j.1, by nlinarith [r.2, j.2]⟩ x * M x y) *
        star (kronMat (C.kraus a) (1 : Matrix (Fin m) (Fin m) ℂ)
          ⟨c.1 * m + j.1, by nlinarith [c.2, j.2]⟩ y) =
      ∑ y : Fin d, (∑ x : Fin d, C.kraus a r x *
        M ⟨x.1 * m + j.1, by nlinarith [x.2, j.2]⟩ ⟨y.1 * m + j.1, by nlinarith [y.2, j.2]⟩) *
        star (C.kraus a c y) := by
    intro j
    rw [hreidx]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single j]
    · congr 1
      · rw [hreidx]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single j]
        · rw [kronMat_mk_add hm hm]; simp
        · intro w _ hw; rw [kronMat_mk_add hm hm]; simp [Matrix.one_apply, Ne.symm hw]
        · intro h; exact absurd (Finset.mem_univ j) h
      · rw [kronMat_mk_add hm hm]; simp
    · intro v _ hv; rw [kronMat_mk_add hm hm]; simp [Matrix.one_apply, Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]

/-- Tracing out the channel output `A` after a trace-preserving channel `C` leaves the ancilla
marginal unchanged: `partialTraceA (channelLeftExt C m M) = partialTraceA M`. -/
theorem partialTraceA_channelLeftExt {d e m : ℕ} (hm : 0 < m)
    (C : QuantumChannel d e) (M : Matrix (Fin (d * m)) (Fin (d * m)) ℂ) :
    partialTraceA (dA := e) (dB := m) (channelLeftExt C m M) =
      partialTraceA (dA := d) (dB := m) M := by
  ext r c
  simp only [partialTraceA, channelLeftExt, Matrix.of_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hreidx : ∀ f : Fin (d * m) → ℂ,
      ∑ idx : Fin (d * m), f idx =
      ∑ u : Fin d, ∑ v : Fin m, f ⟨u.1 * m + v.1, by nlinarith [u.2, v.2]⟩ := by
    intro f
    rw [← Equiv.sum_comp (finProdFinEquiv (m := d) (n := m)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    congr 1; ext; simp [finProdFinEquiv]; ring
  have hterm : ∀ (a : Fin e) (b : Fin C.numKraus),
      ∑ y : Fin (d * m),
        (∑ x : Fin (d * m),
          kronMat (C.kraus b) (1 : Matrix (Fin m) (Fin m) ℂ)
            ⟨a.1 * m + r.1, by nlinarith [a.2, r.2]⟩ x * M x y) *
        star (kronMat (C.kraus b) (1 : Matrix (Fin m) (Fin m) ℂ)
          ⟨a.1 * m + c.1, by nlinarith [a.2, c.2]⟩ y) =
      ∑ y : Fin d, ∑ x : Fin d,
        (star (C.kraus b a y) * C.kraus b a x) *
          M ⟨x.1 * m + r.1, by nlinarith [x.2, r.2]⟩ ⟨y.1 * m + c.1, by nlinarith [y.2, c.2]⟩ := by
    intro a b
    rw [hreidx]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single c]
    · rw [hreidx, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul, Finset.sum_eq_single r]
      · rw [kronMat_mk_add hm hm, kronMat_mk_add hm hm]; simp; ring
      · intro w _ hw; rw [kronMat_mk_add hm hm]; simp [Matrix.one_apply, Ne.symm hw]
      · intro h; exact absurd (Finset.mem_univ r) h
    · intro v _ hv; rw [kronMat_mk_add hm hm]; simp [Matrix.one_apply, Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ c) h
  simp_rw [hterm]
  -- Swap sums to ∑ y, ∑ x, (∑ b, (K_bᴴ * K_b) y x) * M (x, r) (y, c)
  trans ∑ y : Fin d, ∑ x : Fin d,
      (∑ b : Fin C.numKraus, ((C.kraus b)ᴴ * C.kraus b) y x) *
        M ⟨x.1 * m + r.1, by nlinarith [x.2, r.2]⟩ ⟨y.1 * m + c.1, by nlinarith [y.2, c.2]⟩
  · rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.conjTranspose_apply]
  · have htp : ∀ y x : Fin d,
        (∑ b : Fin C.numKraus, ((C.kraus b)ᴴ * C.kraus b) y x) = if y = x then 1 else 0 := by
      intro y x
      have := congrFun (congrFun C.tracePreserving y) x
      simpa [Matrix.sum_apply, Matrix.one_apply] using this
    simp_rw [htp]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ y) h

/-! ### Zero-qubit base cases and tensor factoring equivalences -/

theorem channelLeftExt_zero_pauli (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (m : ℕ) (M : Matrix (Fin (2 ^ 0 * m)) (Fin (2 ^ 0 * m)) ℂ) :
    channelLeftExt (pauliPowerChannel p hp_nn hp_sum 0) m M = M := by
  unfold channelLeftExt pauliPowerChannel
  have h1 : (Finset.univ : Finset (Fin (4 ^ 0))) = {⟨0, by norm_num⟩} := by
    ext x; fin_cases x; simp
  rw [h1, Finset.sum_singleton]
  have hK : ∀ f : Fin 0 → Matrix (Fin 2) (Fin 2) ℂ,
      kronPowerMat 0 f = (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) := by
    intro f; ext a b
    have ha : a = ⟨0, by simp⟩ := Fin.ext (by have := a.2; simp at this; omega)
    have hb : b = ⟨0, by simp⟩ := Fin.ext (by have := b.2; simp at this; omega)
    subst ha; subst hb; simp [kronPowerMat]
  dsimp only
  rw [hK, kronMat_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem channelLeftExt_zero_comp (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (m : ℕ) (M : Matrix (Fin (2 ^ 0 * m)) (Fin (2 ^ 0 * m)) ℂ) :
    channelLeftExt (compPowerChannel p hp_nn hp_sum 0) m M = M := by
  change ∑ _ : Fin 1,
      kronMat (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) * M *
      (kronMat (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ = M
  rw [kronMat_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  simp

/-- Equivalence `Fin ((a * b) * c) ≃ Fin (b * (a * c))` swapping the first two factors. -/
def swapLeftMid (a b c : ℕ) : Fin ((a * b) * c) ≃ Fin (b * (a * c)) :=
  ((finProdFinEquiv (m := a * b) (n := c)).symm.trans
    (Equiv.prodCongr (finProdFinEquiv (m := a) (n := b)).symm (Equiv.refl (Fin c)))).trans
    (((Equiv.prodCongr (Equiv.prodComm (Fin a) (Fin b)) (Equiv.refl (Fin c))).trans
      (Equiv.prodAssoc (Fin b) (Fin a) (Fin c))).trans
      ((Equiv.prodCongr (Equiv.refl (Fin b)) (finProdFinEquiv (m := a) (n := c))).trans
        (finProdFinEquiv (m := b) (n := a * c))))

/-- Equivalence `Fin ((a * b) * c) ≃ Fin (a * (b * c))` reassociating factors. -/
def assocMulEquiv (a b c : ℕ) : Fin ((a * b) * c) ≃ Fin (a * (b * c)) :=
  finCongr (Nat.mul_assoc a b c)

/-- Helper: applying `C ⊗ D` on `(d₁ * d₂) * m` factors as `C` first, then `D`. -/
theorem channelLeftExt_tensor_factor {d₁ d₂ e₁ e₂ m : ℕ}
    (C : QuantumChannel d₁ e₁) (D : QuantumChannel d₂ e₂)
    (CD : QuantumChannel (d₁ * d₂) (e₁ * e₂))
    (hCD : ∀ M : Matrix (Fin ((d₁ * d₂) * m)) (Fin ((d₁ * d₂) * m)) ℂ,
      channelLeftExt CD m M =
        ∑ a : Fin C.numKraus, ∑ b : Fin D.numKraus,
          kronMat (kronMat (C.kraus a) (D.kraus b)) (1 : Matrix (Fin m) (Fin m) ℂ) * M *
          (kronMat (kronMat (C.kraus a) (D.kraus b)) (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ)
    (M : Matrix (Fin ((d₁ * d₂) * m)) (Fin ((d₁ * d₂) * m)) ℂ) :
    permConj (swapLeftMid e₁ e₂ m) (channelLeftExt CD m M) =
      channelLeftExt D (e₁ * m)
        (permConj (swapLeftMid e₁ d₂ m)
          (permConj (assocMulEquiv e₁ d₂ m).symm
            (channelLeftExt C (d₂ * m) (permConj (assocMulEquiv d₁ d₂ m) M)))) := by
  rw [hCD, permConj_sum]
  simp_rw [permConj_sum]
  rw [Finset.sum_comm]
  unfold channelLeftExt
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [permConj_sum, permConj_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  -- Prove termwise via Kraus-operator intertwining!
  let KL : Matrix (Fin (e₂ * (e₁ * m))) (Fin ((d₁ * d₂) * m)) ℂ :=
    Matrix.of fun r x =>
      kronMat (kronMat (C.kraus a) (D.kraus b)) (1 : Matrix (Fin m) (Fin m) ℂ)
        ((swapLeftMid e₁ e₂ m).symm r) x
  let KR : Matrix (Fin (e₂ * (e₁ * m))) (Fin ((d₁ * d₂) * m)) ℂ :=
    Matrix.of fun r x =>
      (kronMat (D.kraus b) (1 : Matrix (Fin (e₁ * m)) (Fin (e₁ * m)) ℂ) *
        Matrix.of fun u v =>
          kronMat (C.kraus a) (1 : Matrix (Fin (d₂ * m)) (Fin (d₂ * m)) ℂ)
            (assocMulEquiv e₁ d₂ m ((swapLeftMid e₁ d₂ m).symm u))
            (assocMulEquiv d₁ d₂ m v)) r x
  have hK : KL = KR := by
    ext r x
    by_cases hm : m = 0
    · subst hm; exact Fin.elim0 (finProdFinEquiv.symm x).2
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    by_cases he1 : e₁ = 0
    · subst he1; exact Fin.elim0 (finProdFinEquiv.symm (finProdFinEquiv.symm r).2).1
    have he1_pos : 0 < e₁ := Nat.pos_of_ne_zero he1
    by_cases hd2 : d₂ = 0
    · subst hd2; exact Fin.elim0 (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2
    have hd2_pos : 0 < d₂ := Nat.pos_of_ne_zero hd2
    have he2_pos : 0 < e₂ := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 (finProdFinEquiv.symm r).1
    have he1m_pos : 0 < e₁ * m := Nat.mul_pos he1_pos hm_pos
    have hd2m_pos : 0 < d₂ * m := Nat.mul_pos hd2_pos hm_pos
    let pr := finProdFinEquiv.symm r
    let r2 : Fin e₂ := pr.1
    let r1 : Fin e₁ := (finProdFinEquiv.symm pr.2).1
    let rm : Fin m := (finProdFinEquiv.symm pr.2).2
    let px := finProdFinEquiv.symm x
    let x1 : Fin d₁ := (finProdFinEquiv.symm px.1).1
    let x2 : Fin d₂ := (finProdFinEquiv.symm px.1).2
    let xm : Fin m := px.2
    have hr_eq : r = finProdFinEquiv (r2, finProdFinEquiv (r1, rm)) := by
      show r = finProdFinEquiv (pr.1, finProdFinEquiv (finProdFinEquiv.symm pr.2))
      rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
    have hx_eq : x = finProdFinEquiv (finProdFinEquiv (x1, x2), xm) := by
      show x = finProdFinEquiv (finProdFinEquiv (finProdFinEquiv.symm px.1), px.2)
      rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
    have hswap_r : (swapLeftMid e₁ e₂ m).symm r = finProdFinEquiv (finProdFinEquiv (r1, r2), rm) := by
      rw [hr_eq]; simp [swapLeftMid]
    let u0 : Fin (d₂ * (e₁ * m)) := finProdFinEquiv (x2, finProdFinEquiv (r1, rm))
    simp only [KL, KR, Matrix.of_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single u0]
    · have hswap_u0 : (swapLeftMid e₁ d₂ m).symm u0 = finProdFinEquiv (finProdFinEquiv (r1, x2), rm) := by
        simp [u0, swapLeftMid]
      have hass_u0 : assocMulEquiv e₁ d₂ m ((swapLeftMid e₁ d₂ m).symm u0) =
          finProdFinEquiv (r1, finProdFinEquiv (x2, rm)) := by
        rw [hswap_u0]; ext; simp [assocMulEquiv, finProdFinEquiv]; ring
      have hass_x : assocMulEquiv d₁ d₂ m x = finProdFinEquiv (x1, finProdFinEquiv (x2, xm)) := by
        rw [hx_eq]; ext; simp [assocMulEquiv, finProdFinEquiv]; ring
      rw [hswap_r, hass_u0, hass_x, hx_eq, hr_eq]
      dsimp only [u0]
      rw [kronMat_finProdFinEquiv hm_pos hm_pos, kronMat_finProdFinEquiv he2_pos hd2_pos,
          kronMat_finProdFinEquiv he1m_pos he1m_pos, kronMat_finProdFinEquiv hd2m_pos hd2m_pos]
      dsimp only
      by_cases hrm : rm = xm
      · rw [hrm]; simp [mul_comm]
      · have hne : finProdFinEquiv (x2, rm) ≠ finProdFinEquiv (x2, xm) := fun h =>
          hrm (congrArg Prod.snd (finProdFinEquiv.injective h))
        simp [Matrix.one_apply, hrm, hne]
    · intro u _ hu
      let pu := finProdFinEquiv.symm u
      have hu_eq : u = finProdFinEquiv (pu.1, pu.2) := (finProdFinEquiv.apply_symm_apply u).symm
      by_cases h2 : pu.2 = finProdFinEquiv (r1, rm)
      · have h1 : pu.1 ≠ x2 := by
          intro h1; apply hu; rw [hu_eq, h1, h2]
        have hswap_u : (swapLeftMid e₁ d₂ m).symm u = finProdFinEquiv (finProdFinEquiv (r1, pu.1), rm) := by
          rw [hu_eq, h2]; simp [swapLeftMid]
        have hass_u : assocMulEquiv e₁ d₂ m ((swapLeftMid e₁ d₂ m).symm u) =
            finProdFinEquiv (r1, finProdFinEquiv (pu.1, rm)) := by
          rw [hswap_u]; ext; simp [assocMulEquiv, finProdFinEquiv]; ring
        have hass_x : assocMulEquiv d₁ d₂ m x = finProdFinEquiv (x1, finProdFinEquiv (x2, xm)) := by
          rw [hx_eq]; ext; simp [assocMulEquiv, finProdFinEquiv]; ring
        rw [hass_u, hass_x, kronMat_finProdFinEquiv hd2m_pos hd2m_pos]
        dsimp only
        have hne : finProdFinEquiv (pu.1, rm) ≠ finProdFinEquiv (x2, xm) := fun h =>
          h1 (congrArg Prod.fst (finProdFinEquiv.injective h))
        simp [Matrix.one_apply, hne]
      · rw [hr_eq, hu_eq, kronMat_finProdFinEquiv he1m_pos he1m_pos]
        dsimp only
        simp [Matrix.one_apply, Ne.symm h2]
    · intro h; exact absurd (Finset.mem_univ u0) h
  -- Now KL * M * KLᴴ = KR * M * KRᴴ gives the result!
  have hLHS : permConj (swapLeftMid e₁ e₂ m)
      (kronMat (kronMat (C.kraus a) (D.kraus b)) (1 : Matrix (Fin m) (Fin m) ℂ) * M *
       (kronMat (kronMat (C.kraus a) (D.kraus b)) (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ) =
      KL * M * KLᴴ := by
    ext r c; simp [permConj, KL, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hRHS : kronMat (D.kraus b) (1 : Matrix (Fin (e₁ * m)) (Fin (e₁ * m)) ℂ) *
      permConj (swapLeftMid e₁ d₂ m)
        (permConj (assocMulEquiv e₁ d₂ m).symm
          (kronMat (C.kraus a) (1 : Matrix (Fin (d₂ * m)) (Fin (d₂ * m)) ℂ) *
            permConj (assocMulEquiv d₁ d₂ m) M *
           (kronMat (C.kraus a) (1 : Matrix (Fin (d₂ * m)) (Fin (d₂ * m)) ℂ))ᴴ)) *
      (kronMat (D.kraus b) (1 : Matrix (Fin (e₁ * m)) (Fin (e₁ * m)) ℂ))ᴴ =
      KR * M * KRᴴ := by
    let A : Matrix (Fin (e₂ * (e₁ * m))) (Fin (d₂ * (e₁ * m))) ℂ :=
      kronMat (D.kraus b) (1 : Matrix (Fin (e₁ * m)) (Fin (e₁ * m)) ℂ)
    let B : Matrix (Fin (d₂ * (e₁ * m))) (Fin ((d₁ * d₂) * m)) ℂ :=
      Matrix.of fun u v =>
        kronMat (C.kraus a) (1 : Matrix (Fin (d₂ * m)) (Fin (d₂ * m)) ℂ)
          (assocMulEquiv e₁ d₂ m ((swapLeftMid e₁ d₂ m).symm u))
          (assocMulEquiv d₁ d₂ m v)
    have hKR_eq : KR = A * B := by ext r x; rfl
    have hmid : permConj (swapLeftMid e₁ d₂ m)
        (permConj (assocMulEquiv e₁ d₂ m).symm
          (kronMat (C.kraus a) (1 : Matrix (Fin (d₂ * m)) (Fin (d₂ * m)) ℂ) *
            permConj (assocMulEquiv d₁ d₂ m) M *
           (kronMat (C.kraus a) (1 : Matrix (Fin (d₂ * m)) (Fin (d₂ * m)) ℂ))ᴴ)) =
        B * M * Bᴴ := by
      ext u v
      simp only [permConj, B, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Equiv.symm_symm]
      rw [← Equiv.sum_comp (assocMulEquiv d₁ d₂ m)]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      rw [← Equiv.sum_comp (assocMulEquiv d₁ d₂ m)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
    rw [hmid, hKR_eq, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]; rfl
  rw [hLHS, hRHS, hK]

/-- Helper: applying `C ⊗ D` on `(d₁ * d₂) * m` factors as `D` first, then `C`. -/
theorem channelLeftExt_tensor_factor_rev {d₁ d₂ e₁ e₂ m : ℕ}
    (C : QuantumChannel d₁ e₁) (D : QuantumChannel d₂ e₂)
    (CD : QuantumChannel (d₁ * d₂) (e₁ * e₂))
    (hCD : ∀ M : Matrix (Fin ((d₁ * d₂) * m)) (Fin ((d₁ * d₂) * m)) ℂ,
      channelLeftExt CD m M =
        ∑ a : Fin C.numKraus, ∑ b : Fin D.numKraus,
          kronMat (kronMat (C.kraus a) (D.kraus b)) (1 : Matrix (Fin m) (Fin m) ℂ) * M *
          (kronMat (kronMat (C.kraus a) (D.kraus b)) (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ)
    (M : Matrix (Fin ((d₁ * d₂) * m)) (Fin ((d₁ * d₂) * m)) ℂ) :
    permConj (assocMulEquiv e₁ e₂ m) (channelLeftExt CD m M) =
      channelLeftExt C (e₂ * m)
        (permConj (assocMulEquiv d₁ e₂ m)
          (permConj (swapLeftMid d₁ e₂ m).symm
            (channelLeftExt D (d₁ * m) (permConj (swapLeftMid d₁ d₂ m) M)))) := by
  rw [hCD, permConj_sum]
  simp_rw [permConj_sum]
  unfold channelLeftExt
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [permConj_sum, permConj_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  let KL : Matrix (Fin (e₁ * (e₂ * m))) (Fin ((d₁ * d₂) * m)) ℂ :=
    Matrix.of fun r x =>
      kronMat (kronMat (C.kraus a) (D.kraus b)) (1 : Matrix (Fin m) (Fin m) ℂ)
        ((assocMulEquiv e₁ e₂ m).symm r) x
  let KR : Matrix (Fin (e₁ * (e₂ * m))) (Fin ((d₁ * d₂) * m)) ℂ :=
    Matrix.of fun r x =>
      (kronMat (C.kraus a) (1 : Matrix (Fin (e₂ * m)) (Fin (e₂ * m)) ℂ) *
        Matrix.of fun u v =>
          kronMat (D.kraus b) (1 : Matrix (Fin (d₁ * m)) (Fin (d₁ * m)) ℂ)
            (swapLeftMid d₁ e₂ m ((assocMulEquiv d₁ e₂ m).symm u))
            (swapLeftMid d₁ d₂ m v)) r x
  have hK : KL = KR := by
    ext r x
    by_cases hm : m = 0
    · subst hm; exact Fin.elim0 (finProdFinEquiv.symm x).2
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    by_cases he2 : e₂ = 0
    · subst he2; exact Fin.elim0 (finProdFinEquiv.symm (finProdFinEquiv.symm r).2).1
    have he2_pos : 0 < e₂ := Nat.pos_of_ne_zero he2
    by_cases hd1 : d₁ = 0
    · subst hd1; exact Fin.elim0 (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1
    have hd1_pos : 0 < d₁ := Nat.pos_of_ne_zero hd1
    have hd2_pos : 0 < d₂ := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2
    have he2m_pos : 0 < e₂ * m := Nat.mul_pos he2_pos hm_pos
    have hd1m_pos : 0 < d₁ * m := Nat.mul_pos hd1_pos hm_pos
    let pr := finProdFinEquiv.symm r
    let r1 : Fin e₁ := pr.1
    let r2 : Fin e₂ := (finProdFinEquiv.symm pr.2).1
    let rm : Fin m := (finProdFinEquiv.symm pr.2).2
    let px := finProdFinEquiv.symm x
    let x1 : Fin d₁ := (finProdFinEquiv.symm px.1).1
    let x2 : Fin d₂ := (finProdFinEquiv.symm px.1).2
    let xm : Fin m := px.2
    have hr_eq : r = finProdFinEquiv (r1, finProdFinEquiv (r2, rm)) := by
      show r = finProdFinEquiv (pr.1, finProdFinEquiv (finProdFinEquiv.symm pr.2))
      rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
    have hx_eq : x = finProdFinEquiv (finProdFinEquiv (x1, x2), xm) := by
      show x = finProdFinEquiv (finProdFinEquiv (finProdFinEquiv.symm px.1), px.2)
      rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
    have hass_r : (assocMulEquiv e₁ e₂ m).symm r = finProdFinEquiv (finProdFinEquiv (r1, r2), rm) := by
      rw [hr_eq]; ext; simp [assocMulEquiv, finProdFinEquiv]; ring
    let u0 : Fin (d₁ * (e₂ * m)) := finProdFinEquiv (x1, finProdFinEquiv (r2, rm))
    simp only [KL, KR, Matrix.of_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single u0]
    · have hass_u0 : (assocMulEquiv d₁ e₂ m).symm u0 = finProdFinEquiv (finProdFinEquiv (x1, r2), rm) := by
        ext; simp [u0, assocMulEquiv, finProdFinEquiv]; ring
      have hswap_u0 : swapLeftMid d₁ e₂ m ((assocMulEquiv d₁ e₂ m).symm u0) =
          finProdFinEquiv (r2, finProdFinEquiv (x1, rm)) := by
        rw [hass_u0]; simp [swapLeftMid]
      have hswap_x : swapLeftMid d₁ d₂ m x = finProdFinEquiv (x2, finProdFinEquiv (x1, xm)) := by
        rw [hx_eq]; simp [swapLeftMid]
      rw [hass_r, hswap_u0, hswap_x, hx_eq, hr_eq]
      dsimp only [u0]
      rw [kronMat_finProdFinEquiv hm_pos hm_pos, kronMat_finProdFinEquiv he2_pos hd2_pos,
          kronMat_finProdFinEquiv he2m_pos he2m_pos, kronMat_finProdFinEquiv hd1m_pos hd1m_pos]
      dsimp only
      by_cases hrm : rm = xm
      · rw [hrm]; simp
      · have hne : finProdFinEquiv (x1, rm) ≠ finProdFinEquiv (x1, xm) := fun h =>
          hrm (congrArg Prod.snd (finProdFinEquiv.injective h))
        simp [Matrix.one_apply, hrm, hne]
    · intro u _ hu
      let pu := finProdFinEquiv.symm u
      have hu_eq : u = finProdFinEquiv (pu.1, pu.2) := (finProdFinEquiv.apply_symm_apply u).symm
      by_cases h2 : pu.2 = finProdFinEquiv (r2, rm)
      · have h1 : pu.1 ≠ x1 := by
          intro h1; apply hu; rw [hu_eq, h1, h2]
        have hass_u : (assocMulEquiv d₁ e₂ m).symm u = finProdFinEquiv (finProdFinEquiv (pu.1, r2), rm) := by
          rw [hu_eq, h2]; ext; simp [assocMulEquiv, finProdFinEquiv]; ring
        have hswap_u : swapLeftMid d₁ e₂ m ((assocMulEquiv d₁ e₂ m).symm u) =
            finProdFinEquiv (r2, finProdFinEquiv (pu.1, rm)) := by
          rw [hass_u]; simp [swapLeftMid]
        have hswap_x : swapLeftMid d₁ d₂ m x = finProdFinEquiv (x2, finProdFinEquiv (x1, xm)) := by
          rw [hx_eq]; simp [swapLeftMid]
        rw [hswap_u, hswap_x, kronMat_finProdFinEquiv hd1m_pos hd1m_pos]
        dsimp only
        have hne : finProdFinEquiv (pu.1, rm) ≠ finProdFinEquiv (x1, xm) := fun h =>
          h1 (congrArg Prod.fst (finProdFinEquiv.injective h))
        simp [Matrix.one_apply, hne]
      · rw [hr_eq, hu_eq, kronMat_finProdFinEquiv he2m_pos he2m_pos]
        dsimp only
        simp [Matrix.one_apply, Ne.symm h2]
    · intro h; exact absurd (Finset.mem_univ u0) h
  have hLHS : permConj (assocMulEquiv e₁ e₂ m)
      (kronMat (kronMat (C.kraus a) (D.kraus b)) (1 : Matrix (Fin m) (Fin m) ℂ) * M *
       (kronMat (kronMat (C.kraus a) (D.kraus b)) (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ) =
      KL * M * KLᴴ := by
    ext r c; simp [permConj, KL, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hRHS : kronMat (C.kraus a) (1 : Matrix (Fin (e₂ * m)) (Fin (e₂ * m)) ℂ) *
      permConj (assocMulEquiv d₁ e₂ m)
        (permConj (swapLeftMid d₁ e₂ m).symm
          (kronMat (D.kraus b) (1 : Matrix (Fin (d₁ * m)) (Fin (d₁ * m)) ℂ) *
            permConj (swapLeftMid d₁ d₂ m) M *
           (kronMat (D.kraus b) (1 : Matrix (Fin (d₁ * m)) (Fin (d₁ * m)) ℂ))ᴴ)) *
      (kronMat (C.kraus a) (1 : Matrix (Fin (e₂ * m)) (Fin (e₂ * m)) ℂ))ᴴ =
      KR * M * KRᴴ := by
    let A : Matrix (Fin (e₁ * (e₂ * m))) (Fin (d₁ * (e₂ * m))) ℂ :=
      kronMat (C.kraus a) (1 : Matrix (Fin (e₂ * m)) (Fin (e₂ * m)) ℂ)
    let B : Matrix (Fin (d₁ * (e₂ * m))) (Fin ((d₁ * d₂) * m)) ℂ :=
      Matrix.of fun u v =>
        kronMat (D.kraus b) (1 : Matrix (Fin (d₁ * m)) (Fin (d₁ * m)) ℂ)
          (swapLeftMid d₁ e₂ m ((assocMulEquiv d₁ e₂ m).symm u))
          (swapLeftMid d₁ d₂ m v)
    have hKR_eq : KR = A * B := by ext r x; rfl
    have hmid : permConj (assocMulEquiv d₁ e₂ m)
        (permConj (swapLeftMid d₁ e₂ m).symm
          (kronMat (D.kraus b) (1 : Matrix (Fin (d₁ * m)) (Fin (d₁ * m)) ℂ) *
            permConj (swapLeftMid d₁ d₂ m) M *
           (kronMat (D.kraus b) (1 : Matrix (Fin (d₁ * m)) (Fin (d₁ * m)) ℂ))ᴴ)) =
        B * M * Bᴴ := by
      ext u v
      simp only [permConj, B, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Equiv.symm_symm]
      rw [← Equiv.sum_comp (swapLeftMid d₁ d₂ m)]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      rw [← Equiv.sum_comp (swapLeftMid d₁ d₂ m)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
    rw [hmid, hKR_eq, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]; rfl
  rw [hLHS, hRHS, hK]

/-- `pauliPowerChannel p (n + 1)` factors as `pauliPowerChannel p n ⊗ pauliQuantumChannel p`. -/
theorem pauliPowerChannel_succ_factor (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (n m : ℕ)
    (M : Matrix (Fin ((2 ^ n * 2) * m)) (Fin ((2 ^ n * 2) * m)) ℂ) :
    channelLeftExt (pauliPowerChannel p hp_nn hp_sum (n + 1)) m M =
      ∑ a : Fin (pauliPowerChannel p hp_nn hp_sum n).numKraus,
      ∑ b : Fin (pauliQuantumChannel p hp_nn hp_sum).numKraus,
        kronMat (kronMat ((pauliPowerChannel p hp_nn hp_sum n).kraus a)
                         ((pauliQuantumChannel p hp_nn hp_sum).kraus b))
                (1 : Matrix (Fin m) (Fin m) ℂ) * M *
        (kronMat (kronMat ((pauliPowerChannel p hp_nn hp_sum n).kraus a)
                          ((pauliQuantumChannel p hp_nn hp_sum).kraus b))
                 (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ := by
  let K : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun i => (pauliQuantumChannel p hp_nn hp_sum).kraus i
  change ∑ idx : Fin (4 ^ (n + 1)),
      kronMat (kronMat (kronPowerMat n (fun j => K (base4Digit (n + 1) idx j.castSucc)))
        (K (base4Digit (n + 1) idx (Fin.last n))))
        (1 : Matrix (Fin m) (Fin m) ℂ) * M *
      (kronMat (kronMat (kronPowerMat n (fun j => K (base4Digit (n + 1) idx j.castSucc)))
        (K (base4Digit (n + 1) idx (Fin.last n))))
        (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ =
    ∑ a : Fin (4 ^ n), ∑ b : Fin 4,
      kronMat (kronMat (kronPowerMat n (fun i => K (base4Digit n a i))) (K b))
        (1 : Matrix (Fin m) (Fin m) ℂ) * M *
      (kronMat (kronMat (kronPowerMat n (fun i => K (base4Digit n a i))) (K b))
        (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ
  let e : (Fin (4 ^ n) × Fin 4) ≃ Fin (4 ^ (n + 1)) :=
    (Equiv.prodCongr (base4Equiv n) (Equiv.refl (Fin 4))).trans
      (({ toFun := fun ⟨f, x⟩ => Fin.snoc f x
          invFun := fun g => ⟨fun i => g i.castSucc, g (Fin.last n)⟩
          left_inv := fun ⟨f, x⟩ => by ext i <;> simp [Fin.snoc]
          right_inv := fun g => by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc] } :
        (Fin n → Fin 4) × Fin 4 ≃ (Fin (n + 1) → Fin 4)).trans (base4Equiv (n + 1)).symm)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : ∀ i : Fin (n + 1), base4Digit (n + 1) (e (a, b)) i =
      Fin.snoc (α := fun _ => Fin 4) (fun j => base4Digit n a j) b i := by
    intro i
    rw [← base4Equiv_eq_base4Digit]
    simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      Equiv.apply_symm_apply, Equiv.coe_fn_mk]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc]
    · simp [Fin.snoc, base4Equiv_eq_base4Digit]
  have hcast : (fun j : Fin n => K (base4Digit (n + 1) (e (a, b)) j.castSucc)) =
      (fun i => K (base4Digit n a i)) :=
    funext fun j => by rw [h1 j.castSucc]; simp [Fin.snoc]
  have hlast : K (base4Digit (n + 1) (e (a, b)) (Fin.last n)) = K b := by
    rw [h1 (Fin.last n)]; simp [Fin.snoc]
  rw [hcast, hlast]

/-- `compPowerChannel p (n + 1)` factors as `compPowerChannel p n ⊗ pauliCompChannel p`. -/
theorem compPowerChannel_succ_factor (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (n m : ℕ)
    (M : Matrix (Fin ((2 ^ n * 2) * m)) (Fin ((2 ^ n * 2) * m)) ℂ) :
    channelLeftExt (compPowerChannel p hp_nn hp_sum (n + 1)) m M =
      ∑ a : Fin (compPowerChannel p hp_nn hp_sum n).numKraus,
      ∑ b : Fin (pauliCompChannel p hp_nn hp_sum).numKraus,
        kronMat (kronMat ((compPowerChannel p hp_nn hp_sum n).kraus a)
                         ((pauliCompChannel p hp_nn hp_sum).kraus b))
                (1 : Matrix (Fin m) (Fin m) ℂ) * M *
        (kronMat (kronMat ((compPowerChannel p hp_nn hp_sum n).kraus a)
                          ((pauliCompChannel p hp_nn hp_sum).kraus b))
                 (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ := by
  let C := compPowerChannel p hp_nn hp_sum n
  let EK : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ := fun i => (pauliCompChannel p hp_nn hp_sum).kraus i
  change ∑ idx : Fin (C.numKraus * 2),
      kronMat (kronMat (C.kraus ⟨idx.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
                       (EK ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩))
        (1 : Matrix (Fin m) (Fin m) ℂ) * M *
      (kronMat (kronMat (C.kraus ⟨idx.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
                        (EK ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩))
        (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ =
    ∑ a : Fin C.numKraus, ∑ b : Fin 2,
      kronMat (kronMat (C.kraus a) (EK b)) (1 : Matrix (Fin m) (Fin m) ℂ) * M *
      (kronMat (kronMat (C.kraus a) (EK b)) (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ
  let e : Fin C.numKraus × Fin 2 ≃ Fin (C.numKraus * 2) := finProdFinEquiv
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hv : (e (a, b)).1 = 2 * a.1 + b.1 := by simp [e, finProdFinEquiv]; ring
  have hdiv : (e (a, b)).1 / 2 = a.1 := by
    rw [hv, Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt b.2, add_zero]
  have hmod : (e (a, b)).1 % 2 = b.1 := by
    rw [hv, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
  have ha : (⟨(e (a, b)).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin C.numKraus) = a := Fin.ext hdiv
  have hb : (⟨(e (a, b)).1 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = b := Fin.ext hmod
  rw [ha, hb]

end

end InfoTheory.PaperProofs.PauliHashingGap
