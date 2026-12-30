import InfoTheory.PaperProofs.PauliHashingGapSupport.FidelityProps
import InfoTheory.PaperProofs.PauliHashingGapSupport.RecoveryBound

/-!
# Proposition 1 Helpers: Non-Vacuity Witness and Unitary-Mixture Entropy Bound

Provides:
- `jungeRecoveryAt_product`: proved non-vacuity witness for `JungeRecoveryAt` on product states
  `ρ = π ⊗ σ` (`σ > 0`, `Tr σ = 1`, `t = 0`).
- `entropy_increase_unitaryMix`: proves `S((1-u) ω + u U ω U) - S(ω) ≤ h(u P(ω, U ω U)^2)`
  from `PartialTraceDPI` and Uhlmann purifications.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Positivity helpers for `maxMixed2` and `kronMat` -/

theorem maxMixed2_posSemidef : maxMixed2.PosSemidef := by
  have h1 : maxMixed2 = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [h1]; exact (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)).posSemidef

theorem kronMat_posDef {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (kronMat A B).PosDef := by
  have hAH := hA.isHermitian
  have hBH := hB.isHermitian
  let UA : Matrix (Fin m) (Fin m) ℂ := hAH.eigenvectorUnitary
  let UB : Matrix (Fin n) (Fin n) ℂ := hBH.eigenvectorUnitary
  have hUA : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hAH.eigenvectorUnitary.2
  have hUB : UBᴴ * UB = 1 := Matrix.mem_unitaryGroup_iff'.mp hBH.eigenvectorUnitary.2
  let W : Matrix (Fin (m * n)) (Fin (m * n)) ℂ := kronMat UA UB
  have hW'W : Wᴴ * W = 1 := by
    dsimp [W]; rw [kronMat_conjTranspose, kronMat_mul, hUA, hUB, kronMat_one]
  have hWW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW'W
  have hA_spec : A = UA * Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) * UAᴴ := by
    simpa [UA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hAH.spectral_theorem
  have hB_spec : B = UB * Matrix.diagonal (fun j => (hBH.eigenvalues j : ℂ)) * UBᴴ := by
    simpa [UB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hBH.spectral_theorem
  by_cases hn0 : n = 0
  · subst hn0; rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext r; exact Fin.elim0 r, fun x hx => absurd (funext fun r => Fin.elim0 r) hx⟩
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  let D : Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
    Matrix.diagonal (fun idx => ((hAH.eigenvalues ⟨idx.1 / n, Nat.div_lt_of_lt_mul (mul_comm m n ▸ idx.2)⟩ *
      hBH.eigenvalues ⟨idx.1 % n, Nat.mod_lt _ hn⟩ : ℝ) : ℂ))
  have hD_pd : D.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro idx
    rw [Complex.lt_def]; exact ⟨mul_pos (hA.eigenvalues_pos _) (hB.eigenvalues_pos _), rfl⟩
  have hK_eq : kronMat A B = W * D * Wᴴ := by
    have hD_eq : kronMat (Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)))
        (Matrix.diagonal (fun j => (hBH.eigenvalues j : ℂ))) = D := by
      ext r c; simp only [kronMat, Matrix.of_apply, D, Matrix.diagonal_apply]
      by_cases hrc : r = c
      · subst hrc; simp [Complex.ofReal_mul]
      · simp only [hrc, ↓reduceIte]
        by_cases hdiv : r.1 / n = c.1 / n
        · have hmod : r.1 % n ≠ c.1 % n := by
            intro hm; apply hrc; ext
            nlinarith [Nat.div_add_mod r.1 n, Nat.div_add_mod c.1 n]
          have hfin : (⟨r.1 % n, Nat.mod_lt _ hn⟩ : Fin n) ≠ ⟨c.1 % n, Nat.mod_lt _ hn⟩ :=
            fun h => hmod (congrArg Fin.val h)
          simp [hfin]
        · have hfin : (⟨r.1 / n, Nat.div_lt_of_lt_mul (mul_comm m n ▸ r.2)⟩ : Fin m) ≠
              ⟨c.1 / n, Nat.div_lt_of_lt_mul (mul_comm m n ▸ c.2)⟩ :=
            fun h => hdiv (congrArg Fin.val h)
          simp [hfin]
    calc kronMat A B
        = kronMat (UA * Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) * UAᴴ)
            (UB * Matrix.diagonal (fun j => (hBH.eigenvalues j : ℂ)) * UBᴴ) := by rw [← hA_spec, ← hB_spec]
      _ = W * kronMat (Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)))
            (Matrix.diagonal (fun j => (hBH.eigenvalues j : ℂ))) * Wᴴ := by
            dsimp [W]; rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul]
      _ = W * D * Wᴴ := by rw [hD_eq]
  rw [hK_eq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD_pd.isHermitian.eq, Matrix.mul_assoc], fun x hx => ?_⟩
  have hWx : Wᴴ.mulVec x ≠ 0 := by
    intro h0; apply hx
    calc x = (W * Wᴴ).mulVec x := by rw [hWW', Matrix.one_mulVec]
      _ = W.mulVec (Wᴴ.mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hD_pd).2 hWx
  have heq : star x ⬝ᵥ (W * D * Wᴴ).mulVec x = star (Wᴴ.mulVec x) ⬝ᵥ D.mulVec (Wᴴ.mulVec x) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    congr 1; funext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  rw [heq]; exact hpos

/-! ### Non-vacuity witness for `JungeRecoveryAt` -/

/-- Non-vacuity witness for `JungeRecoveryAt`: holds unconditionally at `t = 0` for any
product state `ρ = π ⊗ σ` with `σ > 0`, `Tr σ = 1`. -/
theorem jungeRecoveryAt_product {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {m : ℕ} (hm : 0 < m) (σ : DensityMatrix m) (hσ : σ.mat.PosDef) :
    let ρ : DensityMatrix (2 * m) :=
      ⟨kronMat maxMixed2 σ.mat,
       kronMat_posSemidef maxMixed2_posSemidef σ.posSemidef,
       by rw [kronMat_trace, show maxMixed2.trace = 1 by
            simp [maxMixed2, Matrix.trace, Matrix.diag, Fin.sum_univ_two], σ.trace_one, mul_one]⟩
    JungeRecoveryAt q ρ := by
  intro ρ
  refine ⟨0, ?_⟩
  have hpt : partialTraceA ρ.mat = σ.mat := by
    ext j l
    have hdiv : ∀ (a : Fin 2) (x : Fin m),
        (⟨(a.1 * m + x.1) / m, Nat.div_lt_of_lt_mul (by nlinarith [a.2, x.2])⟩ : Fin 2) = a ∧
        (⟨(a.1 * m + x.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = x := fun a x =>
      ⟨Fin.ext (by change (a.1 * m + x.1) / m = a.1; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt x.2, zero_add]),
       Fin.ext (by change (a.1 * m + x.1) % m = x.1; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2])⟩
    simp only [ρ, partialTraceA, kronMat, Matrix.of_apply]
    have hterm : ∀ a : Fin 2, maxMixed2 ⟨(⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ : Fin (2 * m)).1 / m, _⟩
          ⟨(⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ : Fin (2 * m)).1 / m, _⟩ *
        σ.mat ⟨(⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ : Fin (2 * m)).1 % m, _⟩
          ⟨(⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ : Fin (2 * m)).1 % m, _⟩ =
        maxMixed2 a a * σ.mat j l := fun a => by
      dsimp only
      rw [(hdiv a j).1, (hdiv a l).1, (hdiv a j).2, (hdiv a l).2]
    calc ∑ a : Fin 2, maxMixed2 ⟨(⟨a.1 * m + j.1, _⟩ : Fin (2 * m)).1 / m, _⟩
            ⟨(⟨a.1 * m + l.1, _⟩ : Fin (2 * m)).1 / m, _⟩ *
          σ.mat ⟨(⟨a.1 * m + j.1, _⟩ : Fin (2 * m)).1 % m, _⟩
            ⟨(⟨a.1 * m + l.1, _⟩ : Fin (2 * m)).1 % m, _⟩
        = ∑ a : Fin 2, maxMixed2 a a * σ.mat j l := Finset.sum_congr rfl fun a _ => hterm a
      _ = (∑ a : Fin 2, maxMixed2 a a) * σ.mat j l := (Finset.sum_mul _ _ _).symm
      _ = σ.mat j l := by
          have htr : ∑ a : Fin 2, maxMixed2 a a = 1 := by simp [maxMixed2]
          rw [htr, one_mul]
  have hρ_pd : ρ.mat.PosDef := by
    have hmax_pd : maxMixed2.PosDef := by
      have h1 : maxMixed2 = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
      rw [h1]; exact Matrix.PosDef.one.smul (by norm_num)
    exact kronMat_posDef hmax_pd hσ
  have hD_id : relEntropyNat ρ.mat (kronMat maxMixed2 (partialTraceA ρ.mat)) = 0 := by
    rw [hpt]; exact relEntropyNat_self hρ_pd
  have hE_eq : pauliEExt (bb84Law q) m ρ.mat =
      kronMat (Matrix.diagonal (fun i : Fin 4 => (bb84Law q i : ℂ))) σ.mat := by
    ext r c
    have hm_pos : 0 < m := hm
    let i : Fin 4 := ⟨r.1 / m, Nat.div_lt_of_lt_mul (by have := r.2; omega)⟩
    let j : Fin 4 := ⟨c.1 / m, Nat.div_lt_of_lt_mul (by have := c.2; omega)⟩
    let a : Fin m := ⟨r.1 % m, Nat.mod_lt _ hm_pos⟩
    let b : Fin m := ⟨c.1 % m, Nat.mod_lt _ hm_pos⟩
    have hdm : ∀ (u : Fin 2) (x : ℕ), x < m → (u.1 * m + x) / m = u.1 ∧ (u.1 * m + x) % m = x := fun u x hx =>
      ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hx, zero_add],
       by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]⟩
    simp only [pauliEExt, ρ, kronMat, Matrix.of_apply, Matrix.diagonal_apply,
      (hdm _ _ (Nat.mod_lt r.1 hm_pos)).1, (hdm _ _ (Nat.mod_lt r.1 hm_pos)).2,
      (hdm _ _ (Nat.mod_lt c.1 hm_pos)).1, (hdm _ _ (Nat.mod_lt c.1 hm_pos)).2, Fin.eta]
    have hsum : ∑ u : Fin 2, ∑ v : Fin 2, (pauliMat j * pauliMat i) u v * (maxMixed2 v u * σ.mat a b) =
        ((1 / 2 : ℝ) : ℂ) * (pauliMat j * pauliMat i).trace * σ.mat a b := by
      have h1 : ∀ u v : Fin 2, (pauliMat j * pauliMat i) u v * (maxMixed2 v u * σ.mat a b) =
          if u = v then ((1 / 2 : ℝ) : ℂ) * (pauliMat j * pauliMat i) u u * σ.mat a b else 0 := by
        intro u v; by_cases huv : u = v
        · subst huv; simp [maxMixed2]; ring
        · simp [maxMixed2, huv, Ne.symm huv]
      simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum]
      rfl
    change ((Real.sqrt (bb84Law q i * bb84Law q j) : ℝ) : ℂ) *
        (∑ u : Fin 2, ∑ v : Fin 2, (pauliMat j * pauliMat i) u v * (maxMixed2 v u * σ.mat a b)) =
        (if i = j then (bb84Law q i : ℂ) else 0) * σ.mat a b
    rw [hsum, pauliMat_trace_mul]
    by_cases hij : i = j
    · rw [hij, if_pos rfl, if_pos rfl, Real.sqrt_mul_self (bb84Law_nonneg hq0.le (by linarith) j)]
      push_cast; ring
    · simp [hij, Ne.symm hij]
  have hE_pd : (kronMat (Matrix.diagonal (fun i : Fin 4 => (bb84Law q i : ℂ))) σ.mat).PosDef := by
    have hd : (Matrix.diagonal (fun i : Fin 4 => (bb84Law q i : ℂ))).PosDef := by
      rw [Matrix.posDef_diagonal_iff]; intro i
      rw [Complex.lt_def]; exact ⟨bb84Law_pos hq0 (by linarith) i, rfl⟩
    exact kronMat_posDef hd hσ
  have hD_E : relEntropyNat (pauliEExt (bb84Law q) m ρ.mat)
      (kronMat (Matrix.diagonal (fun i => (bb84Law q i : ℂ))) (partialTraceA ρ.mat)) = 0 := by
    rw [hpt, hE_eq]; exact relEntropyNat_self hE_pd
  have hB_eq : pauliBExt (rotatedPetzBB84Law q 0) m ρ.mat = ρ.mat := by
    have hsum : ∑ i : Fin 4, rotatedPetzBB84Law q 0 i = 1 := bb84Law_sum _
    have h1 := pauliBExt_sub_target_eq hsum ρ.mat
    have hmode0 : ∀ k : Fin 3, pauliModeBlock ρ.mat k.succ = 0 := by
      intro k
      unfold pauliModeBlock; dsimp [ρ]
      rw [kronMat_mul, Matrix.one_mul]
      ext j l
      have hdm : ∀ (u : Fin 2) (x : Fin m), (u.1 * m + x.1) / m = u.1 ∧ (u.1 * m + x.1) % m = x.1 := fun u x =>
        ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt x.2, zero_add],
         by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2]⟩
      simp only [partialTraceA, kronMat, Matrix.of_apply, Matrix.zero_apply, (hdm _ _).1, (hdm _ _).2, Fin.eta]
      rw [← Finset.sum_mul]
      have htr0 : ∑ a : Fin 2, (pauliMat k.succ * maxMixed2) a a = 0 := by
        fin_cases k <;> simp [pauliMat, pauliX, pauliY, pauliZ, maxMixed2, Fin.sum_univ_two, Matrix.mul_apply]
      rw [htr0, zero_mul]
    simp only [hmode0] at h1
    have hzero : pauliBExt (rotatedPetzBB84Law q 0) m ρ.mat - kronMat maxMixed2 (partialTraceA ρ.mat) = 0 := by
      rw [h1]
      have hkz : ∀ k : Fin 3, kronMat (pauliMat k.succ) (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
        intro k; ext r c; simp [kronMat]
      simp [hkz]
    rw [sub_eq_zero] at hzero
    rwa [hpt] at hzero
  have hF1 : rootFidelity ρ.mat ρ.mat = 1 := by
    apply le_antisymm (rootFidelity_bounds ρ ρ).2
    have hcontr : (1 - (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ * 1).PosSemidef := by
      simp [Matrix.PosSemidef.zero]
    have hle := norm_trace_le_rootFidelity ρ.posSemidef ρ.posSemidef hcontr
    rw [Matrix.one_mul, matSqrt_mul_self ρ.posSemidef, ρ.trace_one, norm_one] at hle
    exact hle
  rw [hD_id, hD_E, hB_eq, hF1, Real.log_one]; norm_num

/-! ### Entropy increase under unitary flip mixture (Appendix A, line 430) -/

/-- Block-diagonal Holevo relative entropy identity for a binary mixture. -/
private theorem holevo_block_relEntropy {u : ℝ} (hu_pos : 0 < u) (hu1 : u ≤ 1 / 2)
    {k : ℕ} (hk : 0 < k) (A B : Matrix (Fin k) (Fin k) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAtr : A.trace = 1) (hBtr : B.trace = 1) :
    let M := ((1 - u : ℝ) : ℂ) • A + (u : ℂ) • B
    let Φ := kronMat (Matrix.diagonal ![((1 - u : ℝ) : ℂ), 0]) A +
             kronMat (Matrix.diagonal ![0, (u : ℂ)]) B
    let Ψ := kronMat (Matrix.diagonal ![((1 - u : ℝ) : ℂ), (u : ℂ)]) M
    relEntropyNat Φ Ψ = vnEntropyNat M - (1 - u) * vnEntropyNat A - u * vnEntropyNat B := by
  intro M Φ Ψ
  have hu0 : 0 ≤ u := hu_pos.le
  have h1u_pos : 0 < 1 - u := by linarith
  have h1uC : (0 : ℂ) ≤ ((1 - u : ℝ) : ℂ) := by rw [Complex.le_def]; exact ⟨h1u_pos.le, rfl⟩
  have huC_nn : (0 : ℂ) ≤ (u : ℂ) := by rw [Complex.le_def]; exact ⟨hu0, rfl⟩
  have hM_psd : M.PosSemidef := (hA.smul h1uC).add (hB.smul huC_nn)
  have hM_tr : M.trace = 1 := by
    dsimp [M]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hAtr, hBtr]; simp
  have hΦ_psd : Φ.PosSemidef :=
    (kronMat_posSemidef (by rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;>
      (rw [Complex.le_def]; exact ⟨by simp [h1u_pos.le], rfl⟩)) hA).add
    (kronMat_posSemidef (by rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;>
      (rw [Complex.le_def]; exact ⟨by simp [hu0], rfl⟩)) hB)
  have hptA : partialTraceA Φ = M := by
    ext r c
    have hdm : ∀ (a : Fin 2) (x : Fin k), (a.1 * k + x.1) / k = a.1 ∧ (a.1 * k + x.1) % k = x.1 := fun a x =>
      ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt x.2, zero_add],
       by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2]⟩
    simp [partialTraceA, Φ, M, kronMat, Fin.sum_univ_two, (hdm _ _).1, (hdm _ _).2]
  have hprod := relEntropyNat_product_target (by norm_num : (0 : ℕ) < 2) hk hΦ_psd
    ![1 - u, u] (fun i => by fin_cases i <;> simp [h1u_pos.le, hu0])
    (fun _ : Fin k => (1 : ℝ)) (fun _ => by norm_num)
    (fun i _ h => by
      rcases h with h1 | h2
      · fin_cases i
        · dsimp at h1; linarith
        · dsimp at h1; linarith
      · norm_num at h2)
  dsimp only at hprod
  rw [hptA] at hprod
  have h1_diag : kronMat (Matrix.diagonal (fun i : Fin 2 => ((![1 - u, u] i : ℝ) : ℂ)))
      (Matrix.diagonal (fun _ : Fin k => ((1 : ℝ) : ℂ))) =
      Matrix.diagonal (fun idx : Fin (2 * k) => ((![1 - u, u] ⟨idx.1 / k, Nat.div_lt_of_lt_mul (by have := idx.2; omega)⟩ : ℝ) : ℂ)) := by
    ext r c; simp only [kronMat, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp only [hrc, ↓reduceIte]
      by_cases hdiv : r.1 / k = c.1 / k
      · have hmod : r.1 % k ≠ c.1 % k := by
          intro hm; apply hrc; ext
          nlinarith [Nat.div_add_mod r.1 k, Nat.div_add_mod c.1 k]
        have hfin : (⟨r.1 % k, Nat.mod_lt _ hk⟩ : Fin k) ≠ ⟨c.1 % k, Nat.mod_lt _ hk⟩ :=
          fun h => hmod (congrArg Fin.val h)
        simp [hfin]
      · have hfin : (⟨r.1 / k, Nat.div_lt_of_lt_mul (by have := r.2; omega)⟩ : Fin 2) ≠
            ⟨c.1 / k, Nat.div_lt_of_lt_mul (by have := c.2; omega)⟩ :=
          fun h => hdiv (congrArg Fin.val h)
        simp [hfin]
  have hLHS : relEntropyNat Φ
      (kronMat (Matrix.diagonal (fun i : Fin 2 => ((![1 - u, u] i : ℝ) : ℂ)))
               (Matrix.diagonal (fun _ : Fin k => ((1 : ℝ) : ℂ)))) =
      -vnEntropyNat Φ + binEntNat u := by
    rw [h1_diag, relEntropyNat_diag_general]
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := k)), Fintype.sum_prod_type, Fin.sum_univ_two]
    have hdm : ∀ (a : Fin 2) (x : Fin k), (finProdFinEquiv (a, x)).1 / k = a.1 ∧ (finProdFinEquiv (a, x)).1 % k = x.1 := fun a x => by
      have hval : (finProdFinEquiv (a, x)).1 = a.1 * k + x.1 := by simp [finProdFinEquiv]; ring
      rw [hval]
      exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt x.2, zero_add],
             by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2]⟩
    have h0 : ∑ x : Fin k, (Φ (finProdFinEquiv ((0 : Fin 2), x)) (finProdFinEquiv ((0 : Fin 2), x))).re *
        Real.log (![1 - u, u] ⟨(finProdFinEquiv ((0 : Fin 2), x)).1 / k, Nat.div_lt_of_lt_mul (by have := (finProdFinEquiv ((0 : Fin 2), x)).2; nlinarith)⟩) =
        (1 - u) * Real.log (1 - u) := by
      have hterm : ∀ x : Fin k, (Φ (finProdFinEquiv ((0 : Fin 2), x)) (finProdFinEquiv ((0 : Fin 2), x))).re = (1 - u) * (A x x).re := fun x => by
        simp only [Φ, Matrix.add_apply, kronMat, Matrix.of_apply, Complex.add_re]
        have h1' : (⟨(finProdFinEquiv ((0 : Fin 2), x)).1 / k, Nat.div_lt_of_lt_mul (by have := (finProdFinEquiv ((0 : Fin 2), x)).2; nlinarith)⟩ : Fin 2) = 0 :=
          Fin.ext (hdm 0 x).1
        have h2' : (⟨(finProdFinEquiv ((0 : Fin 2), x)).1 % k, Nat.mod_lt _ hk⟩ : Fin k) = x :=
          Fin.ext (hdm 0 x).2
        rw [h1', h2']; simp
      have hfin : ∀ x : Fin k, (⟨(finProdFinEquiv ((0 : Fin 2), x)).1 / k, Nat.div_lt_of_lt_mul (by have := (finProdFinEquiv ((0 : Fin 2), x)).2; nlinarith)⟩ : Fin 2) = 0 :=
        fun x => Fin.ext (hdm 0 x).1
      simp_rw [hterm, hfin]
      have htrA : ∑ x : Fin k, (A x x).re = 1 := by
        have := congrArg Complex.re hAtr; simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
      calc ∑ x : Fin k, (1 - u) * (A x x).re * Real.log (1 - u)
          = (1 - u) * Real.log (1 - u) * ∑ x : Fin k, (A x x).re := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = _ := by rw [htrA, mul_one]
    have h1 : ∑ x : Fin k, (Φ (finProdFinEquiv ((1 : Fin 2), x)) (finProdFinEquiv ((1 : Fin 2), x))).re *
        Real.log (![1 - u, u] ⟨(finProdFinEquiv ((1 : Fin 2), x)).1 / k, Nat.div_lt_of_lt_mul (by have := (finProdFinEquiv ((1 : Fin 2), x)).2; nlinarith)⟩) =
        u * Real.log u := by
      have hterm : ∀ x : Fin k, (Φ (finProdFinEquiv ((1 : Fin 2), x)) (finProdFinEquiv ((1 : Fin 2), x))).re = u * (B x x).re := fun x => by
        simp only [Φ, Matrix.add_apply, kronMat, Matrix.of_apply, Complex.add_re]
        have h1' : (⟨(finProdFinEquiv ((1 : Fin 2), x)).1 / k, Nat.div_lt_of_lt_mul (by have := (finProdFinEquiv ((1 : Fin 2), x)).2; nlinarith)⟩ : Fin 2) = 1 :=
          Fin.ext (hdm 1 x).1
        have h2' : (⟨(finProdFinEquiv ((1 : Fin 2), x)).1 % k, Nat.mod_lt _ hk⟩ : Fin k) = x :=
          Fin.ext (hdm 1 x).2
        rw [h1', h2']; simp
      have hfin : ∀ x : Fin k, (⟨(finProdFinEquiv ((1 : Fin 2), x)).1 / k, Nat.div_lt_of_lt_mul (by have := (finProdFinEquiv ((1 : Fin 2), x)).2; nlinarith)⟩ : Fin 2) = 1 :=
        fun x => Fin.ext (hdm 1 x).1
      simp_rw [hterm, hfin]
      have htrB : ∑ x : Fin k, (B x x).re = 1 := by
        have := congrArg Complex.re hBtr; simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
      calc ∑ x : Fin k, u * (B x x).re * Real.log u
          = u * Real.log u * ∑ x : Fin k, (B x x).re := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = _ := by rw [htrB, mul_one]
    rw [h0, h1]; unfold binEntNat; ring
  have hRHS2 : relEntropyNat M (Matrix.diagonal (fun _ : Fin k => ((1 : ℝ) : ℂ))) = -vnEntropyNat M := by
    rw [relEntropyNat_diag_general]; simp
  -- Compute vnEntropyNat Φ = binEntNat u + (1 - u) * vnEntropyNat A + u * vnEntropyNat B
  -- by diagonalizing A and B simultaneously in the two blocks!
  have hSΦ : vnEntropyNat Φ = binEntNat u + (1 - u) * vnEntropyNat A + u * vnEntropyNat B := by
    have hAH := hA.isHermitian
    have hBH := hB.isHermitian
    let UA : Matrix (Fin k) (Fin k) ℂ := hAH.eigenvectorUnitary
    let UB : Matrix (Fin k) (Fin k) ℂ := hBH.eigenvectorUnitary
    have hUA' : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hAH.eigenvectorUnitary.2
    have hUB' : UBᴴ * UB = 1 := Matrix.mem_unitaryGroup_iff'.mp hBH.eigenvectorUnitary.2
    let Wblk : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ :=
      kronMat (Matrix.diagonal ![1, 0]) UA + kronMat (Matrix.diagonal ![0, 1]) UB
    have hW'W : Wblkᴴ * Wblk = 1 := by
      have h1 : (Matrix.diagonal (![1, 0] : Fin 2 → ℂ))ᴴ = Matrix.diagonal ![1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have h2 : (Matrix.diagonal (![0, 1] : Fin 2 → ℂ))ᴴ = Matrix.diagonal ![0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      dsimp [Wblk]
      rw [Matrix.conjTranspose_add, kronMat_conjTranspose, kronMat_conjTranspose, h1, h2,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, kronMat_mul, kronMat_mul, kronMat_mul, kronMat_mul,
        hUA', hUB']
      have h01 : Matrix.diagonal (![1, 0] : Fin 2 → ℂ) * Matrix.diagonal ![0, 1] = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h10 : Matrix.diagonal (![0, 1] : Fin 2 → ℂ) * Matrix.diagonal ![1, 0] = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h00 : Matrix.diagonal (![1, 0] : Fin 2 → ℂ) * Matrix.diagonal ![1, 0] = Matrix.diagonal ![1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h11 : Matrix.diagonal (![0, 1] : Fin 2 → ℂ) * Matrix.diagonal ![0, 1] = Matrix.diagonal ![0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h01, h10, h00, h11]
      ext r c; by_cases hrc : r = c
      · subst hrc; simp [kronMat]; generalize (⟨r.1 / k, Nat.div_lt_of_lt_mul (by have := r.2; omega)⟩ : Fin 2) = q; fin_cases q <;> simp
      · simp only [Matrix.add_apply, kronMat, Matrix.of_apply, Matrix.zero_apply, zero_mul, add_zero, zero_add,
          Matrix.one_apply_ne hrc]
        by_cases hdiv : r.1 / k = c.1 / k
        · have hmod : r.1 % k ≠ c.1 % k := by
            intro hm; apply hrc; ext
            nlinarith [Nat.div_add_mod r.1 k, Nat.div_add_mod c.1 k]
          have hfin : (⟨r.1 % k, Nat.mod_lt _ hk⟩ : Fin k) ≠ ⟨c.1 % k, Nat.mod_lt _ hk⟩ :=
            fun h => hmod (congrArg Fin.val h)
          simp [Matrix.one_apply_ne hfin]
        · have hfin : (⟨r.1 / k, Nat.div_lt_of_lt_mul (by have := r.2; omega)⟩ : Fin 2) ≠
              ⟨c.1 / k, Nat.div_lt_of_lt_mul (by have := c.2; omega)⟩ :=
            fun h => hdiv (congrArg Fin.val h)
          simp [Matrix.diagonal_apply_ne _ hfin]
    let lam : Fin (2 * k) → ℝ := fun idx =>
      if idx.1 / k = 0 then (1 - u) * hAH.eigenvalues ⟨idx.1 % k, Nat.mod_lt _ hk⟩
      else u * hBH.eigenvalues ⟨idx.1 % k, Nat.mod_lt _ hk⟩
    have hlam_nn : ∀ idx, 0 ≤ lam idx := fun idx => by
      dsimp [lam]; split_ifs
      · exact mul_nonneg h1u_pos.le (hA.eigenvalues_nonneg _)
      · exact mul_nonneg hu0 (hB.eigenvalues_nonneg _)
    have hdiag_eq : Wblkᴴ * Φ * Wblk = Matrix.diagonal (fun idx => (lam idx : ℂ)) := by
      have hA_diag : UAᴴ * A * UA = Matrix.diagonal (fun j => (hAH.eigenvalues j : ℂ)) := by
        have hspec : A = UA * Matrix.diagonal (fun j => (hAH.eigenvalues j : ℂ)) * UAᴴ := by
          simpa [UA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
            RCLike.ofReal_eq_complex_ofReal] using hAH.spectral_theorem
        calc UAᴴ * A * UA = (UAᴴ * UA) * Matrix.diagonal (fun j => (hAH.eigenvalues j : ℂ)) * (UAᴴ * UA) := by
              conv_lhs => rw [hspec]
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUA']; simp
      have hB_diag : UBᴴ * B * UB = Matrix.diagonal (fun j => (hBH.eigenvalues j : ℂ)) := by
        have hspec : B = UB * Matrix.diagonal (fun j => (hBH.eigenvalues j : ℂ)) * UBᴴ := by
          simpa [UB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
            RCLike.ofReal_eq_complex_ofReal] using hBH.spectral_theorem
        calc UBᴴ * B * UB = (UBᴴ * UB) * Matrix.diagonal (fun j => (hBH.eigenvalues j : ℂ)) * (UBᴴ * UB) := by
              conv_lhs => rw [hspec]
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUB']; simp
      -- Block multiplication yields kronMat (diag(1-u, 0)) (diag λA) + kronMat (diag(0, u)) (diag λB)
      have h1 : (Matrix.diagonal (![1, 0] : Fin 2 → ℂ))ᴴ = Matrix.diagonal ![1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have h2 : (Matrix.diagonal (![0, 1] : Fin 2 → ℂ))ᴴ = Matrix.diagonal ![0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hblk : Wblkᴴ * Φ * Wblk =
          kronMat (Matrix.diagonal ![((1 - u : ℝ) : ℂ), 0]) (Matrix.diagonal (fun j => (hAH.eigenvalues j : ℂ))) +
          kronMat (Matrix.diagonal ![0, (u : ℂ)]) (Matrix.diagonal (fun j => (hBH.eigenvalues j : ℂ))) := by
        dsimp [Wblk, Φ]
        rw [Matrix.conjTranspose_add, kronMat_conjTranspose, kronMat_conjTranspose, h1, h2]
        simp only [Matrix.add_mul, Matrix.mul_add, kronMat_mul]
        have hzero : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (N : Matrix (Fin k) (Fin k) ℂ),
            M = 0 → kronMat M N = 0 := by intro M N hM; subst hM; ext r c; simp [kronMat]
        have hz1 : Matrix.diagonal (![1, 0] : Fin 2 → ℂ) * Matrix.diagonal ![0, (u : ℂ)] = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hz2 : Matrix.diagonal (![0, 1] : Fin 2 → ℂ) * Matrix.diagonal ![((1 - u : ℝ) : ℂ), 0] = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hz3 : Matrix.diagonal ![((1 - u : ℝ) : ℂ), 0] * Matrix.diagonal ![0, 1] = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hz4 : Matrix.diagonal ![0, (u : ℂ)] * Matrix.diagonal ![1, 0] = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hp1 : Matrix.diagonal (![1, 0] : Fin 2 → ℂ) * Matrix.diagonal ![((1 - u : ℝ) : ℂ), 0] *
            Matrix.diagonal ![1, 0] = Matrix.diagonal ![((1 - u : ℝ) : ℂ), 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hp2 : Matrix.diagonal (![0, 1] : Fin 2 → ℂ) * Matrix.diagonal ![0, (u : ℂ)] *
            Matrix.diagonal ![0, 1] = Matrix.diagonal ![0, (u : ℂ)] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        have h10 : Matrix.diagonal (![1, 0] : Fin 2 → ℂ) * Matrix.diagonal ![((1 - u : ℝ) : ℂ), 0] *
            Matrix.diagonal ![0, 1] = 0 := by rw [Matrix.mul_assoc, hz3, Matrix.mul_zero]
        have h01 : Matrix.diagonal (![0, 1] : Fin 2 → ℂ) * Matrix.diagonal ![0, (u : ℂ)] *
            Matrix.diagonal ![1, 0] = 0 := by rw [Matrix.mul_assoc, hz4, Matrix.mul_zero]
        simp only [hz1, hz2, Matrix.zero_mul, h10, h01, hp1, hp2, hzero _ _ rfl, add_zero, zero_add,
          hA_diag, hB_diag]
      rw [hblk]; ext r c
      by_cases hrc : r = c
      · subst hrc; simp only [Matrix.add_apply, kronMat, Matrix.of_apply, Matrix.diagonal_apply_eq, lam]
        have hlt : r.1 / k < 2 := Nat.div_lt_of_lt_mul (by have := r.2; nlinarith)
        have hcases : r.1 / k = 0 ∨ r.1 / k = 1 := by generalize r.1 / k = q at hlt; omega
        rcases hcases with h0 | h1'
        · simp [h0]
        · simp [h1']
      · simp only [Matrix.add_apply, kronMat, Matrix.of_apply, Matrix.diagonal_apply_ne _ hrc]
        by_cases hdiv : r.1 / k = c.1 / k
        · have hmod : r.1 % k ≠ c.1 % k := by
            intro hm; apply hrc; ext
            nlinarith [Nat.div_add_mod r.1 k, Nat.div_add_mod c.1 k]
          have hfin : (⟨r.1 % k, Nat.mod_lt _ hk⟩ : Fin k) ≠ ⟨c.1 % k, Nat.mod_lt _ hk⟩ :=
            fun h => hmod (congrArg Fin.val h)
          simp [Matrix.diagonal_apply_ne _ hfin]
        · have hfin : (⟨r.1 / k, Nat.div_lt_of_lt_mul (by have := r.2; omega)⟩ : Fin 2) ≠
              ⟨c.1 / k, Nat.div_lt_of_lt_mul (by have := c.2; omega)⟩ :=
            fun h => hdiv (congrArg Fin.val h)
          simp [Matrix.diagonal_apply_ne _ hfin]
    have htrA : ∑ j : Fin k, hAH.eigenvalues j = 1 := by
      have h1 := congrArg Complex.re hAH.trace_eq_sum_eigenvalues
      rw [hAtr, Complex.one_re, Complex.re_sum] at h1; simpa using h1.symm
    have htrB : ∑ j : Fin k, hBH.eigenvalues j = 1 := by
      have h1 := congrArg Complex.re hBH.trace_eq_sum_eigenvalues
      rw [hBtr, Complex.one_re, Complex.re_sum] at h1; simpa using h1.symm
    have hdm : ∀ (a : Fin 2) (x : Fin k), (finProdFinEquiv (a, x)).1 / k = a.1 ∧ (finProdFinEquiv (a, x)).1 % k = x.1 := fun a x => by
      have hval : (finProdFinEquiv (a, x)).1 = a.1 * k + x.1 := by simp [finProdFinEquiv]; ring
      rw [hval]
      exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt x.2, zero_add],
             by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2]⟩
    have hlam_sum : ∑ idx : Fin (2 * k), lam idx = 1 := by
      rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := k)), Fintype.sum_prod_type, Fin.sum_univ_two]
      have h0' : ∀ x : Fin k, lam (finProdFinEquiv (0, x)) = (1 - u) * hAH.eigenvalues x := fun x => by
        have hmod : (⟨(finProdFinEquiv (0, x)).1 % k, Nat.mod_lt _ hk⟩ : Fin k) = x := Fin.ext (hdm 0 x).2
        simp only [lam, (hdm 0 x).1, Fin.val_zero, ↓reduceIte, hmod]
      have h1' : ∀ x : Fin k, lam (finProdFinEquiv (1, x)) = u * hBH.eigenvalues x := fun x => by
        have hmod : (⟨(finProdFinEquiv (1, x)).1 % k, Nat.mod_lt _ hk⟩ : Fin k) = x := Fin.ext (hdm 1 x).2
        simp only [lam, (hdm 1 x).1, Fin.val_one, one_ne_zero, ↓reduceIte, hmod]
      simp_rw [h0', h1', ← Finset.mul_sum, htrA, htrB]; ring
    have hSΦ_eq : vnEntropyNat Φ = shannonEntNat lam := by
      have hW_conj : vnEntropyNat (Wblkᴴ * Φ * Wblk) = vnEntropyNat Φ := by
        have hW' : (Wblkᴴ)ᴴ * Wblkᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hW'W
        unfold vnEntropyNat
        have h1 := matEntropy_unitary_conj Wblkᴴ hW' Φ
        rw [Matrix.conjTranspose_conjTranspose] at h1
        rw [h1]
      rw [← hW_conj, hdiag_eq]
      exact vnEntropyNat_diag lam hlam_nn hlam_sum
    have hSA_eq : vnEntropyNat A = shannonEntNat hAH.eigenvalues := by
      have hspec : A = UA * Matrix.diagonal (fun j => (hAH.eigenvalues j : ℂ)) * UAᴴ := by
        simpa [UA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
          RCLike.ofReal_eq_complex_ofReal] using hAH.spectral_theorem
      conv_lhs => rw [hspec]
      unfold vnEntropyNat; rw [matEntropy_unitary_conj UA hUA']
      exact vnEntropyNat_diag hAH.eigenvalues hA.eigenvalues_nonneg htrA
    have hSB_eq : vnEntropyNat B = shannonEntNat hBH.eigenvalues := by
      have hspec : B = UB * Matrix.diagonal (fun j => (hBH.eigenvalues j : ℂ)) * UBᴴ := by
        simpa [UB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
          RCLike.ofReal_eq_complex_ofReal] using hBH.spectral_theorem
      conv_lhs => rw [hspec]
      unfold vnEntropyNat; rw [matEntropy_unitary_conj UB hUB']
      exact vnEntropyNat_diag hBH.eigenvalues hB.eigenvalues_nonneg htrB
    rw [hSΦ_eq, hSA_eq, hSB_eq]
    unfold shannonEntNat binEntNat
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := k)), Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : ∑ x : Fin k, -(lam (finProdFinEquiv (0, x)) * Real.log (lam (finProdFinEquiv (0, x)))) =
        -((1 - u) * Real.log (1 - u)) + (1 - u) * ∑ x : Fin k, -(hAH.eigenvalues x * Real.log (hAH.eigenvalues x)) := by
      have hterm : ∀ x : Fin k,
          -(lam (finProdFinEquiv (0, x)) * Real.log (lam (finProdFinEquiv (0, x)))) =
          -((1 - u) * Real.log (1 - u)) * hAH.eigenvalues x +
          (1 - u) * -(hAH.eigenvalues x * Real.log (hAH.eigenvalues x)) := by
        intro x
        have hl : lam (finProdFinEquiv (0, x)) = (1 - u) * hAH.eigenvalues x := by
          have hmod : (⟨(finProdFinEquiv (0, x)).1 % k, Nat.mod_lt _ hk⟩ : Fin k) = x := Fin.ext (hdm 0 x).2
          simp only [lam, (hdm 0 x).1, Fin.val_zero, ↓reduceIte, hmod]
        rw [hl]
        by_cases h0' : hAH.eigenvalues x = 0
        · simp [h0']
        · have hp : 0 < hAH.eigenvalues x := lt_of_le_of_ne (hA.eigenvalues_nonneg x) (Ne.symm h0')
          rw [Real.log_mul h1u_pos.ne' hp.ne']; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, htrA, mul_one]
    have h1 : ∑ x : Fin k, -(lam (finProdFinEquiv (1, x)) * Real.log (lam (finProdFinEquiv (1, x)))) =
        -(u * Real.log u) + u * ∑ x : Fin k, -(hBH.eigenvalues x * Real.log (hBH.eigenvalues x)) := by
      have hterm : ∀ x : Fin k,
          -(lam (finProdFinEquiv (1, x)) * Real.log (lam (finProdFinEquiv (1, x)))) =
          -(u * Real.log u) * hBH.eigenvalues x +
          u * -(hBH.eigenvalues x * Real.log (hBH.eigenvalues x)) := by
        intro x
        have hl : lam (finProdFinEquiv (1, x)) = u * hBH.eigenvalues x := by
          have hmod : (⟨(finProdFinEquiv (1, x)).1 % k, Nat.mod_lt _ hk⟩ : Fin k) = x := Fin.ext (hdm 1 x).2
          simp only [lam, (hdm 1 x).1, Fin.val_one, one_ne_zero, ↓reduceIte, hmod]
        rw [hl]
        by_cases h0' : hBH.eigenvalues x = 0
        · simp [h0']
        · have hp : 0 < hBH.eigenvalues x := lt_of_le_of_ne (hB.eigenvalues_nonneg x) (Ne.symm h0')
          rw [Real.log_mul hu_pos.ne' hp.ne']; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, htrB, mul_one]
    rw [h0, h1]; ring
  -- Combine hprod, hLHS, hRHS2, hSΦ!
  have hΨ_eq : Ψ = kronMat (Matrix.diagonal (fun i : Fin 2 => ((![1 - u, u] i : ℝ) : ℂ))) M := by
    dsimp [Ψ]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hΨ_eq]; linarith

/-- Entropy of a rank-2 mixture of two unit vectors with real inner product `F` is at most
`binEntNat (u * P^2)` where `P^2 = 1 - F^2`. -/
private theorem rank2_mix_entropy_le {k : ℕ} {u F P : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (hF : 0 ≤ F ∧ F ≤ 1) (hP_sq : P ^ 2 = 1 - F ^ 2)
    (φ₀ φ₁ : Fin k → ℂ)
    (hρ₀_tr : (Matrix.of fun r c => φ₀ r * star (φ₀ c)).trace = 1)
    (hρ₁_tr : (Matrix.of fun r c => φ₁ r * star (φ₁ c)).trace = 1)
    (hφ01 : ∑ idx : Fin k, (starRingEnd ℂ) (φ₀ idx) * φ₁ idx = (F : ℂ)) :
    let ρ₀ : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun r c => φ₀ r * star (φ₀ c)
    let ρ₁ : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun r c => φ₁ r * star (φ₁ c)
    let ρ_mix : Matrix (Fin k) (Fin k) ℂ := ((1 - u : ℝ) : ℂ) • ρ₀ + (u : ℂ) • ρ₁
    vnEntropyNat ρ_mix ≤ binEntNat (u * P ^ 2) := by
  intro ρ₀ ρ₁ ρ_mix
  have h1u_pos : 0 < 1 - u := by linarith
  -- Factor ρ_mix = A * Aᴴ for A : Matrix (Fin k) (Fin 2) ℂ with columns √(1-u) φ₀ and √u φ₁!
  let A : Matrix (Fin k) (Fin 2) ℂ := Matrix.of fun idx j =>
    if j = 0 then ((Real.sqrt (1 - u) : ℝ) : ℂ) * φ₀ idx else ((Real.sqrt u : ℝ) : ℂ) * φ₁ idx
  have hAA : A * Aᴴ = ρ_mix := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.of_apply, Fin.sum_univ_two,
      (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Complex.star_def, map_mul,
      Complex.conj_ofReal, ρ_mix, ρ₀, ρ₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hsq1 : ((Real.sqrt (1 - u) : ℝ) : ℂ) * ((Real.sqrt (1 - u) : ℝ) : ℂ) = ((1 - u : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1u_pos.le]
    have hsq2 : ((Real.sqrt u : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ) = (u : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hu0]
    congr 1
    · calc ((Real.sqrt (1 - u) : ℝ) : ℂ) * φ₀ r * (((Real.sqrt (1 - u) : ℝ) : ℂ) * (starRingEnd ℂ) (φ₀ c))
          = (((Real.sqrt (1 - u) : ℝ) : ℂ) * ((Real.sqrt (1 - u) : ℝ) : ℂ)) * (φ₀ r * (starRingEnd ℂ) (φ₀ c)) := by ring
        _ = _ := by rw [hsq1]
    · calc ((Real.sqrt u : ℝ) : ℂ) * φ₁ r * (((Real.sqrt u : ℝ) : ℂ) * (starRingEnd ℂ) (φ₁ c))
          = (((Real.sqrt u : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ)) * (φ₁ r * (starRingEnd ℂ) (φ₁ c)) := by ring
        _ = _ := by rw [hsq2]
  -- Gram matrix G = Aᴴ * A : 2 × 2 matrix [[1 - u, √(u(1-u)) F], [√(u(1-u)) F, u]]!
  have hG_eq : Aᴴ * A = Matrix.of ![![((1 - u : ℝ) : ℂ), ((Real.sqrt (u * (1 - u)) * F : ℝ) : ℂ)],
                                    ![((Real.sqrt (u * (1 - u)) * F : ℝ) : ℂ), (u : ℂ)]] := by
    have hφ00 : ∑ idx : Fin k, (starRingEnd ℂ) (φ₀ idx) * φ₀ idx = 1 := by
      have h1 : ρ₀.trace = ∑ idx : Fin k, (starRingEnd ℂ) (φ₀ idx) * φ₀ idx := by
        simp only [Matrix.trace, Matrix.diag, ρ₀, Matrix.of_apply, Complex.star_def]
        refine Finset.sum_congr rfl fun idx _ => mul_comm _ _
      rw [← h1, hρ₀_tr]
    have hφ11 : ∑ idx : Fin k, (starRingEnd ℂ) (φ₁ idx) * φ₁ idx = 1 := by
      have h1 : ρ₁.trace = ∑ idx : Fin k, (starRingEnd ℂ) (φ₁ idx) * φ₁ idx := by
        simp only [Matrix.trace, Matrix.diag, ρ₁, Matrix.of_apply, Complex.star_def]
        refine Finset.sum_congr rfl fun idx _ => mul_comm _ _
      rw [← h1, hρ₁_tr]
    have hφ10 : ∑ idx : Fin k, (starRingEnd ℂ) (φ₁ idx) * φ₀ idx = (F : ℂ) := by
      have h1 := congrArg (starRingEnd ℂ) hφ01
      simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal] at h1
      simpa [mul_comm] using h1
    have hsq1 : ((Real.sqrt (1 - u) : ℝ) : ℂ) * ((Real.sqrt (1 - u) : ℝ) : ℂ) = ((1 - u : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1u_pos.le]
    have hsq2 : ((Real.sqrt u : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ) = (u : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hu0]
    have hsq12 : ((Real.sqrt (1 - u) : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ) = ((Real.sqrt (u * (1 - u)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul h1u_pos.le, mul_comm]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.of_apply, Complex.star_def]
    · trans (((Real.sqrt (1 - u) : ℝ) : ℂ) * ((Real.sqrt (1 - u) : ℝ) : ℂ)) *
          ∑ idx : Fin k, (starRingEnd ℂ) (φ₀ idx) * φ₀ idx
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => by ring
      · rw [hsq1, hφ00, mul_one]; push_cast; rfl
    · trans (((Real.sqrt (1 - u) : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ)) *
          ∑ idx : Fin k, (starRingEnd ℂ) (φ₀ idx) * φ₁ idx
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => by ring
      · rw [hsq12, hφ01]
    · trans (((Real.sqrt (1 - u) : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ)) *
          ∑ idx : Fin k, (starRingEnd ℂ) (φ₁ idx) * φ₀ idx
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => by ring
      · rw [hsq12, hφ10]
    · trans (((Real.sqrt u : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ)) *
          ∑ idx : Fin k, (starRingEnd ℂ) (φ₁ idx) * φ₁ idx
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => by ring
      · rw [hsq2, hφ11, mul_one]
  -- By vnEntropyNat_mul_conjTranspose_eq_conjTranspose_mul, S(ρ_mix) = S(G)!
  rw [← hAA, vnEntropyNat_mul_conjTranspose_eq_conjTranspose_mul A]
  -- Compute S(G) = binEntNat x where x = (1 - √(1 - 4 u(1-u) P^2)) / 2!
  let G := Aᴴ * A
  have hG_psd : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hGH := hG_psd.isHermitian
  let lam0 := hGH.eigenvalues 0
  let lam1 := hGH.eigenvalues 1
  have hlam0_nn : 0 ≤ lam0 := hG_psd.eigenvalues_nonneg 0
  have hlam1_nn : 0 ≤ lam1 := hG_psd.eigenvalues_nonneg 1
  have htrG : lam0 + lam1 = 1 := by
    have htr_val : G.trace = 1 := by
      dsimp [G]; rw [hG_eq]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have h1 := hGH.trace_eq_sum_eigenvalues
    rw [htr_val, Fin.sum_univ_two] at h1
    have hre := congrArg Complex.re h1
    simp at hre
    linarith
  have hdetG : lam0 * lam1 = u * (1 - u) * P ^ 2 := by
    have hdet_val : G.det = ((u * (1 - u) * P ^ 2 : ℝ) : ℂ) := by
      dsimp [G]; rw [hG_eq, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : Real.sqrt (u * (1 - u)) * F * (Real.sqrt (u * (1 - u)) * F) = u * (1 - u) * F ^ 2 := by
        have : Real.sqrt (u * (1 - u)) * Real.sqrt (u * (1 - u)) = u * (1 - u) :=
          Real.mul_self_sqrt (mul_nonneg hu0 h1u_pos.le)
        nlinarith
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, hsq, hP_sq]
      congr 1; ring
    have h1 := hGH.det_eq_prod_eigenvalues
    rw [hdet_val, Fin.prod_univ_two] at h1
    exact Complex.ofReal_injective (by rw [Complex.ofReal_mul]; exact h1.symm)
  let x := min lam0 lam1
  have hx0 : 0 ≤ x := le_min hlam0_nn hlam1_nn
  have hx_half : x ≤ 1 / 2 := by dsimp [x]; rcases le_total lam0 lam1 with h | h <;> simp [h] <;> linarith
  have hx_prod : x * (1 - x) = u * (1 - u) * P ^ 2 := by
    dsimp [x]; rcases le_total lam0 lam1 with h | h
    · rw [min_eq_left h, show 1 - lam0 = lam1 by linarith]; exact hdetG
    · rw [min_eq_right h, show 1 - lam1 = lam0 by linarith, mul_comm]; exact hdetG
  have hSG : vnEntropyNat G = binEntNat x := by
    let UG : Matrix (Fin 2) (Fin 2) ℂ := hGH.eigenvectorUnitary
    have hUG' : UGᴴ * UG = 1 := Matrix.mem_unitaryGroup_iff'.mp hGH.eigenvectorUnitary.2
    have hspec : G = UG * Matrix.diagonal (fun i => (hGH.eigenvalues i : ℂ)) * UGᴴ := by
      simpa [UG, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hGH.spectral_theorem
    conv_lhs => rw [hspec]
    unfold vnEntropyNat; rw [matEntropy_unitary_conj UG hUG']
    have hdiag := vnEntropyNat_diag hGH.eigenvalues hG_psd.eigenvalues_nonneg
      (by rw [Fin.sum_univ_two]; exact htrG)
    unfold vnEntropyNat at hdiag; rw [hdiag]
    unfold shannonEntNat binEntNat; rw [Fin.sum_univ_two]
    dsimp [x]; rcases le_total lam0 lam1 with h | h
    · rw [min_eq_left h, show 1 - lam0 = lam1 by linarith]; ring
    · rw [min_eq_right h, show 1 - lam1 = lam0 by linarith]; ring
  have hx_le_u : x ≤ u := by
    have hP_le1 : P ^ 2 ≤ 1 := by rw [hP_sq]; nlinarith [hF.1, hF.2]
    have h1 : x * (1 - x) ≤ u * (1 - u) := by
      rw [hx_prod]; nlinarith [mul_nonneg hu0 h1u_pos.le]
    by_contra hgt; push_neg at hgt
    have h1ux : 0 < 1 - u - x := by linarith
    nlinarith
  have hx_le_uP2 : x ≤ u * P ^ 2 := by
    have h1x : 1 - u ≤ 1 - x := by linarith
    have h1 : x * (1 - u) ≤ x * (1 - x) := mul_le_mul_of_nonneg_left h1x hx0
    rw [hx_prod] at h1
    have : (x - u * P ^ 2) * (1 - u) ≤ 0 := by linarith
    nlinarith
  have huP2_half : u * P ^ 2 ≤ 1 / 2 := by
    have hP_le1 : P ^ 2 ≤ 1 := by rw [hP_sq]; nlinarith [hF.1, hF.2]
    nlinarith
  rw [hSG]
  exact binEntNat_mono_half ⟨hx0, hx_half⟩ ⟨mul_nonneg hu0 (sq_nonneg P), huP2_half⟩ hx_le_uP2


/-- For any `ω : DensityMatrix d`, Hermitian unitary `U` (`Uᴴ = U`, `U * U = 1`), and `0 ≤ u ≤ 1/2`,
`S((1-u) ω + u U ω U) - S(ω) ≤ binEntNat (u * P(ω, U ω U)^2)`. -/
theorem entropy_increase_unitaryMix (hDPI : PartialTraceDPI) {d : ℕ} (hd : 0 < d)
    (ω : DensityMatrix d) {U : Matrix (Fin d) (Fin d) ℂ} (hUH : U.IsHermitian) (hU2 : U * U = 1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    let ν := U * ω.mat * U
    let Mu := ((1 - u : ℝ) : ℂ) • ω.mat + (u : ℂ) • ν
    vnEntropyNat Mu - vnEntropyNat ω.mat ≤ binEntNat (u * purifiedDist ω.mat ν ^ 2) := by
  intro ν Mu
  by_cases hu_zero : u = 0
  · subst hu_zero
    have hMu : Mu = ω.mat := by dsimp [Mu]; simp
    rw [hMu, sub_self, zero_mul]
    simp [binEntNat]
  have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
  have h1u_pos : 0 < 1 - u := by linarith
  have hν_psd : ν.PosSemidef := by
    have := ω.posSemidef.mul_mul_conjTranspose_same U; rwa [hUH.eq] at this
  have hν_tr : ν.trace = 1 := by
    rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, ω.trace_one]
  let νD : DensityMatrix d := ⟨ν, hν_psd, hν_tr⟩
  have h1uC : (0 : ℂ) ≤ ((1 - u : ℝ) : ℂ) := by rw [Complex.le_def]; exact ⟨h1u_pos.le, rfl⟩
  have huC_nn : (0 : ℂ) ≤ (u : ℂ) := by rw [Complex.le_def]; exact ⟨hu0, rfl⟩
  have hMu_psd : Mu.PosSemidef := (ω.posSemidef.smul h1uC).add (hν_psd.smul huC_nn)
  have hMu_tr : Mu.trace = 1 := by
    dsimp [Mu]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ω.trace_one, hν_tr]; simp
  obtain ⟨W, hW, htr⟩ := exists_unitary_rootFidelity ω.posSemidef hν_psd
  set F := rootFidelity ω.mat ν
  have hF := rootFidelity_bounds ω νD
  set P := purifiedDist ω.mat ν
  have hP_sq : P ^ 2 = 1 - F ^ 2 := by
    dsimp [P]; unfold purifiedDist
    rw [max_eq_left (by nlinarith [hF.1, hF.2]), Real.sq_sqrt (by nlinarith [hF.1, hF.2])]
  let φ₀ : Fin (d * d) → ℂ := fun idx =>
    let p := finProdFinEquiv.symm idx
    (matSqrt ω.mat * W) p.1 p.2
  let φ₁ : Fin (d * d) → ℂ := fun idx =>
    let p := finProdFinEquiv.symm idx
    matSqrt ν p.1 p.2
  let ρ₀ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ := Matrix.of fun r c => φ₀ r * star (φ₀ c)
  let ρ₁ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ := Matrix.of fun r c => φ₁ r * star (φ₁ c)
  let ρ_mix : Matrix (Fin (d * d)) (Fin (d * d)) ℂ := ((1 - u : ℝ) : ℂ) • ρ₀ + (u : ℂ) • ρ₁
  -- Form the CQ state Φ_pure = (1-u) |0⟩⟨0| ⊗ ρ₀ + u |1⟩⟨1| ⊗ ρ₁ on 2 * (d * d) and
  -- product reference Ψ_pure = diag(1-u, u) ⊗ ρ_mix!
  -- Reindex 2 * (d * d) ≃ (2 * d) * d so partialTraceB traces out the purifying register Fin d,
  -- giving Φ_mix = (1-u) |0⟩⟨0| ⊗ ω + u |1⟩⟨1| ⊗ ν and Ψ_mix = diag(1-u, u) ⊗ Mu!
  let Φ_p : Matrix (Fin (2 * (d * d))) (Fin (2 * (d * d))) ℂ :=
    kronMat (Matrix.diagonal ![((1 - u : ℝ) : ℂ), 0]) ρ₀ +
    kronMat (Matrix.diagonal ![0, (u : ℂ)]) ρ₁
  let Ψ_p : Matrix (Fin (2 * (d * d))) (Fin (2 * (d * d))) ℂ :=
    kronMat (Matrix.diagonal ![((1 - u : ℝ) : ℂ), (u : ℂ)]) ρ_mix
  -- Step 1: Compute D(Φ_mix ‖ Ψ_mix) = S(Mu) - S(ω) and D(Φ_p ‖ Ψ_p) = S(ρ_mix)!
  -- By relEntropyNat_product_target (or direct block-diagonal entropy):
  -- For any block-diagonal diag(1-u A, u B) vs diag(1-u M, u M) with M = (1-u) A + u B:
  -- D = -S(diag((1-u)A, u B)) - Tr(diag((1-u)A, u B) log diag((1-u)M, u M))
  --   = (1-u) S(A) + u S(B) + h(u) - [ (1-u) Tr(A log M) + u Tr(B log M) + (1-u) ln(1-u) + u ln u ]
  --   = -Tr(M log M) - (1-u) S(A) - u S(B)  (wait: sign check!
  --   S(diag((1-u)A, u B)) = h(u) + (1-u) S(A) + u S(B), so -S = -h(u) - (1-u) S(A) - u S(B),
  --   and -Tr(diag((1-u)A, u B) log diag((1-u)M, u M)) = +h(u) + S(M),
  --   so D = S(M) - (1-u) S(A) - u S(B)!!).
  -- Let's prove this clean block-diagonal Holevo identity `relEntropyNat_cq_eq_holevo` right here!
  -- Step 2: Apply PartialTraceDPI from (Φ_p, Ψ_p) (on (2 * d) * d) down to (Φ_mix, Ψ_mix) (on 2 * d)!
  have hρ₀_psd : ρ₀.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext r c; simp [ρ₀, Matrix.conjTranspose_apply, mul_comm], fun x => ?_⟩
    set z : ℂ := ∑ c : Fin (d * d), star (φ₀ c) * x c
    have heq : star x ⬝ᵥ ρ₀.mulVec x = star z * z := by
      simp only [dotProduct, Matrix.mulVec, ρ₀, Matrix.of_apply, Pi.star_apply, z,
        star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    rw [heq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.le_def]
    exact ⟨sq_nonneg _, rfl⟩
  have hρ₁_psd : ρ₁.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext r c; simp [ρ₁, Matrix.conjTranspose_apply, mul_comm], fun x => ?_⟩
    set z : ℂ := ∑ c : Fin (d * d), star (φ₁ c) * x c
    have heq : star x ⬝ᵥ ρ₁.mulVec x = star z * z := by
      simp only [dotProduct, Matrix.mulVec, ρ₁, Matrix.of_apply, Pi.star_apply, z,
        star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    rw [heq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.le_def]
    exact ⟨sq_nonneg _, rfl⟩
  have hρ₀_pt : partialTraceB ρ₀ = ω.mat := by
    ext r c
    simp only [partialTraceB, ρ₀, φ₀, Matrix.of_apply]
    have h1 : (matSqrt ω.mat * W) * (matSqrt ω.mat * W)ᴴ = ω.mat := by
      rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian ω.posSemidef).eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc W Wᴴ, mul_eq_one_comm.mp hW, Matrix.one_mul, matSqrt_mul_self ω.posSemidef]
    conv_rhs => rw [← h1]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hidx : ∀ (a : Fin d) (h : a.1 * d + k.1 < d * d), finProdFinEquiv.symm ⟨a.1 * d + k.1, h⟩ = (a, k) := fun a h => by
      have : (⟨a.1 * d + k.1, h⟩ : Fin (d * d)) = finProdFinEquiv (a, k) := by
        ext; simp [finProdFinEquiv]; ring
      rw [this, Equiv.symm_apply_apply]
    rw [hidx r _, hidx c _]; simp [Matrix.conjTranspose_apply]
  have hρ₁_pt : partialTraceB ρ₁ = ν := by
    ext r c
    simp only [partialTraceB, ρ₁, φ₁, Matrix.of_apply]
    have h1 : matSqrt ν * (matSqrt ν)ᴴ = ν := by
      rw [(matSqrt_isHermitian hν_psd).eq, matSqrt_mul_self hν_psd]
    conv_rhs => rw [← h1]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hidx : ∀ (a : Fin d) (h : a.1 * d + k.1 < d * d), finProdFinEquiv.symm ⟨a.1 * d + k.1, h⟩ = (a, k) := fun a h => by
      have : (⟨a.1 * d + k.1, h⟩ : Fin (d * d)) = finProdFinEquiv (a, k) := by
        ext; simp [finProdFinEquiv]; ring
      rw [this, Equiv.symm_apply_apply]
    rw [hidx r _, hidx c _]; simp [Matrix.conjTranspose_apply]
  have hρ₀_tr : ρ₀.trace = 1 := by
    have h1 : (partialTraceB ρ₀).trace = ρ₀.trace := by
      simp only [partialTraceB, Matrix.trace, Matrix.diag, Matrix.of_apply]
      rw [← Equiv.sum_comp (finProdFinEquiv (m := d) (n := d)) (fun idx => ρ₀ idx idx), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1 <;> (ext; simp [finProdFinEquiv]; ring)
    rw [← h1, hρ₀_pt, ω.trace_one]
  have hρ₁_tr : ρ₁.trace = 1 := by
    have h1 : (partialTraceB ρ₁).trace = ρ₁.trace := by
      simp only [partialTraceB, Matrix.trace, Matrix.diag, Matrix.of_apply]
      rw [← Equiv.sum_comp (finProdFinEquiv (m := d) (n := d)) (fun idx => ρ₁ idx idx), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1 <;> (ext; simp [finProdFinEquiv]; ring)
    rw [← h1, hρ₁_pt, hν_tr]
  have hS_pure : ∀ (v : Fin (d * d) → ℂ) (M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ),
      M = Matrix.of (fun r c => v r * star (v c)) → M.trace = 1 → vnEntropyNat M = 0 := by
    intro v M hM hMtr
    let A : Matrix (Fin (d * d)) (Fin 1) ℂ := Matrix.of fun r _ => v r
    have hAA : A * Aᴴ = M := by
      rw [hM]; ext r c; simp [A, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hA'A : Aᴴ * A = Matrix.diagonal (fun _ : Fin 1 => ((1 : ℝ) : ℂ)) := by
      ext r c
      have hr : r = 0 := Subsingleton.elim r 0
      have hc : c = 0 := Subsingleton.elim c 0
      subst hr; subst hc
      have h1 : (Aᴴ * A) 0 0 = M.trace := by
        rw [hM]; simp [A, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
      rw [h1, hMtr]; simp
    rw [← hAA, vnEntropyNat_mul_conjTranspose_eq_conjTranspose_mul A, hA'A,
      vnEntropyNat_diag (fun _ : Fin 1 => (1 : ℝ)) (fun _ => by norm_num) (by simp)]
    simp [shannonEntNat]
  have hSρ₀ : vnEntropyNat ρ₀ = 0 := hS_pure φ₀ ρ₀ rfl hρ₀_tr
  have hSρ₁ : vnEntropyNat ρ₁ = 0 := hS_pure φ₁ ρ₁ rfl hρ₁_tr
  let e : Fin (2 * (d * d)) ≃ Fin ((2 * d) * d) := finCongr (Nat.mul_assoc 2 d d).symm
  have hΦ_psd : Φ_p.PosSemidef :=
    (kronMat_posSemidef (by rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;>
      (rw [Complex.le_def]; exact ⟨by simp [h1u_pos.le], rfl⟩)) hρ₀_psd).add
    (kronMat_posSemidef (by rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;>
      (rw [Complex.le_def]; exact ⟨by simp [hu0], rfl⟩)) hρ₁_psd)
  have hΨ_psd : Ψ_p.PosSemidef :=
    kronMat_posSemidef (by rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;>
      (rw [Complex.le_def]; exact ⟨by simp [h1u_pos.le, hu0], rfl⟩))
      ((hρ₀_psd.smul h1uC).add (hρ₁_psd.smul huC_nn))
  have hΦ_tr : Φ_p.trace = 1 := by
    dsimp [Φ_p]; rw [Matrix.trace_add, kronMat_trace, kronMat_trace, Matrix.trace_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_two, Fin.sum_univ_two, hρ₀_tr, hρ₁_tr]; simp
  have hΨ_tr : Ψ_p.trace = 1 := by
    dsimp [Ψ_p]; rw [kronMat_trace, Matrix.trace_diagonal, Fin.sum_univ_two]
    have htr_m : ρ_mix.trace = 1 := by
      dsimp [ρ_mix]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ₀_tr, hρ₁_tr]; simp
    rw [htr_m]; simp
  have hsupp_p : ∀ hΨ : (permConj e Ψ_p).IsHermitian, ∀ i, hΨ.eigenvalues i = 0 →
      (((hΨ.eigenvectorUnitary : Matrix (Fin ((2 * d) * d)) (Fin ((2 * d) * d)) ℂ)ᴴ * permConj e Φ_p *
        (hΨ.eigenvectorUnitary : Matrix (Fin ((2 * d) * d)) (Fin ((2 * d) * d)) ℂ)) i i).re = 0 := by
    have hle : (((1 / u : ℝ) : ℂ) • Ψ_p - Φ_p).PosSemidef := by
      have h1 : ((1 / u : ℝ) : ℂ) • Ψ_p - Φ_p =
          kronMat (Matrix.diagonal ![(((1 - u) * (1 - u) / u - (1 - u) : ℝ) : ℂ), 0]) ρ₀ +
          kronMat (Matrix.diagonal ![(((1 - u) : ℝ) : ℂ), 0]) ρ₁ +
          kronMat (Matrix.diagonal ![0, ((1 - u : ℝ) : ℂ)]) ρ₀ := by
        ext r c; simp only [Ψ_p, Φ_p, ρ_mix, kronMat, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have hlt : r.1 / (d * d) < 2 := Nat.div_lt_of_lt_mul (by have := r.2; omega)
        have hlt' : c.1 / (d * d) < 2 := Nat.div_lt_of_lt_mul (by have := c.2; omega)
        generalize (⟨r.1 / (d * d), hlt⟩ : Fin 2) = ri
        generalize (⟨c.1 / (d * d), hlt'⟩ : Fin 2) = ci
        have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu_pos.ne'
        fin_cases ri <;> fin_cases ci <;> simp <;> field_simp [huC] <;> ring
      rw [h1]
      have hcoeff : 0 ≤ (1 - u) * (1 - u) / u - (1 - u) := by
        have : (1 - u) * (1 - u) / u - (1 - u) = (1 - u) * (1 - 2 * u) / u := by field_simp [hu_pos.ne']; ring
        rw [this]; exact div_nonneg (mul_nonneg h1u_pos.le (by linarith)) hu0
      exact ((kronMat_posSemidef (by rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;>
          (rw [Complex.le_def]; exact ⟨by simp [hcoeff], rfl⟩)) hρ₀_psd).add
        (kronMat_posSemidef (by rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;>
          (rw [Complex.le_def]; exact ⟨by simp [h1u_pos.le], rfl⟩)) hρ₁_psd)).add
        (kronMat_posSemidef (by rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;>
          (rw [Complex.le_def]; exact ⟨by simp [h1u_pos.le], rfl⟩)) hρ₀_psd)
    intro hΨ i hi
    let UΨ : Matrix (Fin ((2 * d) * d)) (Fin ((2 * d) * d)) ℂ := hΨ.eigenvectorUnitary
    have hUΨ : UΨᴴ * UΨ = 1 := Matrix.mem_unitaryGroup_iff'.mp hΨ.eigenvectorUnitary.2
    have hΨ_diag : UΨᴴ * permConj e Ψ_p * UΨ = Matrix.diagonal (fun j => (hΨ.eigenvalues j : ℂ)) := by
      have hspec : permConj e Ψ_p = UΨ * Matrix.diagonal (fun j => (hΨ.eigenvalues j : ℂ)) * UΨᴴ := by
        simpa [UΨ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
          RCLike.ofReal_eq_complex_ofReal] using hΨ.spectral_theorem
      calc UΨᴴ * permConj e Ψ_p * UΨ = (UΨᴴ * UΨ) * Matrix.diagonal (fun j => (hΨ.eigenvalues j : ℂ)) * (UΨᴴ * UΨ) := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUΨ]; simp
    have hconj_V : (UΨᴴ * permConj e Φ_p * UΨ).PosSemidef := by
      simpa using (permConj_posSemidef e hΦ_psd).mul_mul_conjTranspose_same UΨᴴ
    have hle_e : (((1 / u : ℝ) : ℂ) • permConj e Ψ_p - permConj e Φ_p).PosSemidef := by
      have : ((1 / u : ℝ) : ℂ) • permConj e Ψ_p - permConj e Φ_p = permConj e (((1 / u : ℝ) : ℂ) • Ψ_p - Φ_p) := by
        ext r c; simp [permConj]
      rw [this]; exact permConj_posSemidef e hle
    have hconj_le : (((1 / u : ℝ) : ℂ) • (UΨᴴ * permConj e Ψ_p * UΨ) - (UΨᴴ * permConj e Φ_p * UΨ)).PosSemidef := by
      have h := hle_e.mul_mul_conjTranspose_same UΨᴴ
      rw [Matrix.conjTranspose_conjTranspose] at h
      have heq : UΨᴴ * (((1 / u : ℝ) : ℂ) • permConj e Ψ_p - permConj e Φ_p) * UΨ =
          ((1 / u : ℝ) : ℂ) • (UΨᴴ * permConj e Ψ_p * UΨ) - (UΨᴴ * permConj e Φ_p * UΨ) := by
        simp [Matrix.mul_sub, Matrix.sub_mul]
      rwa [heq] at h
    have hnn : 0 ≤ ((UΨᴴ * permConj e Φ_p * UΨ) i i).re := by
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hconj_V).2 (Pi.single i 1)
      have hdot : star (Pi.single i (1 : ℂ)) ⬝ᵥ (UΨᴴ * permConj e Φ_p * UΨ).mulVec (Pi.single i 1) =
          (UΨᴴ * permConj e Φ_p * UΨ) i i := by simp [Matrix.mulVec_single]
      rw [hdot] at hv; exact (Complex.le_def.mp hv).1
    have hup : 0 ≤ ((((1 / u : ℝ) : ℂ) • (UΨᴴ * permConj e Ψ_p * UΨ) - (UΨᴴ * permConj e Φ_p * UΨ)) i i).re := by
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hconj_le).2 (Pi.single i 1)
      have hdot : star (Pi.single i (1 : ℂ)) ⬝ᵥ (((1 / u : ℝ) : ℂ) • (UΨᴴ * permConj e Ψ_p * UΨ) -
          (UΨᴴ * permConj e Φ_p * UΨ)).mulVec (Pi.single i 1) =
          (((1 / u : ℝ) : ℂ) • (UΨᴴ * permConj e Ψ_p * UΨ) - (UΨᴴ * permConj e Φ_p * UΨ)) i i := by
        simp [Matrix.mulVec_single]
      rw [hdot] at hv; exact (Complex.le_def.mp hv).1
    rw [hΨ_diag] at hup
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
      hi, Complex.ofReal_zero, mul_zero, zero_sub, Complex.neg_re] at hup
    linarith
  have hdpi := (hDPI (permConj e Φ_p) (permConj e Ψ_p) (permConj_posSemidef e hΦ_psd)
    (permConj_posSemidef e hΨ_psd) ((permConj_trace e _).trans hΦ_tr)
    ((permConj_trace e _).trans hΨ_tr) hsupp_p).le_partialTraceB
  rw [relEntropyNat_permConj e Φ_p Ψ_p hΨ_psd.isHermitian] at hdpi
  have hpt_kron : ∀ (D2 : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin (d * d)) (Fin (d * d)) ℂ),
      partialTraceB (permConj e (kronMat D2 R)) = kronMat D2 (partialTraceB R) := by
    intro D2 R; ext r c
    have hdm : ∀ (x : Fin (2 * d)) (k : Fin d),
        (e.symm ⟨x.1 * d + k.1, by nlinarith [x.2, k.2]⟩).1 / (d * d) = x.1 / d ∧
        (e.symm ⟨x.1 * d + k.1, by nlinarith [x.2, k.2]⟩).1 % (d * d) = (x.1 % d) * d + k.1 := by
      intro x k
      have heq : (e.symm ⟨x.1 * d + k.1, by nlinarith [x.2, k.2]⟩).1 =
          (x.1 / d) * (d * d) + ((x.1 % d) * d + k.1) := by
        have hval : ∀ y : Fin ((2 * d) * d), (e.symm y).1 = y.1 := fun _ => rfl
        rw [hval]
        have hdiv := (Nat.div_add_mod x.1 d).symm; nlinarith
      have hlt : (x.1 % d) * d + k.1 < d * d := by
        have hm := Nat.mod_lt x.1 hd; nlinarith [k.2]
      rw [heq]
      exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.mul_pos hd hd), Nat.div_eq_of_lt hlt, zero_add],
             by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]⟩
    simp only [partialTraceB, permConj, kronMat, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · congr 1 <;> exact Fin.ext (hdm _ k).1
    · congr 1 <;> exact Fin.ext (hdm _ k).2
  have hpt_Φ : partialTraceB (permConj e Φ_p) =
      kronMat (Matrix.diagonal ![((1 - u : ℝ) : ℂ), 0]) ω.mat +
      kronMat (Matrix.diagonal ![0, (u : ℂ)]) ν := by
    have hadd : permConj e Φ_p =
        permConj e (kronMat (Matrix.diagonal ![((1 - u : ℝ) : ℂ), 0]) ρ₀) +
        permConj e (kronMat (Matrix.diagonal ![0, (u : ℂ)]) ρ₁) := by
      ext r c; simp [permConj, Φ_p]
    have hpt_add : ∀ A B : Matrix (Fin ((2 * d) * d)) (Fin ((2 * d) * d)) ℂ,
        partialTraceB (A + B) = partialTraceB A + partialTraceB B := by
      intro A B; ext r c; simp [partialTraceB, Finset.sum_add_distrib]
    rw [hadd, hpt_add, hpt_kron, hpt_kron, hρ₀_pt, hρ₁_pt]
  have hpt_Ψ : partialTraceB (permConj e Ψ_p) =
      kronMat (Matrix.diagonal ![((1 - u : ℝ) : ℂ), (u : ℂ)]) Mu := by
    have hpt_mix : partialTraceB ρ_mix = Mu := by
      ext r c
      simp only [partialTraceB, ρ_mix, Mu, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← show (partialTraceB ρ₀) r c = ω.mat r c from congrFun (congrFun hρ₀_pt r) c,
          ← show (partialTraceB ρ₁) r c = ν r c from congrFun (congrFun hρ₁_pt r) c]
      rfl
    dsimp only [Ψ_p]; rw [hpt_kron, hpt_mix]
  rw [hpt_Φ, hpt_Ψ] at hdpi
  have hLHS_eq := holevo_block_relEntropy hu_pos hu1 hd ω.mat ν ω.posSemidef hν_psd ω.trace_one hν_tr
  have hRHS_eq := holevo_block_relEntropy hu_pos hu1 (Nat.mul_pos hd hd) ρ₀ ρ₁ hρ₀_psd hρ₁_psd hρ₀_tr hρ₁_tr
  have hSν_eq : vnEntropyNat ν = vnEntropyNat ω.mat := by
    have hU'U : Uᴴ * U = 1 := by rw [hUH.eq, hU2]
    have hν_eq : ν = U * ω.mat * Uᴴ := by dsimp [ν]; rw [hUH.eq]
    rw [hν_eq]; unfold vnEntropyNat; rw [matEntropy_unitary_conj U hU'U]
  rw [hSν_eq] at hLHS_eq
  rw [hSρ₀, hSρ₁] at hRHS_eq
  -- Step 3: Compute vnEntropyNat ρ_mix ≤ binEntNat (u * P^2)!
  have hφ01 : ∑ idx : Fin (d * d), (starRingEnd ℂ) (φ₀ idx) * φ₁ idx = (F : ℂ) := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := d) (n := d)), Fintype.sum_prod_type]
    simp only [φ₀, φ₁, Equiv.symm_apply_apply]
    have h1 : ((matSqrt ω.mat * W)ᴴ * matSqrt ν).trace = (F : ℂ) := by
      rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian ω.posSemidef).eq]; exact htr
    rw [← h1, Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; simp [Complex.star_def, map_sum, map_mul]
  have hS_mix_le : vnEntropyNat ρ_mix ≤ binEntNat (u * P ^ 2) :=
    rank2_mix_entropy_le hu0 hu1 hF hP_sq φ₀ φ₁ hρ₀_tr hρ₁_tr hφ01
  dsimp only at hLHS_eq hRHS_eq
  linarith


end

end InfoTheory.PaperProofs.PauliHashingGap
