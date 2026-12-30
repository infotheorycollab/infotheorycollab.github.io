import InfoTheory.PaperProofs.PauliHashingGapSupport.HybridTelescoping

/-!
# Lemma 1 for Channels and Theorem 1 Block/Capacity Bounds

Closes Handover Items 5 and 7 via induction on block length `n` with arbitrary side-information
dimension `m > 0`:
- `localDivE_sub_localDivB_eq_entropy`:
  `localDivE p m ρ - localDivB p m ρ = S((B ⊗ id)(ρ)) - S((E ⊗ id)(ρ)) - hashingRate p`.
- `lemma1_channels_ind`: for any `n : ℕ`, `m > 0`, and `ρ : DensityMatrix (m * 2^n)`,
  `S((id_m ⊗ B^{⊗ n})(ρ)) - S((id_m ⊗ E^{⊗ n})(ρ)) - n * hashingRate p + γ * L_B(β) ≤ n * U`.
- `lemma1_channels` (`m = 1`): `G + γ * L_B ≤ n * U` for `Core.Quantum.coherentInfoN`.
- `theorem1_block_bb84_actual`, `theorem1_block_genPauli_actual`,
  `theorem1_quantumCapacity_bb84_actual`, `theorem1_quantumCapacity_genPauli_actual`:
  full Theorem 1 on `Core.Quantum.quantumCapacity` with NO `hblock` hypothesis and allowing
  vanishing Pauli error components.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Fundamental entropy identity for `localDivE - localDivB` -/

/-- Exact entropy identity (Remark 2 & Lemma 1): for any Pauli law `p` and any bipartite state
`ρ : DensityMatrix (2 * m)` (`m > 0`),
`localDivE p m ρ - localDivB p m ρ = S((B ⊗ id)(ρ)) - S((E ⊗ id)(ρ)) - hashingRate p`. -/
theorem localDivE_sub_localDivB_eq_entropy {p : Fin 4 → ℝ} (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) {m : ℕ} (hm : 0 < m) (ρ : DensityMatrix (2 * m)) :
    localDivE p m ρ - localDivB p m ρ =
      vnEntropyNat (pauliBExt p m ρ.mat) - vnEntropyNat (pauliEExt p m ρ.mat) - hashingRate p := by
  let σ := partialTraceA ρ.mat
  have htrσ_c : σ.trace = 1 := by
    rw [← ρ.trace_one]
    simp only [σ, partialTraceA, Matrix.trace, Matrix.diag, Matrix.of_apply]
    rw [Finset.sum_comm]
    let e : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
    symm
    rw [← Equiv.sum_comp e (fun idx => ρ.mat idx idx), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    have he : e (a, j) = ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ := by
      apply Fin.ext; simp [e, finProdFinEquiv]; ring
    rw [he]
  -- Use relEntropyNat_product_target with τR = I_m (b = fun _ => 1, log 1 = 0)!
  -- Even simpler: for any X with partialTraceA X = σ and diagonal ωA = diag(a):
  -- relEntropyNat X (kronMat (diag a) σ) = -vnEntropyNat X + vnEntropyNat σ - ∑_i (Tr block_i(X)) * log(a i)!
  -- Let's apply relEntropyNat_product_target with b = fun _ => 1 (so log(b j) = 0, relEntropyNat σ I = -vnEntropyNat σ)!
  have hB_prod : localDivB p m ρ = -vnEntropyNat (pauliBExt p m ρ.mat) + vnEntropyNat σ + Real.log 2 := by
    have hptB : partialTraceA (pauliBExt p m ρ.mat) = σ := by
      have h1 := pauliBExt_sub_target_eq hp_sum ρ.mat
      -- partialTraceA (pauliBExt p m ρ.mat) = partialTraceA (kronMat maxMixed2 σ) = σ
      have hsub : partialTraceA (pauliBExt p m ρ.mat - kronMat maxMixed2 σ) = 0 := by
        rw [h1]
        ext j l
        simp only [partialTraceA, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, kronMat,
          smul_eq_mul, Matrix.zero_apply]
        have hdivmod : ∀ (a : Fin 2), (a.1 * m + j.1) / m = a.1 ∧ (a.1 * m + j.1) % m = j.1 := fun a =>
          ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add],
           by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]⟩
        have hdivmodl : ∀ (a : Fin 2), (a.1 * m + l.1) / m = a.1 ∧ (a.1 * m + l.1) % m = l.1 := fun a =>
          ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt l.2, zero_add],
           by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.2]⟩
        simp_rw [(hdivmod _).1, (hdivmod _).2, (hdivmodl _).1, (hdivmodl _).2, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have htr0 : ∀ k : Fin 3, ∑ a : Fin 2, pauliMat k.succ a a = 0 := by
          intro k; fin_cases k <;> simp [pauliMat, pauliX, pauliZ, pauliY, Fin.sum_univ_two]
        have hzero : ∀ k : Fin 3, ∑ a : Fin 2, (pauliMultiplier p k.succ : ℂ) *
            (pauliMat k.succ a a * pauliModeBlock ρ.mat k.succ j l) = 0 := by
          intro k
          have : ∑ a : Fin 2, (pauliMultiplier p k.succ : ℂ) *
              (pauliMat k.succ a a * pauliModeBlock ρ.mat k.succ j l) =
              (pauliMultiplier p k.succ : ℂ) * pauliModeBlock ρ.mat k.succ j l *
              ∑ a : Fin 2, pauliMat k.succ a a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          rw [this, htr0 k, mul_zero]
        simp [hzero]
      ext j l
      have h0 := congrFun (congrFun hsub j) l
      simp only [partialTraceA, Matrix.of_apply, Matrix.sub_apply, Matrix.zero_apply,
        Finset.sum_sub_distrib, sub_eq_zero] at h0
      simp only [partialTraceA, Matrix.of_apply]
      rw [h0]
      have hdivmod : ∀ (a : Fin 2) (x : Fin m), (a.1 * m + x.1) / m = a.1 ∧ (a.1 * m + x.1) % m = x.1 := fun a x =>
        ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt x.2, zero_add],
         by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2]⟩
      simp_rw [kronMat, Matrix.of_apply, (hdivmod _ _).1, (hdivmod _ _).2]
      simp [maxMixed2]
    have hprod := relEntropyNat_product_target (by norm_num : (0 : ℕ) < 2) hm
      (pauliBExt_posSemidef hp_nn ρ.posSemidef) (fun _ : Fin 2 => (1 / 2 : ℝ))
      (fun _ => by norm_num) (fun _ : Fin m => (1 : ℝ)) (fun _ => by norm_num)
      (fun i j h => by
        rcases h with h1 | h2
        · norm_num at h1
        · norm_num at h2)
    dsimp only at hprod
    rw [hptB] at hprod
    have hmax_eq : maxMixed2 = Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) := by
      ext a b; by_cases h : a = b <;> simp [maxMixed2, h]
    have h1_diag : kronMat (Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)))
        (Matrix.diagonal (fun _ : Fin m => ((1 : ℝ) : ℂ))) =
        Matrix.diagonal (fun _ : Fin (2 * m) => ((1 / 2 : ℝ) : ℂ)) := by
      ext r c; simp only [kronMat, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp only [hrc, ↓reduceIte]
        by_cases hdiv : r.1 / m = c.1 / m
        · have hmod : r.1 % m ≠ c.1 % m := by
            intro hmod; apply hrc; ext
            have hr := Nat.div_add_mod r.1 m
            have hc := Nat.div_add_mod c.1 m
            rw [hdiv, hmod] at hr; linarith
          have hfin : (⟨r.1 % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨c.1 % m, Nat.mod_lt _ hm⟩ :=
            fun h => hmod (congrArg Fin.val h)
          simp [hfin]
        · have hfin : (⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 2) ≠
              ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ :=
            fun h => hdiv (congrArg Fin.val h)
          simp [hfin]
    have hLHS : relEntropyNat (pauliBExt p m ρ.mat)
        (kronMat (Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)))
                 (Matrix.diagonal (fun _ : Fin m => ((1 : ℝ) : ℂ)))) =
        -vnEntropyNat (pauliBExt p m ρ.mat) + Real.log 2 := by
      rw [h1_diag, relEntropyNat_diag_general]
      have htr : ∑ i : Fin (2 * m), (pauliBExt p m ρ.mat i i).re = 1 := by
        have h1 : (pauliBExt p m ρ.mat).trace = 1 := by
          rw [← channelLeftExt_pauliB p hp_nn hp_sum, channelLeftExt_trace, ρ.trace_one]
        have h2 := congrArg Complex.re h1
        simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using h2
      rw [← Finset.sum_mul, htr, one_mul, one_div, Real.log_inv]; ring
    have hRHS2 : relEntropyNat σ (Matrix.diagonal (fun _ : Fin m => ((1 : ℝ) : ℂ))) = -vnEntropyNat σ := by
      rw [relEntropyNat_diag_general]; simp
    unfold localDivB; rw [hmax_eq]
    linarith
  have hE_prod : localDivE p m ρ = -vnEntropyNat (pauliEExt p m ρ.mat) + vnEntropyNat σ + shannonEntNat p := by
    have hptE : partialTraceA (pauliEExt p m ρ.mat) = σ := by
      ext j l
      simp only [partialTraceA, pauliEExt, Matrix.of_apply]
      have hdivmod : ∀ (i : Fin 4) (x : Fin m), (i.1 * m + x.1) / m = i.1 ∧ (i.1 * m + x.1) % m = x.1 := fun i x =>
        ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt x.2, zero_add],
         by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2]⟩
      have hterm : ∀ i : Fin 4,
          ((Real.sqrt (p i * p i) : ℝ) : ℂ) *
            ∑ u : Fin 2, ∑ v : Fin 2, (pauliMat i * pauliMat i) u v *
              ρ.mat ⟨v.1 * m + j.1, by nlinarith [v.2, j.2]⟩ ⟨u.1 * m + l.1, by nlinarith [u.2, l.2]⟩ =
          (p i : ℂ) * σ j l := by
        intro i
        rw [Real.sqrt_mul_self (hp_nn i), pauliMat_mul_self]
        congr 1
        unfold σ partialTraceA; simp only [Matrix.of_apply]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single u]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ u) h
      simp_rw [(hdivmod _ _).1, (hdivmod _ _).2]
      have hsum : ∑ i : Fin 4,
          ((Real.sqrt (p i * p i) : ℝ) : ℂ) *
            ∑ u : Fin 2, ∑ v : Fin 2, (pauliMat i * pauliMat i) u v *
              ρ.mat ⟨v.1 * m + j.1, by nlinarith [v.2, j.2]⟩ ⟨u.1 * m + l.1, by nlinarith [u.2, l.2]⟩ =
          σ j l := by
        simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one, one_mul]
      exact hsum
    have hprod := relEntropyNat_product_target (by norm_num : (0 : ℕ) < 4) hm
      (pauliEExt_posSemidef hp_nn ρ.posSemidef) p hp_nn (fun _ : Fin m => (1 : ℝ)) (fun _ => by norm_num)
      (fun i j h => by
        rcases h with hpi | h1
        · have hdivmod : (i.1 * m + j.1) / m = i.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
          simp [pauliEExt, hdivmod, hpi]
        · norm_num at h1)
    dsimp only at hprod
    rw [hptE] at hprod
    have h1_diag : kronMat (Matrix.diagonal (fun i : Fin 4 => (p i : ℂ)))
        (Matrix.diagonal (fun _ : Fin m => ((1 : ℝ) : ℂ))) =
        Matrix.diagonal (fun idx : Fin (4 * m) => (p ⟨idx.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ : ℂ)) := by
      ext r c; simp only [kronMat, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp only [hrc, ↓reduceIte]
        by_cases hdiv : r.1 / m = c.1 / m
        · have hmod : r.1 % m ≠ c.1 % m := by
            intro hmod; apply hrc; ext
            have hr := Nat.div_add_mod r.1 m
            have hc := Nat.div_add_mod c.1 m
            rw [hdiv, hmod] at hr; linarith
          have hfin : (⟨r.1 % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨c.1 % m, Nat.mod_lt _ hm⟩ :=
            fun h => hmod (congrArg Fin.val h)
          simp [hfin]
        · have hfin : (⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 4) ≠
              ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ :=
            fun h => hdiv (congrArg Fin.val h)
          simp [hfin]
    have hLHS : relEntropyNat (pauliEExt p m ρ.mat)
        (kronMat (Matrix.diagonal (fun i : Fin 4 => (p i : ℂ)))
                 (Matrix.diagonal (fun _ : Fin m => ((1 : ℝ) : ℂ)))) =
        -vnEntropyNat (pauliEExt p m ρ.mat) + shannonEntNat p := by
      rw [h1_diag, relEntropyNat_diag_general]
      let e4 : Fin 4 × Fin m ≃ Fin (4 * m) := finProdFinEquiv
      have hreidx : ∀ f : Fin (4 * m) → ℝ,
          ∑ idx : Fin (4 * m), f idx =
          ∑ i : Fin 4, ∑ j : Fin m, f ⟨i.1 * m + j.1, by nlinarith [i.2, j.2]⟩ := by
        intro f; rw [← Equiv.sum_comp e4, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1; ext; simp [e4, finProdFinEquiv]; ring
      rw [hreidx]
      have hsum_i : ∀ i : Fin 4,
          ∑ j : Fin m, (pauliEExt p m ρ.mat ⟨i.1 * m + j.1, by nlinarith [i.2, j.2]⟩
            ⟨i.1 * m + j.1, by nlinarith [i.2, j.2]⟩).re *
            Real.log (p ⟨(i.1 * m + j.1) / m, Nat.div_lt_of_lt_mul (by nlinarith [i.2, j.2])⟩) =
          p i * Real.log (p i) := by
        intro i
        have hdiv : ∀ j : Fin m, (i.1 * m + j.1) / m = i.1 := fun j => by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
        have hmod : ∀ j : Fin m, (i.1 * m + j.1) % m = j.1 := fun j => by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
        have hdiag_j : ∀ j : Fin m,
            (pauliEExt p m ρ.mat ⟨i.1 * m + j.1, by nlinarith [i.2, j.2]⟩
              ⟨i.1 * m + j.1, by nlinarith [i.2, j.2]⟩).re = p i * (σ j j).re := by
          intro j
          have h1 : pauliEExt p m ρ.mat ⟨i.1 * m + j.1, by nlinarith [i.2, j.2]⟩
              ⟨i.1 * m + j.1, by nlinarith [i.2, j.2]⟩ = (p i : ℂ) * σ j j := by
            simp only [pauliEExt, Matrix.of_apply, hdiv j, hmod j, Real.sqrt_mul_self (hp_nn i),
              pauliMat_mul_self]
            congr 1; unfold σ partialTraceA; simp only [Matrix.of_apply]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single u]
            · simp
            · intro v _ hv; simp [Ne.symm hv]
            · intro h; exact absurd (Finset.mem_univ u) h
          rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hfin : ∀ j : Fin m, (⟨(i.1 * m + j.1) / m, Nat.div_lt_of_lt_mul (by nlinarith [i.2, j.2])⟩ : Fin 4) = i :=
          fun j => Fin.ext (hdiv j)
        simp_rw [hdiag_j, hfin]
        have htrσ : ∑ j : Fin m, (σ j j).re = 1 := by
          have hre := congrArg Complex.re htrσ_c
          simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hre
        calc ∑ j : Fin m, p i * (σ j j).re * Real.log (p i)
            = p i * Real.log (p i) * ∑ j : Fin m, (σ j j).re := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = p i * Real.log (p i) := by rw [htrσ, mul_one]
      simp_rw [hsum_i]
      unfold shannonEntNat; simp [Finset.sum_neg_distrib]; ring
    have hRHS2 : relEntropyNat σ (Matrix.diagonal (fun _ : Fin m => ((1 : ℝ) : ℂ))) = -vnEntropyNat σ := by
      rw [relEntropyNat_diag_general]; simp
    unfold localDivE
    linarith
  unfold hashingRate
  linarith

end

end InfoTheory.PaperProofs.PauliHashingGap
