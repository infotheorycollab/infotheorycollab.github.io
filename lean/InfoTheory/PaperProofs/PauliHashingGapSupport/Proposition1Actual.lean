import InfoTheory.PaperProofs.PauliHashingGapSupport.Proposition1Helpers

/-!
# Proposition 1 for Actual Channels and States (Appendix A, Handover Item 8)

Closes Handover Item 8:
- `proposition1_local_actual`: proves the local recovery inequality for actual bipartite states
  `ρ : DensityMatrix (2 * m)` (`0 < q < 1/2`, `s ≥ 0`).
- `proposition1_block_actual` and `proposition1_capacity_actual`: full **Proposition 1**
  (`prop:recover`) on `Core.Quantum.coherentInfoN` and `Core.Quantum.quantumCapacity`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Auxiliary helpers -/

private lemma ofReal_nonneg_C {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := by
  rw [Complex.le_def]; exact ⟨hr, rfl⟩

/-- Concavity scaling of `binEntNat`: for `0 ≤ lam ≤ 1` and `0 ≤ y ≤ 1`,
`lam * binEntNat y ≤ binEntNat (lam * y)`. -/
private lemma binEntNat_scale_concavity {lam y : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    lam * binEntNat y ≤ binEntNat (lam * y) := by
  have hconv := Real.convexOn_mul_log
  have h1 := hconv.2 (Set.mem_Ici.mpr hy0) (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
    hlam0 (by linarith : 0 ≤ 1 - lam) (by ring : lam + (1 - lam) = 1)
  have h2 := hconv.2 (Set.mem_Ici.mpr (by linarith : 0 ≤ 1 - y)) (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
    hlam0 (by linarith : 0 ≤ 1 - lam) (by ring : lam + (1 - lam) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.log_zero, mul_one, Real.log_one] at h1 h2
  have h2' : (1 - lam * y) * Real.log (1 - lam * y) ≤ lam * ((1 - y) * Real.log (1 - y)) := by
    have heq : lam * (1 - y) + (1 - lam) = 1 - lam * y := by ring
    rwa [heq] at h2
  unfold binEntNat
  linarith

/-- `partialTraceA (kronMat maxMixed2 M) = M` for any `m > 0`. -/
private lemma partialTraceA_kron_maxMixed2 {m : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin m) ℂ) :
    partialTraceA (kronMat maxMixed2 M) = M := by
  ext j l
  have hdiv : ∀ (a : Fin 2) (x : Fin m),
      (⟨(a.1 * m + x.1) / m, Nat.div_lt_of_lt_mul (by nlinarith [a.2, x.2])⟩ : Fin 2) = a ∧
      (⟨(a.1 * m + x.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = x := fun a x =>
    ⟨Fin.ext (by change (a.1 * m + x.1) / m = a.1; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt x.2, zero_add]),
     Fin.ext (by change (a.1 * m + x.1) % m = x.1; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2])⟩
  simp only [partialTraceA, kronMat, Matrix.of_apply]
  have hterm : ∀ a : Fin 2, maxMixed2 ⟨(⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ : Fin (2 * m)).1 / m, _⟩
        ⟨(⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ : Fin (2 * m)).1 / m, _⟩ *
      M ⟨(⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ : Fin (2 * m)).1 % m, _⟩
        ⟨(⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ : Fin (2 * m)).1 % m, _⟩ =
      maxMixed2 a a * M j l := fun a => by
    dsimp only
    rw [(hdiv a j).1, (hdiv a l).1, (hdiv a j).2, (hdiv a l).2]
  calc ∑ a : Fin 2, maxMixed2 ⟨(⟨a.1 * m + j.1, _⟩ : Fin (2 * m)).1 / m, _⟩
          ⟨(⟨a.1 * m + l.1, _⟩ : Fin (2 * m)).1 / m, _⟩ *
        M ⟨(⟨a.1 * m + j.1, _⟩ : Fin (2 * m)).1 % m, _⟩
          ⟨(⟨a.1 * m + l.1, _⟩ : Fin (2 * m)).1 % m, _⟩
      = ∑ a : Fin 2, maxMixed2 a a * M j l := Finset.sum_congr rfl fun a _ => hterm a
    _ = (∑ a : Fin 2, maxMixed2 a a) * M j l := (Finset.sum_mul _ _ _).symm
    _ = M j l := by
        have htr : ∑ a : Fin 2, maxMixed2 a a = 1 := by simp [maxMixed2]
        rw [htr, one_mul]

/-- `partialTraceA (pauliBExt (bb84Law q) m M) = partialTraceA M`. -/
private lemma partialTraceA_pauliBExt_bb84 {q : ℝ} {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    partialTraceA (pauliBExt (bb84Law q) m M) = partialTraceA M := by
  have h1 := pauliBExt_sub_target_eq (bb84Law_sum q) M
  have hdiv : ∀ (a : Fin 2) (x : Fin m),
      (⟨(a.1 * m + x.1) / m, Nat.div_lt_of_lt_mul (by nlinarith [a.2, x.2])⟩ : Fin 2) = a ∧
      (⟨(a.1 * m + x.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = x := fun a x =>
    ⟨Fin.ext (by change (a.1 * m + x.1) / m = a.1; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt x.2, zero_add]),
     Fin.ext (by change (a.1 * m + x.1) % m = x.1; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2])⟩
  have hsub : partialTraceA (pauliBExt (bb84Law q) m M - kronMat maxMixed2 (partialTraceA M)) = 0 := by
    rw [h1]; ext j l
    simp only [partialTraceA, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, kronMat,
      smul_eq_mul, Matrix.zero_apply]
    rw [← Finset.mul_sum]; rw [Finset.sum_comm]
    have htr0 : ∀ k : Fin 3, ∑ a : Fin 2, pauliMat k.succ a a = 0 := by
      intro k; fin_cases k <;> simp [pauliMat, pauliX, pauliZ, pauliY, Fin.sum_univ_two]
    have hzero : ∀ k : Fin 3, ∑ a : Fin 2, (pauliMultiplier (bb84Law q) k.succ : ℂ) *
        (pauliMat k.succ ⟨(⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ : Fin (2 * m)).1 / m, Nat.div_lt_of_lt_mul (by nlinarith [a.2, j.2])⟩
          ⟨(⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ : Fin (2 * m)).1 / m, Nat.div_lt_of_lt_mul (by nlinarith [a.2, l.2])⟩ *
         pauliModeBlock M k.succ ⟨(⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ : Fin (2 * m)).1 % m, Nat.mod_lt _ hm⟩
          ⟨(⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ : Fin (2 * m)).1 % m, Nat.mod_lt _ hm⟩) = 0 := by
      intro k
      have hterm : ∀ a : Fin 2, (pauliMultiplier (bb84Law q) k.succ : ℂ) *
          (pauliMat k.succ ⟨(⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ : Fin (2 * m)).1 / m, Nat.div_lt_of_lt_mul (by nlinarith [a.2, j.2])⟩
            ⟨(⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ : Fin (2 * m)).1 / m, Nat.div_lt_of_lt_mul (by nlinarith [a.2, l.2])⟩ *
           pauliModeBlock M k.succ ⟨(⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ : Fin (2 * m)).1 % m, Nat.mod_lt _ hm⟩
            ⟨(⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ : Fin (2 * m)).1 % m, Nat.mod_lt _ hm⟩) =
          (pauliMultiplier (bb84Law q) k.succ : ℂ) * pauliModeBlock M k.succ j l * pauliMat k.succ a a := fun a => by
        dsimp only
        rw [(hdiv a j).1, (hdiv a l).1, (hdiv a j).2, (hdiv a l).2]; ring
      calc ∑ a : Fin 2, _ = ∑ a : Fin 2, (pauliMultiplier (bb84Law q) k.succ : ℂ) *
              pauliModeBlock M k.succ j l * pauliMat k.succ a a := Finset.sum_congr rfl fun a _ => hterm a
        _ = (pauliMultiplier (bb84Law q) k.succ : ℂ) * pauliModeBlock M k.succ j l *
              ∑ a : Fin 2, pauliMat k.succ a a := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [htr0 k, mul_zero]
    simp_rw [hzero]; simp
  have hpt_sub : partialTraceA (pauliBExt (bb84Law q) m M - kronMat maxMixed2 (partialTraceA M)) =
      partialTraceA (pauliBExt (bb84Law q) m M) - partialTraceA (kronMat maxMixed2 (partialTraceA M)) := by
    ext j l; simp [partialTraceA, Finset.sum_sub_distrib]
  rw [hpt_sub, partialTraceA_kron_maxMixed2 hm, sub_eq_zero] at hsub
  exact hsub

/-- Factor `pauliBExt (bb84Law u)` as sequential `X`-flip and `Z`-flip mixtures. -/
private theorem pauliBExt_bb84_factor (u : ℝ) (m : ℕ) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    let UX : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := kronMat (pauliMat 1) 1
    let UZ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := kronMat (pauliMat 2) 1
    let MX := ((1 - u : ℝ) : ℂ) • M + (u : ℂ) • (UX * M * UX)
    pauliBExt (bb84Law u) m M = ((1 - u : ℝ) : ℂ) • MX + (u : ℂ) • (UZ * MX * UZ) := by
  intro UX UZ MX
  have hZX : UZ * UX = Complex.I • kronMat (pauliMat 3) (1 : Matrix (Fin m) (Fin m) ℂ) := by
    dsimp [UX, UZ]; rw [kronMat_mul, Matrix.mul_one]
    have h1 : pauliMat 2 * pauliMat 1 = Complex.I • pauliMat 3 := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [pauliMat, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1]; ext r c; simp [kronMat, mul_assoc]
  have hXZ : UX * UZ = (-Complex.I) • kronMat (pauliMat 3) (1 : Matrix (Fin m) (Fin m) ℂ) := by
    dsimp [UX, UZ]; rw [kronMat_mul, Matrix.mul_one]
    have h1 : pauliMat 1 * pauliMat 2 = (-Complex.I) • pauliMat 3 := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [pauliMat, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1]; ext r c; simp [kronMat, mul_assoc]
  have hY : UZ * (UX * M * UX) * UZ = kronMat (pauliMat 3) 1 * M * kronMat (pauliMat 3) 1 := by
    calc UZ * (UX * M * UX) * UZ
        = (UZ * UX) * M * (UX * UZ) := by simp [Matrix.mul_assoc]
      _ = (Complex.I • kronMat (pauliMat 3) 1) * M * ((-Complex.I) • kronMat (pauliMat 3) 1) := by rw [hZX, hXZ]
      _ = (Complex.I * (-Complex.I)) • (kronMat (pauliMat 3) 1 * M * kronMat (pauliMat 3) 1) := by
          simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = _ := by
          have : Complex.I * (-Complex.I) = 1 := by simp
          rw [this, one_smul]
  unfold pauliBExt
  rw [Fin.sum_univ_four]
  dsimp [MX, bb84Law]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    hY, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  have hI : kronMat (pauliMat 0) (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    simpa [pauliMat, pauliI] using kronMat_one 2 m
  rw [hI, Matrix.one_mul, Matrix.mul_one]
  ext r c; simp [UX, UZ]; push_cast; ring

private lemma pauli_XZ_comm {m : ℕ} (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    let UX : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := kronMat (pauliMat 1) 1
    let UZ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := kronMat (pauliMat 2) 1
    UZ * (UX * M * UX) * UZ = UX * (UZ * M * UZ) * UX := by
  intro UX UZ
  have h1 : UZ * UX = (-1 : ℂ) • (UX * UZ) := by
    dsimp [UX, UZ]; rw [kronMat_mul, kronMat_mul, Matrix.mul_one]
    have : pauliMat 2 * pauliMat 1 = (-1 : ℂ) • (pauliMat 1 * pauliMat 2) := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [pauliMat, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]; ext r c; simp [kronMat]
  calc UZ * (UX * M * UX) * UZ = (UZ * UX) * M * (UX * UZ) := by simp [Matrix.mul_assoc]
    _ = ((-1 : ℂ) • (UX * UZ)) * M * (UX * UZ) := by rw [h1]
    _ = (UX * UZ) * M * ((-1 : ℂ) • (UX * UZ)) := by simp [Matrix.mul_smul]
    _ = (UX * UZ) * M * (UZ * UX) := by rw [← h1]
    _ = UX * (UZ * M * UZ) * UX := by simp [Matrix.mul_assoc]

/-! ### Part A1: `D_id - D_B ≤ 2 * binEntNat (q * d0 ^ 2)` -/

private theorem localDiv_diff_le_two_binEntNat (hDPI : PartialTraceDPI)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {m' : ℕ} (hm' : 0 < m') (ρ' : DensityMatrix (2 * m')) :
    let UX : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ := kronMat (pauliMat 1) 1
    let UZ : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ := kronMat (pauliMat 2) 1
    let d0 := max (purifiedDist ρ'.mat (UX * ρ'.mat * UX)) (purifiedDist ρ'.mat (UZ * ρ'.mat * UZ))
    relEntropyNat ρ'.mat (kronMat maxMixed2 (partialTraceA ρ'.mat)) - localDivB (bb84Law q) m' ρ' ≤
      2 * binEntNat (q * d0 ^ 2) := by
  intro UX UZ d0
  have hp_nn : ∀ i, 0 ≤ bb84Law q i := bb84Law_nonneg hq0.le (by linarith)
  have hUX_H : UX.IsHermitian := kronMat_isHermitian (pauliMat_isHermitian 1) Matrix.isHermitian_one
  have hUZ_H : UZ.IsHermitian := kronMat_isHermitian (pauliMat_isHermitian 2) Matrix.isHermitian_one
  have hUX_2 : UX * UX = 1 := by
    dsimp [UX]; rw [kronMat_mul, pauliMat_mul_self, Matrix.mul_one, kronMat_one]
  have hUZ_2 : UZ * UZ = 1 := by
    dsimp [UZ]; rw [kronMat_mul, pauliMat_mul_self, Matrix.mul_one, kronMat_one]
  have hUX_U : UXᴴ * UX = 1 := by rw [hUX_H.eq, hUX_2]
  have hcomm_XZ : ∀ M : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ,
      UZ * (UX * M * UX) * UZ = UX * (UZ * M * UZ) * UX := pauli_XZ_comm
  have hd0_le1 : d0 ≤ 1 := by
    have hX1 : purifiedDist ρ'.mat (UX * ρ'.mat * UX) ≤ 1 :=
      Real.sqrt_le_one.mpr (max_le (by nlinarith [sq_nonneg (rootFidelity ρ'.mat (UX * ρ'.mat * UX))]) (by norm_num))
    have hZ1 : purifiedDist ρ'.mat (UZ * ρ'.mat * UZ) ≤ 1 :=
      Real.sqrt_le_one.mpr (max_le (by nlinarith [sq_nonneg (rootFidelity ρ'.mat (UZ * ρ'.mat * UZ))]) (by norm_num))
    exact max_le hX1 hZ1
  have hDid_eq : relEntropyNat ρ'.mat (kronMat maxMixed2 (partialTraceA ρ'.mat)) =
      -vnEntropyNat ρ'.mat + vnEntropyNat (partialTraceA ρ'.mat) + Real.log 2 :=
    relEntropyNat_kron_maxMixed2_eq hm' ρ'.posSemidef ρ'.trace_one
  have htrB : (pauliBExt (bb84Law q) m' ρ'.mat).trace = 1 := by
    rw [← channelLeftExt_pauliB (bb84Law q) hp_nn (bb84Law_sum q), channelLeftExt_trace, ρ'.trace_one]
  have hDB_eq_S : localDivB (bb84Law q) m' ρ' =
      -vnEntropyNat (pauliBExt (bb84Law q) m' ρ'.mat) + vnEntropyNat (partialTraceA ρ'.mat) + Real.log 2 := by
    have h := relEntropyNat_kron_maxMixed2_eq hm' (pauliBExt_posSemidef hp_nn ρ'.posSemidef) htrB
    rw [partialTraceA_pauliBExt_bb84 hm'] at h; exact h
  rw [hDid_eq, hDB_eq_S]
  suffices h : vnEntropyNat (pauliBExt (bb84Law q) m' ρ'.mat) - vnEntropyNat ρ'.mat ≤
      2 * binEntNat (q * d0 ^ 2) by linarith
  rw [pauliBExt_bb84_factor q m' ρ'.mat]
  let MX_mat := ((1 - q : ℝ) : ℂ) • ρ'.mat + (q : ℂ) • (UX * ρ'.mat * UX)
  have hUX_psd : (UX * ρ'.mat * UX).PosSemidef := by
    have := ρ'.posSemidef.mul_mul_conjTranspose_same UX; rwa [hUX_H.eq] at this
  have hMX_psd : MX_mat.PosSemidef :=
    (ρ'.posSemidef.smul (ofReal_nonneg_C (by linarith))).add (hUX_psd.smul (ofReal_nonneg_C hq0.le))
  have hMX_tr : MX_mat.trace = 1 := by
    dsimp [MX_mat]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_mul_cycle, hUX_2, Matrix.one_mul, ρ'.trace_one]; simp
  let MX : DensityMatrix (2 * m') := ⟨MX_mat, hMX_psd, hMX_tr⟩
  have hstep1 := entropy_increase_unitaryMix hDPI (Nat.mul_pos (by norm_num) hm') ρ' hUX_H hUX_2 hq0.le hq1.le
  have hstep2 := entropy_increase_unitaryMix hDPI (Nat.mul_pos (by norm_num) hm') MX hUZ_H hUZ_2 hq0.le hq1.le
  dsimp only at hstep1 hstep2
  have hUZ_MX : UZ * MX.mat * UZ = ((1 - q : ℝ) : ℂ) • (UZ * ρ'.mat * UZ) + (q : ℂ) • (UX * (UZ * ρ'.mat * UZ) * UX) := by
    dsimp [MX, MX_mat]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm_XZ]
  have hF_contr : rootFidelity ρ'.mat (UZ * ρ'.mat * UZ) ≤ rootFidelity MX.mat (UZ * MX.mat * UZ) := by
    rw [hUZ_MX]
    have hUZ_psd : (UZ * ρ'.mat * UZ).PosSemidef := by
      have := ρ'.posSemidef.mul_mul_conjTranspose_same UZ; rwa [hUZ_H.eq] at this
    have h1 := rootFidelity_le_unitaryMix ρ'.posSemidef hUZ_psd hUX_U hq0.le (by linarith)
    simpa [hUX_H.eq, MX, MX_mat] using h1
  have hP_contr : purifiedDist MX.mat (UZ * MX.mat * UZ) ≤ purifiedDist ρ'.mat (UZ * ρ'.mat * UZ) := by
    unfold purifiedDist
    have hF_nn := (rootFidelity_bounds ρ' ⟨UZ * ρ'.mat * UZ,
      by have := ρ'.posSemidef.mul_mul_conjTranspose_same UZ; rwa [hUZ_H.eq] at this,
      by rw [Matrix.trace_mul_cycle, hUZ_2, Matrix.one_mul, ρ'.trace_one]⟩).1
    exact Real.sqrt_le_sqrt (max_le_max_right 0 (by nlinarith))
  have h1_le : q * purifiedDist ρ'.mat (UX * ρ'.mat * UX) ^ 2 ≤ q * d0 ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2) hq0.le
  have h2_le : q * purifiedDist MX.mat (UZ * MX.mat * UZ) ^ 2 ≤ q * d0 ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hP_contr.trans (le_max_right _ _)) 2) hq0.le
  have hd0_nn : 0 ≤ d0 := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hq_d0_half : q * d0 ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg d0]
  have h1_mono : binEntNat (q * purifiedDist ρ'.mat (UX * ρ'.mat * UX) ^ 2) ≤ binEntNat (q * d0 ^ 2) :=
    binEntNat_mono_half ⟨mul_nonneg hq0.le (sq_nonneg _), h1_le.trans hq_d0_half⟩
      ⟨mul_nonneg hq0.le (sq_nonneg _), hq_d0_half⟩ h1_le
  have h2_mono : binEntNat (q * purifiedDist MX.mat (UZ * MX.mat * UZ) ^ 2) ≤ binEntNat (q * d0 ^ 2) :=
    binEntNat_mono_half ⟨mul_nonneg hq0.le (sq_nonneg _), h2_le.trans hq_d0_half⟩
      ⟨mul_nonneg hq0.le (sq_nonneg _), hq_d0_half⟩ h2_le
  linarith

/-! ### Part A2: `D_B ≤ binEntNat (q * d0 ^ 2) / q` -/

private lemma purifiedDist_pauliBExt_XZ_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {m' : ℕ} (ρ' : DensityMatrix (2 * m')) :
    let UX : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ := kronMat (pauliMat 1) 1
    let UZ : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ := kronMat (pauliMat 2) 1
    let d0 := max (purifiedDist ρ'.mat (UX * ρ'.mat * UX)) (purifiedDist ρ'.mat (UZ * ρ'.mat * UZ))
    let ρB_mat := pauliBExt (bb84Law q) m' ρ'.mat
    purifiedDist ρB_mat (UX * ρB_mat * UX) ≤ d0 ∧ purifiedDist ρB_mat (UZ * ρB_mat * UZ) ≤ d0 := by
  intro UX UZ d0 ρB_mat
  have hUX_H : UX.IsHermitian := kronMat_isHermitian (pauliMat_isHermitian 1) Matrix.isHermitian_one
  have hUZ_H : UZ.IsHermitian := kronMat_isHermitian (pauliMat_isHermitian 2) Matrix.isHermitian_one
  have hUX_2 : UX * UX = 1 := by
    dsimp [UX]; rw [kronMat_mul, pauliMat_mul_self, Matrix.mul_one, kronMat_one]
  have hUZ_2 : UZ * UZ = 1 := by
    dsimp [UZ]; rw [kronMat_mul, pauliMat_mul_self, Matrix.mul_one, kronMat_one]
  have hUX_U : UXᴴ * UX = 1 := by rw [hUX_H.eq, hUX_2]
  have hUZ_U : UZᴴ * UZ = 1 := by rw [hUZ_H.eq, hUZ_2]
  have hcomm_XZ : ∀ M : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ,
      UZ * (UX * M * UX) * UZ = UX * (UZ * M * UZ) * UX := pauli_XZ_comm
  let MXq := ((1 - q : ℝ) : ℂ) • ρ'.mat + (q : ℂ) • (UX * ρ'.mat * UX)
  have hUX_psd : (UX * ρ'.mat * UX).PosSemidef := by
    have := ρ'.posSemidef.mul_mul_conjTranspose_same UX; rwa [hUX_H.eq] at this
  have hUZ_psd : (UZ * ρ'.mat * UZ).PosSemidef := by
    have := ρ'.posSemidef.mul_mul_conjTranspose_same UZ; rwa [hUZ_H.eq] at this
  have hMXq_psd : MXq.PosSemidef :=
    (ρ'.posSemidef.smul (ofReal_nonneg_C (by linarith))).add (hUX_psd.smul (ofReal_nonneg_C hq0.le))
  have hB_eq : ρB_mat = ((1 - q : ℝ) : ℂ) • MXq + (q : ℂ) • (UZ * MXq * UZ) :=
    pauliBExt_bb84_factor q m' ρ'.mat
  constructor
  · have h1 : rootFidelity ρ'.mat (UX * ρ'.mat * UX) ≤ rootFidelity ρB_mat (UX * ρB_mat * UX) := by
      have hf1 := rootFidelity_le_unitaryMix ρ'.posSemidef hUX_psd hUX_U hq0.le (by linarith)
      rw [hUX_H.eq] at hf1
      have hUX_MXq : UX * MXq * UX = ((1 - q : ℝ) : ℂ) • (UX * ρ'.mat * UX) + (q : ℂ) • (UX * (UX * ρ'.mat * UX) * UX) := by
        dsimp [MXq]; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [← hUX_MXq] at hf1
      have hf2 := rootFidelity_le_unitaryMix hMXq_psd (by have := hMXq_psd.mul_mul_conjTranspose_same UX; rwa [hUX_H.eq] at this)
        hUZ_U hq0.le (by linarith)
      rw [hUZ_H.eq] at hf2
      have hUX_B : UX * ρB_mat * UX = ((1 - q : ℝ) : ℂ) • (UX * MXq * UX) + (q : ℂ) • (UZ * (UX * MXq * UX) * UZ) := by
        rw [hB_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← hcomm_XZ]
      rw [hUX_B, hB_eq]
      exact hf1.trans hf2
    have hF_nn := (rootFidelity_bounds ρ' ⟨UX * ρ'.mat * UX, hUX_psd,
      by rw [Matrix.trace_mul_cycle, hUX_2, Matrix.one_mul, ρ'.trace_one]⟩).1
    exact (Real.sqrt_le_sqrt (max_le_max_right 0 (by nlinarith))).trans (le_max_left _ _)
  · have h1 : rootFidelity ρ'.mat (UZ * ρ'.mat * UZ) ≤ rootFidelity ρB_mat (UZ * ρB_mat * UZ) := by
      have hf1 := rootFidelity_le_unitaryMix ρ'.posSemidef hUZ_psd hUX_U hq0.le (by linarith)
      rw [hUX_H.eq] at hf1
      have hUZ_MXq : UZ * MXq * UZ = ((1 - q : ℝ) : ℂ) • (UZ * ρ'.mat * UZ) + (q : ℂ) • (UX * (UZ * ρ'.mat * UZ) * UX) := by
        dsimp [MXq]; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm_XZ]
      rw [← hUZ_MXq] at hf1
      have hf2 := rootFidelity_le_unitaryMix hMXq_psd (by have := hMXq_psd.mul_mul_conjTranspose_same UZ; rwa [hUZ_H.eq] at this)
        hUZ_U hq0.le (by linarith)
      rw [hUZ_H.eq] at hf2
      have hUZ_B : UZ * ρB_mat * UZ = ((1 - q : ℝ) : ℂ) • (UZ * MXq * UZ) + (q : ℂ) • (UZ * (UZ * MXq * UZ) * UZ) := by
        rw [hB_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hUZ_B, hB_eq]
      exact hf1.trans hf2
    have hF_nn := (rootFidelity_bounds ρ' ⟨UZ * ρ'.mat * UZ, hUZ_psd,
      by rw [Matrix.trace_mul_cycle, hUZ_2, Matrix.one_mul, ρ'.trace_one]⟩).1
    exact (Real.sqrt_le_sqrt (max_le_max_right 0 (by nlinarith))).trans (le_max_right _ _)

private theorem localDivB_le_binEntNat_div_q (hDPI : PartialTraceDPI)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {m' : ℕ} (hm' : 0 < m') (ρ' : DensityMatrix (2 * m'))
    (hσ'_pd : (partialTraceA ρ'.mat).PosDef) :
    let UX : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ := kronMat (pauliMat 1) 1
    let UZ : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ := kronMat (pauliMat 2) 1
    let d0 := max (purifiedDist ρ'.mat (UX * ρ'.mat * UX)) (purifiedDist ρ'.mat (UZ * ρ'.mat * UZ))
    localDivB (bb84Law q) m' ρ' ≤ binEntNat (q * d0 ^ 2) / q := by
  intro UX UZ d0
  have hp_nn : ∀ i, 0 ≤ bb84Law q i := bb84Law_nonneg hq0.le (by linarith)
  have hUX_H : UX.IsHermitian := kronMat_isHermitian (pauliMat_isHermitian 1) Matrix.isHermitian_one
  have hUZ_H : UZ.IsHermitian := kronMat_isHermitian (pauliMat_isHermitian 2) Matrix.isHermitian_one
  have hUX_2 : UX * UX = 1 := by
    dsimp [UX]; rw [kronMat_mul, pauliMat_mul_self, Matrix.mul_one, kronMat_one]
  have hUZ_2 : UZ * UZ = 1 := by
    dsimp [UZ]; rw [kronMat_mul, pauliMat_mul_self, Matrix.mul_one, kronMat_one]
  have hUX_U : UXᴴ * UX = 1 := by rw [hUX_H.eq, hUX_2]
  have hcomm_XZ : ∀ M : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ,
      UZ * (UX * M * UX) * UZ = UX * (UZ * M * UZ) * UX := pauli_XZ_comm
  have hd0_nn : 0 ≤ d0 := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hd0_le1 : d0 ≤ 1 := by
    have hX1 : purifiedDist ρ'.mat (UX * ρ'.mat * UX) ≤ 1 :=
      Real.sqrt_le_one.mpr (max_le (by nlinarith [sq_nonneg (rootFidelity ρ'.mat (UX * ρ'.mat * UX))]) (by norm_num))
    have hZ1 : purifiedDist ρ'.mat (UZ * ρ'.mat * UZ) ≤ 1 :=
      Real.sqrt_le_one.mpr (max_le (by nlinarith [sq_nonneg (rootFidelity ρ'.mat (UZ * ρ'.mat * UZ))]) (by norm_num))
    exact max_le hX1 hZ1
  have htrB : (pauliBExt (bb84Law q) m' ρ'.mat).trace = 1 := by
    rw [← channelLeftExt_pauliB (bb84Law q) hp_nn (bb84Law_sum q), channelLeftExt_trace, ρ'.trace_one]
  have hDB_eq_S : localDivB (bb84Law q) m' ρ' =
      -vnEntropyNat (pauliBExt (bb84Law q) m' ρ'.mat) + vnEntropyNat (partialTraceA ρ'.mat) + Real.log 2 := by
    have h := relEntropyNat_kron_maxMixed2_eq hm' (pauliBExt_posSemidef hp_nn ρ'.posSemidef) htrB
    rw [partialTraceA_pauliBExt_bb84 hm'] at h; exact h
  let ρB : DensityMatrix (2 * m') := ⟨pauliBExt (bb84Law q) m' ρ'.mat, pauliBExt_posSemidef hp_nn ρ'.posSemidef, htrB⟩
  have htwirl_eq : pauliBExt (bb84Law (1 / 2)) m' ρB.mat = kronMat maxMixed2 (partialTraceA ρ'.mat) := by
    have h1 := pauliBExt_sub_target_eq (bb84Law_sum (1 / 2)) ρB.mat
    have hmult0 : ∀ k : Fin 3, pauliMultiplier (bb84Law (1 / 2)) k.succ = 0 := by
      intro k; fin_cases k <;> simp [pauliMultiplier, bb84Law] <;> norm_num
    simp only [hmult0, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero] at h1
    rw [sub_eq_zero] at h1
    rwa [partialTraceA_pauliBExt_bb84 hm'] at h1
  have hS_twirl : vnEntropyNat (kronMat maxMixed2 (partialTraceA ρ'.mat)) =
      vnEntropyNat (partialTraceA ρ'.mat) + Real.log 2 := by
    have htr_pt : (partialTraceA ρ'.mat).trace = 1 := by
      rw [← ρ'.trace_one]; simp only [partialTraceA, Matrix.trace, Matrix.diag, Matrix.of_apply]
      rw [Finset.sum_comm, ← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := m')) (fun idx => ρ'.mat idx idx),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1 <;> (ext; simp [finProdFinEquiv]; ring)
    have h1 := relEntropyNat_kron_maxMixed2_eq hm'
      (kronMat_posSemidef maxMixed2_posSemidef (partialTraceA_posSemidef ρ'.posSemidef))
      (by rw [kronMat_trace, show maxMixed2.trace = 1 by simp [maxMixed2, Matrix.trace, Matrix.diag], htr_pt, mul_one])
    rw [partialTraceA_kron_maxMixed2 hm'] at h1
    have hpd : (kronMat maxMixed2 (partialTraceA ρ'.mat)).PosDef := by
      have hmax_pd : maxMixed2.PosDef := by
        have : maxMixed2 = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
        rw [this]; exact Matrix.PosDef.one.smul (by norm_num)
      exact kronMat_posDef hmax_pd hσ'_pd
    rw [relEntropyNat_self hpd] at h1
    linarith
  obtain ⟨hPB_X, hPB_Z⟩ := purifiedDist_pauliBExt_XZ_le hq0 hq1 ρ'
  let MXB_mat := ((1 - 1 / 2 : ℝ) : ℂ) • ρB.mat + ((1 / 2 : ℝ) : ℂ) • (UX * ρB.mat * UX)
  have hUX_ρB_psd : (UX * ρB.mat * UX).PosSemidef := by
    have := ρB.posSemidef.mul_mul_conjTranspose_same UX; rwa [hUX_H.eq] at this
  have hMXB_psd : MXB_mat.PosSemidef :=
    (ρB.posSemidef.smul (ofReal_nonneg_C (by norm_num))).add (hUX_ρB_psd.smul (ofReal_nonneg_C (by norm_num)))
  have hMXB_tr : MXB_mat.trace = 1 := by
    dsimp [MXB_mat]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_mul_cycle, hUX_2, Matrix.one_mul, ρB.trace_one]; norm_num
  let MXB : DensityMatrix (2 * m') := ⟨MXB_mat, hMXB_psd, hMXB_tr⟩
  have hst1 := entropy_increase_unitaryMix hDPI (Nat.mul_pos (by norm_num) hm') ρB hUX_H hUX_2 (by norm_num) le_rfl
  have hst2 := entropy_increase_unitaryMix hDPI (Nat.mul_pos (by norm_num) hm') MXB hUZ_H hUZ_2 (by norm_num) le_rfl
  dsimp only at hst1 hst2
  have htwirl_eq' : ((1 - 1 / 2 : ℝ) : ℂ) • MXB.mat + ((1 / 2 : ℝ) : ℂ) • (UZ * MXB.mat * UZ) =
      kronMat maxMixed2 (partialTraceA ρ'.mat) := by
    rw [← htwirl_eq]; exact (pauliBExt_bb84_factor (1 / 2) m' ρB.mat).symm
  have hP_MXB_Z : purifiedDist MXB.mat (UZ * MXB.mat * UZ) ≤ d0 := by
    have hUZ_MXB : UZ * MXB.mat * UZ = ((1 - 1 / 2 : ℝ) : ℂ) • (UZ * ρB.mat * UZ) +
        ((1 / 2 : ℝ) : ℂ) • (UX * (UZ * ρB.mat * UZ) * UX) := by
      dsimp [MXB, MXB_mat]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm_XZ]
    have hf := rootFidelity_le_unitaryMix (u := 1 / 2) ρB.posSemidef
      (by have := ρB.posSemidef.mul_mul_conjTranspose_same UZ; rwa [hUZ_H.eq] at this)
      hUX_U (by norm_num) (by norm_num)
    have hF_nn := (rootFidelity_bounds ρB ⟨UZ * ρB.mat * UZ,
      by have := ρB.posSemidef.mul_mul_conjTranspose_same UZ; rwa [hUZ_H.eq] at this,
      by rw [Matrix.trace_mul_cycle, hUZ_2, Matrix.one_mul, ρB.trace_one]⟩).1
    rw [hUZ_MXB]
    have hf' : rootFidelity ρB.mat (UZ * ρB.mat * UZ) ≤ rootFidelity MXB.mat
        (((1 - 1 / 2 : ℝ) : ℂ) • (UZ * ρB.mat * UZ) + ((1 / 2 : ℝ) : ℂ) • (UX * (UZ * ρB.mat * UZ) * UX)) := by
      simpa [hUX_H.eq, MXB, MXB_mat] using hf
    exact (Real.sqrt_le_sqrt (max_le_max_right 0 (by nlinarith))).trans hPB_Z
  have hd0_half : d0 ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  have hm1_le : (1 / 2) * purifiedDist ρB.mat (UX * ρB.mat * UX) ^ 2 ≤ d0 ^ 2 / 2 := by
    have h : purifiedDist ρB.mat (UX * ρB.mat * UX) ^ 2 ≤ d0 ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hPB_X 2
    linarith
  have hm2_le : (1 / 2) * purifiedDist MXB.mat (UZ * MXB.mat * UZ) ^ 2 ≤ d0 ^ 2 / 2 := by
    have h : purifiedDist MXB.mat (UZ * MXB.mat * UZ) ^ 2 ≤ d0 ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hP_MXB_Z 2
    linarith
  have hm1 : binEntNat ((1 / 2) * purifiedDist ρB.mat (UX * ρB.mat * UX) ^ 2) ≤ binEntNat (d0 ^ 2 / 2) :=
    binEntNat_mono_half ⟨by positivity, hm1_le.trans hd0_half⟩ ⟨by positivity, hd0_half⟩ hm1_le
  have hm2 : binEntNat ((1 / 2) * purifiedDist MXB.mat (UZ * MXB.mat * UZ) ^ 2) ≤ binEntNat (d0 ^ 2 / 2) :=
    binEntNat_mono_half ⟨by positivity, hm2_le.trans hd0_half⟩ ⟨by positivity, hd0_half⟩ hm2_le
  rw [htwirl_eq', hS_twirl] at hst2
  dsimp only [MXB, MXB_mat, ρB] at hst1 hst2 hm1 hm2
  have hDB_le_half : localDivB (bb84Law q) m' ρ' ≤ 2 * binEntNat (d0 ^ 2 / 2) := by linarith
  have hconc := binEntNat_scale_concavity (by linarith : 0 ≤ 2 * q) (by linarith : 2 * q ≤ 1)
    (by positivity : 0 ≤ d0 ^ 2 / 2) (by nlinarith : d0 ^ 2 / 2 ≤ 1)
  have hmul : 2 * q * (d0 ^ 2 / 2) = q * d0 ^ 2 := by ring
  rw [hmul] at hconc
  rw [le_div_iff₀ hq0]
  have hqDB := mul_le_mul_of_nonneg_left hDB_le_half hq0.le
  linarith

/-! ### Part B1: Strict positivity of `rootFidelity ρ' (pauliBExt (bb84Law ut) m' ρ')` for `ut < 1` -/

private lemma rootFidelity_bb84_pos {ut : ℝ} (hut0 : 0 ≤ ut) (hut1 : ut < 1)
    {m' : ℕ} (hm' : 0 < m') (ρ' : DensityMatrix (2 * m')) :
    0 < rootFidelity ρ'.mat (pauliBExt (bb84Law ut) m' ρ'.mat) := by
  have h1ut_pos : 0 < 1 - ut := by linarith
  let Tρ_mat := pauliBExt (bb84Law ut) m' ρ'.mat
  have hTρ_psd : Tρ_mat.PosSemidef := pauliBExt_posSemidef (bb84Law_nonneg hut0 hut1.le) ρ'.posSemidef
  have hTρ_tr : Tρ_mat.trace = 1 := by
    dsimp [Tρ_mat]
    rw [← channelLeftExt_pauliB (bb84Law ut) (bb84Law_nonneg hut0 hut1.le) (bb84Law_sum _),
      channelLeftExt_trace, ρ'.trace_one]
  let Tρ : DensityMatrix (2 * m') := ⟨Tρ_mat, hTρ_psd, hTρ_tr⟩
  have hF_bd := rootFidelity_bounds ρ' Tρ
  by_contra hle0
  have hF_eq0 : rootFidelity ρ'.mat Tρ.mat = 0 := le_antisymm (not_lt.mp hle0) hF_bd.1
  have hM_psd : (matSqrt ρ'.mat * Tρ.mat * matSqrt ρ'.mat).PosSemidef := by
    have := Tρ.posSemidef.mul_mul_conjTranspose_same (matSqrt ρ'.mat)
    rwa [(matSqrt_isHermitian ρ'.posSemidef).eq] at this
  have hS_psd := matSqrt_posSemidef hM_psd
  have hS_tr : (matSqrt (matSqrt ρ'.mat * Tρ.mat * matSqrt ρ'.mat)).trace.re = 0 := by
    have h := congrArg Complex.re (rootFidelity_eq_trace_matSqrt ρ'.posSemidef Tρ.posSemidef)
    simp only [Complex.ofReal_re] at h
    rw [h, hF_eq0]
  have hS_zero : matSqrt (matSqrt ρ'.mat * Tρ.mat * matSqrt ρ'.mat) = 0 := by
    have hSH := hS_psd.isHermitian
    have hsum0 : ∑ i, hSH.eigenvalues i = 0 := by
      have := congrArg Complex.re hSH.trace_eq_sum_eigenvalues
      rw [Complex.re_sum] at this
      simp at this; linarith
    have heig0 : ∀ i, hSH.eigenvalues i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hS_psd.eigenvalues_nonneg j).mp hsum0 i (Finset.mem_univ i)
    have hspec := hSH.spectral_theorem
    have hdiag0 : Matrix.diagonal (RCLike.ofReal ∘ hSH.eigenvalues) = (0 : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ) := by
      ext i j; by_cases h : i = j <;> simp [h, heig0]
    rw [hdiag0, map_zero] at hspec; exact hspec
  have hM_zero : matSqrt ρ'.mat * Tρ.mat * matSqrt ρ'.mat = 0 := by
    rw [← matSqrt_mul_self hM_psd, hS_zero, Matrix.zero_mul]
  have htr0 : (Tρ.mat * ρ'.mat).trace.re = 0 := by
    have h1 : (Tρ.mat * ρ'.mat).trace = (matSqrt ρ'.mat * Tρ.mat * matSqrt ρ'.mat).trace := by
      rw [Matrix.trace_mul_cycle, matSqrt_mul_self ρ'.posSemidef, Matrix.trace_mul_comm]
    rw [h1, hM_zero, Matrix.trace_zero, Complex.zero_re]
  have hT_ge : (Tρ.mat - (((1 - ut) ^ 2 : ℝ) : ℂ) • ρ'.mat).PosSemidef := by
    have hI : kronMat (pauliMat 0) (1 : Matrix (Fin m') (Fin m') ℂ) = 1 := by
      simpa [pauliMat, pauliI] using kronMat_one 2 m'
    have hterm_psd : ∀ i : Fin 4, (kronMat (pauliMat i) (1 : Matrix (Fin m') (Fin m') ℂ) * ρ'.mat *
        kronMat (pauliMat i) (1 : Matrix (Fin m') (Fin m') ℂ)).PosSemidef := fun i => by
      have hH : (kronMat (pauliMat i) (1 : Matrix (Fin m') (Fin m') ℂ)).IsHermitian :=
        kronMat_isHermitian (pauliMat_isHermitian i) Matrix.isHermitian_one
      have := ρ'.posSemidef.mul_mul_conjTranspose_same (kronMat (pauliMat i) (1 : Matrix (Fin m') (Fin m') ℂ))
      rwa [hH.eq] at this
    have hsimp : Tρ.mat - (((1 - ut) ^ 2 : ℝ) : ℂ) • ρ'.mat =
        ((ut * (1 - ut) : ℝ) : ℂ) • (kronMat (pauliMat 1) 1 * ρ'.mat * kronMat (pauliMat 1) 1) +
        ((ut * (1 - ut) : ℝ) : ℂ) • (kronMat (pauliMat 2) 1 * ρ'.mat * kronMat (pauliMat 2) 1) +
        ((ut ^ 2 : ℝ) : ℂ) • (kronMat (pauliMat 3) 1 * ρ'.mat * kronMat (pauliMat 3) 1) := by
      dsimp [Tρ, Tρ_mat, pauliBExt, bb84Law]
      rw [Fin.sum_univ_four, hI, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hsimp]
    exact (((hterm_psd 1).smul (ofReal_nonneg_C (mul_nonneg hut0 h1ut_pos.le))).add
      ((hterm_psd 2).smul (ofReal_nonneg_C (mul_nonneg hut0 h1ut_pos.le)))).add
      ((hterm_psd 3).smul (ofReal_nonneg_C (sq_nonneg ut)))
  have htr_ge : (1 - ut) ^ 2 * ((ρ'.mat * ρ'.mat).trace).re ≤ (Tρ.mat * ρ'.mat).trace.re := by
    have hdiff : ((Tρ.mat - (((1 - ut) ^ 2 : ℝ) : ℂ) • ρ'.mat) * ρ'.mat).trace.re ≥ 0 := by
      have h1 : ((Tρ.mat - (((1 - ut) ^ 2 : ℝ) : ℂ) • ρ'.mat) * ρ'.mat).trace =
          (matSqrt ρ'.mat * (Tρ.mat - (((1 - ut) ^ 2 : ℝ) : ℂ) • ρ'.mat) * matSqrt ρ'.mat).trace := by
        rw [Matrix.trace_mul_cycle, matSqrt_mul_self ρ'.posSemidef, Matrix.trace_mul_comm]
      rw [h1]
      have hpsd' : (matSqrt ρ'.mat * (Tρ.mat - (((1 - ut) ^ 2 : ℝ) : ℂ) • ρ'.mat) * matSqrt ρ'.mat).PosSemidef := by
        have := hT_ge.mul_mul_conjTranspose_same (matSqrt ρ'.mat)
        rwa [(matSqrt_isHermitian ρ'.posSemidef).eq] at this
      have hre := congrArg Complex.re hpsd'.isHermitian.trace_eq_sum_eigenvalues
      rw [hre, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by simpa using hpsd'.eigenvalues_nonneg i
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hdiff
    linarith
  have htr_sq_pos : 0 < ((ρ'.mat * ρ'.mat).trace).re := by
    have hH := ρ'.posSemidef.isHermitian
    have htr1 : ∑ i : Fin (2 * m'), hH.eigenvalues i = 1 := by
      have := congrArg Complex.re hH.trace_eq_sum_eigenvalues
      rw [ρ'.trace_one, Complex.one_re, Complex.re_sum] at this
      simp at this; exact this.symm
    have htr2 : ((ρ'.mat * ρ'.mat).trace).re = ∑ i : Fin (2 * m'), hH.eigenvalues i ^ 2 := by
      let U := (hH.eigenvectorUnitary : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ)
      have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
      have hspec : ρ'.mat = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
          RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
      have h2 : (ρ'.mat * ρ'.mat).trace = (Matrix.diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ))).trace := by
        calc (ρ'.mat * ρ'.mat).trace
            = (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ).trace := by
              conv_lhs => rw [hspec]
              simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
              Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))).trace := by
              rw [hU', Matrix.mul_one, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU', Matrix.one_mul]
          _ = _ := by congr 1; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; push_cast; ring
      rw [h2, Matrix.trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    rw [htr2]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 * m')))
      (fun _ => (1 : ℝ)) hH.eigenvalues
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, htr1] at hcs
    have h2m : (0 : ℝ) < (2 * m' : ℝ) := by positivity
    nlinarith
  have hpos : 0 < (1 - ut) ^ 2 * ((ρ'.mat * ρ'.mat).trace).re :=
    mul_pos (sq_pos_of_pos h1ut_pos) htr_sq_pos
  linarith

/-! ### Part B2: Junge et al. recovery lower bound on `D_id - D_E` -/

private theorem proposition1_recovery_bound (hJunge : JungeRecoveryIneq)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {m' : ℕ} (hm' : 0 < m') (ρ' : DensityMatrix (2 * m'))
    (hσ'_pd : (partialTraceA ρ'.mat).PosDef) :
    let UX : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ := kronMat (pauliMat 1) 1
    let UZ : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ := kronMat (pauliMat 2) 1
    let d0 := max (purifiedDist ρ'.mat (UX * ρ'.mat * UX)) (purifiedDist ρ'.mat (UZ * ρ'.mat * UZ))
    let c := 2 * Real.sqrt (q * (1 - q))
    let D_id := relEntropyNat ρ'.mat (kronMat maxMixed2 (partialTraceA ρ'.mat))
    let D_E := localDivE (bb84Law q) m' ρ'
    (1 - c) ^ 2 * d0 ^ 2 / 4 ≤ D_id - D_E := by
  intro UX UZ d0 c D_id D_E
  have hUX_H : UX.IsHermitian := kronMat_isHermitian (pauliMat_isHermitian 1) Matrix.isHermitian_one
  have hUZ_H : UZ.IsHermitian := kronMat_isHermitian (pauliMat_isHermitian 2) Matrix.isHermitian_one
  have hUX_2 : UX * UX = 1 := by
    dsimp [UX]; rw [kronMat_mul, pauliMat_mul_self, Matrix.mul_one, kronMat_one]
  have hUZ_2 : UZ * UZ = 1 := by
    dsimp [UZ]; rw [kronMat_mul, pauliMat_mul_self, Matrix.mul_one, kronMat_one]
  have hUX_U : UXᴴ * UX = 1 := by rw [hUX_H.eq, hUX_2]
  have hUZ_U : UZᴴ * UZ = 1 := by rw [hUZ_H.eq, hUZ_2]
  have hcomm_XZ : ∀ M : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ,
      UZ * (UX * M * UX) * UZ = UX * (UZ * M * UZ) * UX := pauli_XZ_comm
  obtain ⟨t, ht⟩ := hJunge hq0 hq1 ρ' hσ'_pd
  set ut : ℝ := (1 - c * Real.cos (t * Real.log ((1 - q) / q))) / 2
  have hc_nn : 0 ≤ c := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hc_lt1 : c < 1 := by
    dsimp [c]
    have h1 : 4 * (q * (1 - q)) < 1 := by nlinarith
    have h2 : (2 * Real.sqrt (q * (1 - q))) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith), one_pow]; linarith
    nlinarith [Real.sqrt_nonneg (q * (1 - q))]
  have hut0 : 0 ≤ ut := by
    dsimp [ut]; have := Real.cos_le_one (t * Real.log ((1 - q) / q)); nlinarith
  have hut1_lt : ut < 1 := by
    dsimp [ut]; have := Real.neg_one_le_cos (t * Real.log ((1 - q) / q)); nlinarith
  have hut1 : ut ≤ 1 := hut1_lt.le
  have habs_ut : |1 - 2 * ut| ≤ c := by
    have h1 : 1 - 2 * ut = c * Real.cos (t * Real.log ((1 - q) / q)) := by dsimp [ut]; ring
    rw [h1, abs_mul, abs_of_nonneg hc_nn]
    exact mul_le_of_le_one_right hc_nn (Real.abs_cos_le_one _)
  have hrot_eq : rotatedPetzBB84Law q t = bb84Law ut := rfl
  let Tρ_mat := pauliBExt (rotatedPetzBB84Law q t) m' ρ'.mat
  have hTρ_psd : Tρ_mat.PosSemidef := pauliBExt_posSemidef (bb84Law_nonneg hut0 hut1) ρ'.posSemidef
  have hTρ_tr : Tρ_mat.trace = 1 := by
    dsimp [Tρ_mat]
    rw [← channelLeftExt_pauliB (rotatedPetzBB84Law q t) (bb84Law_nonneg hut0 hut1) (bb84Law_sum _),
      channelLeftExt_trace, ρ'.trace_one]
  let Tρ : DensityMatrix (2 * m') := ⟨Tρ_mat, hTρ_psd, hTρ_tr⟩
  -- Contraction: d0 ≤ 2 P(ρ', Tρ) + c * d0!
  have hd0_le : d0 ≤ 2 * purifiedDist ρ'.mat Tρ.mat + c * d0 := by
    have hforU : ∀ (U : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ),
        U = UX ∨ U = UZ →
        purifiedDist ρ'.mat (U * ρ'.mat * U) ≤ 2 * purifiedDist ρ'.mat Tρ.mat + c * d0 := by
      intro U hU
      have hUH : U.IsHermitian := by rcases hU with rfl | rfl; exact hUX_H; exact hUZ_H
      have hU2 : U * U = 1 := by rcases hU with rfl | rfl; exact hUX_2; exact hUZ_2
      have hUU : Uᴴ * U = 1 := by rw [hUH.eq, hU2]
      let Uρ : DensityMatrix (2 * m') := ⟨U * ρ'.mat * U,
        by have := ρ'.posSemidef.mul_mul_conjTranspose_same U; rwa [hUH.eq] at this,
        by rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, ρ'.trace_one]⟩
      let UTρ : DensityMatrix (2 * m') := ⟨U * Tρ.mat * U,
        by have := Tρ.posSemidef.mul_mul_conjTranspose_same U; rwa [hUH.eq] at this,
        by rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Tρ.trace_one]⟩
      have htri1 := purifiedDist_triangle ρ' Tρ Uρ
      have htri2 := purifiedDist_triangle Tρ UTρ Uρ
      have hU_inv : purifiedDist UTρ.mat Uρ.mat = purifiedDist Tρ.mat ρ'.mat := by
        unfold purifiedDist
        have := rootFidelity_unitary_conj hUU Tρ.posSemidef ρ'.posSemidef
        simpa [UTρ, Uρ, hUH.eq] using congrArg (fun x => Real.sqrt (max (1 - x ^ 2) 0)) this
      have hsym : purifiedDist Tρ.mat ρ'.mat = purifiedDist ρ'.mat Tρ.mat := by
        unfold purifiedDist; rw [rootFidelity_symm Tρ.posSemidef ρ'.posSemidef]
      have hcontr_T : purifiedDist Tρ.mat UTρ.mat ≤ c * d0 := by
        let MXt_mat := ((1 - ut : ℝ) : ℂ) • ρ'.mat + (ut : ℂ) • (UX * ρ'.mat * UX)
        have hUX_ρ_psd : (UX * ρ'.mat * UX).PosSemidef := by
          have := ρ'.posSemidef.mul_mul_conjTranspose_same UX; rwa [hUX_H.eq] at this
        have hMXt_psd : MXt_mat.PosSemidef :=
          (ρ'.posSemidef.smul (ofReal_nonneg_C (by linarith))).add (hUX_ρ_psd.smul (ofReal_nonneg_C hut0))
        have hMXt_tr : MXt_mat.trace = 1 := by
          dsimp [MXt_mat]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
            Matrix.trace_mul_cycle, hUX_2, Matrix.one_mul, ρ'.trace_one]; simp
        let MXt : DensityMatrix (2 * m') := ⟨MXt_mat, hMXt_psd, hMXt_tr⟩
        have hT_eq : Tρ.mat = ((1 - ut : ℝ) : ℂ) • MXt.mat + (ut : ℂ) • (UZ * MXt.mat * UZ) := by
          dsimp [Tρ, Tρ_mat]; rw [hrot_eq]
          exact pauliBExt_bb84_factor ut m' ρ'.mat
        have hsmul : ∀ (r : ℝ) (M : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ), (r : ℂ) • M = r • M := fun r M => by
          ext i j; simp [Complex.real_smul]
        rcases hU with rfl | rfl
        · have hc1 := purifiedDist_flip_contraction ρ' hUX_H hUX_2 hut0 hut1
          have hUX_T : UTρ.mat = ((1 - ut : ℝ) : ℂ) • (UX * MXt.mat * UX) +
              (ut : ℂ) • (UZ * (UX * MXt.mat * UX) * UZ) := by
            dsimp [UTρ]; rw [hT_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.smul_mul, ← hcomm_XZ]
            simp only [hsmul]
          have hf2 := rootFidelity_le_unitaryMix MXt.posSemidef
            (by have := MXt.posSemidef.mul_mul_conjTranspose_same UX; rwa [hUX_H.eq] at this)
            hUZ_U hut0 hut1
          have hF_nn := (rootFidelity_bounds MXt ⟨UX * MXt.mat * UX,
            by have := MXt.posSemidef.mul_mul_conjTranspose_same UX; rwa [hUX_H.eq] at this,
            by rw [Matrix.trace_mul_cycle, hUX_2, Matrix.one_mul, MXt.trace_one]⟩).1
          have hc2 : purifiedDist Tρ.mat UTρ.mat ≤ purifiedDist MXt.mat (UX * MXt.mat * UX) := by
            unfold purifiedDist; rw [hT_eq, hUX_T]
            have hf2' : rootFidelity MXt.mat (UX * MXt.mat * UX) ≤
                rootFidelity (((1 - ut : ℝ) : ℂ) • MXt.mat + (ut : ℂ) • (UZ * MXt.mat * UZ))
                             (((1 - ut : ℝ) : ℂ) • (UX * MXt.mat * UX) + (ut : ℂ) • (UZ * (UX * MXt.mat * UX) * UZ)) := by
              simpa [hUZ_H.eq, hsmul] using hf2
            exact Real.sqrt_le_sqrt (max_le_max_right 0 (by nlinarith))
          exact hc2.trans (hc1.trans (mul_le_mul habs_ut (le_max_left _ _) (Real.sqrt_nonneg _) hc_nn))
        · have hc2 := purifiedDist_flip_contraction MXt hUZ_H hUZ_2 hut0 hut1
          have hUZ_MXt : UZ * MXt.mat * UZ = ((1 - ut : ℝ) : ℂ) • (UZ * ρ'.mat * UZ) +
              (ut : ℂ) • (UX * (UZ * ρ'.mat * UZ) * UX) := by
            dsimp [MXt, MXt_mat]
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm_XZ]
          have hf1 := rootFidelity_le_unitaryMix ρ'.posSemidef
            (by have := ρ'.posSemidef.mul_mul_conjTranspose_same UZ; rwa [hUZ_H.eq] at this)
            hUX_U hut0 hut1
          have hF_nn := (rootFidelity_bounds ρ' ⟨UZ * ρ'.mat * UZ,
            by have := ρ'.posSemidef.mul_mul_conjTranspose_same UZ; rwa [hUZ_H.eq] at this,
            by rw [Matrix.trace_mul_cycle, hUZ_2, Matrix.one_mul, ρ'.trace_one]⟩).1
          have hc1 : purifiedDist MXt.mat (UZ * MXt.mat * UZ) ≤ purifiedDist ρ'.mat (UZ * ρ'.mat * UZ) := by
            unfold purifiedDist; rw [hUZ_MXt]
            have hf1' : rootFidelity ρ'.mat (UZ * ρ'.mat * UZ) ≤
                rootFidelity MXt.mat (((1 - ut : ℝ) : ℂ) • (UZ * ρ'.mat * UZ) + (ut : ℂ) • (UX * (UZ * ρ'.mat * UZ) * UX)) := by
              simpa [hUX_H.eq, MXt, MXt_mat, hsmul] using hf1
            exact Real.sqrt_le_sqrt (max_le_max_right 0 (by nlinarith))
          have hT_eq' : purifiedDist Tρ.mat UTρ.mat =
              purifiedDist (((1 - ut : ℝ) : ℂ) • MXt.mat + (ut : ℂ) • (UZ * MXt.mat * UZ))
                (UZ * (((1 - ut : ℝ) : ℂ) • MXt.mat + (ut : ℂ) • (UZ * MXt.mat * UZ)) * UZ) := by
            dsimp [UTρ]; rw [hT_eq]
            simp only [hsmul]
          rw [hT_eq']
          exact hc2.trans (mul_le_mul habs_ut (hc1.trans (le_max_right _ _)) (Real.sqrt_nonneg _) hc_nn)
      linarith
    exact max_le (hforU UX (Or.inl rfl)) (hforU UZ (Or.inr rfl))
  have hF_bd := rootFidelity_bounds ρ' Tρ
  have hd0_nn : 0 ≤ d0 := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hP_ge : (1 - c) * d0 / 2 ≤ purifiedDist ρ'.mat Tρ.mat := by linarith
  have hP_sq_ge : (1 - c) ^ 2 * d0 ^ 2 / 4 ≤ 1 - rootFidelity ρ'.mat Tρ.mat ^ 2 := by
    have h1 : ((1 - c) * d0 / 2) ^ 2 ≤ purifiedDist ρ'.mat Tρ.mat ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) hP_ge 2
    dsimp [purifiedDist] at h1
    rw [max_eq_left (by nlinarith [hF_bd.1, hF_bd.2]), Real.sq_sqrt (by nlinarith [hF_bd.1, hF_bd.2])] at h1
    linarith
  have hF_pos : 0 < rootFidelity ρ'.mat Tρ.mat := by
    change 0 < rootFidelity ρ'.mat (pauliBExt (bb84Law ut) m' ρ'.mat)
    exact rootFidelity_bb84_pos hut0 hut1_lt hm' ρ'
  have hlog := neg_two_log_ge_one_sub_sq hF_pos
  have ht' : -2 * Real.log (rootFidelity ρ'.mat Tρ.mat) ≤ D_id - D_E := ht
  linarith

/-! ### Proposition 1: local, block, and capacity bounds for actual BB84 channels -/

/-- **Proposition 1 (local inequality for actual bipartite states)** (`prop:recover`):
for BB84 with `0 < q < 1/2`, `s ≥ 0`, `m > 0`, and any `ρ : DensityMatrix (2 * m)`,
`localDivE - localDivB + 2 q s localDivB ≤ 2 (1 + s) ln(1 + exp(-A / (1 + s)))`
where `c = 2 √(q(1-q))` and `A = (1 - c)^2 / (8 q)`. -/
theorem proposition1_local_actual (hDPI : PartialTraceDPI) (hJunge : JungeRecoveryIneq)
    {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (hs : 0 ≤ s)
    {m : ℕ} (hm : 0 < m) (ρ : DensityMatrix (2 * m)) :
    let c := 2 * Real.sqrt (q * (1 - q))
    let A := (1 - c) ^ 2 / (8 * q)
    localDivE (bb84Law q) m ρ - (1 - 2 * q * s) * localDivB (bb84Law q) m ρ ≤
      2 * (1 + s) * Real.log (1 + Real.exp (-A / (1 + s))) := by
  intro c A
  have hp_nn : ∀ i, 0 ≤ bb84Law q i := bb84Law_nonneg hq0.le (by linarith)
  rcases reduce_to_diag_pos_marginal hp_nn hm ρ with
    ⟨m', hm', ρ', s', hs'_pos, hs'_sum, hmarg', hDB_eq, hDE_eq⟩
  rw [hDB_eq, hDE_eq]
  have hσ'_pd : (partialTraceA ρ'.mat).PosDef := by
    rw [hmarg', Matrix.posDef_diagonal_iff]; intro j
    rw [Complex.lt_def]; exact ⟨hs'_pos j, rfl⟩
  let UX : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ := kronMat (pauliMat 1) 1
  let UZ : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ := kronMat (pauliMat 2) 1
  set d0 := max (purifiedDist ρ'.mat (UX * ρ'.mat * UX)) (purifiedDist ρ'.mat (UZ * ρ'.mat * UZ))
  have hd0_nn : 0 ≤ d0 := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hd0_le1 : d0 ≤ 1 := by
    have hX1 : purifiedDist ρ'.mat (UX * ρ'.mat * UX) ≤ 1 :=
      Real.sqrt_le_one.mpr (max_le (by nlinarith [sq_nonneg (rootFidelity ρ'.mat (UX * ρ'.mat * UX))]) (by norm_num))
    have hZ1 : purifiedDist ρ'.mat (UZ * ρ'.mat * UZ) ≤ 1 :=
      Real.sqrt_le_one.mpr (max_le (by nlinarith [sq_nonneg (rootFidelity ρ'.mat (UZ * ρ'.mat * UZ))]) (by norm_num))
    exact max_le hX1 hZ1
  have hB_diff := localDiv_diff_le_two_binEntNat hDPI hq0 hq1 hm' ρ'
  have hB_le := localDivB_le_binEntNat_div_q hDPI hq0 hq1 hm' ρ' hσ'_pd
  have hE_rec := proposition1_recovery_bound hJunge hq0 hq1 hm' ρ' hσ'_pd
  have h := proposition1_local hq0 hq1 hs hd0_nn hd0_le1 hB_diff hB_le hE_rec
  dsimp only at h
  linarith

/-- **Proposition 1 (block bound for actual `n`-qubit BB84 channels)** (`prop:recover`):
for `0 < q < 1/2`, `s ≥ 0`, and any `n`-qubit input `η : DensityMatrix (2^n)`,
`G + 2 q s L_B ≤ 2 n (1 + s) ln(1 + exp(-A / (1 + s)))`. -/
theorem proposition1_block_actual (hDPI : PartialTraceDPI) (hJunge : JungeRecoveryIneq)
    {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (hs : 0 ≤ s)
    (n : ℕ) (η : DensityMatrix (2 ^ n)) :
    let N := pauliQuantumChannel (bb84Law q) (bb84Law_nonneg hq0.le (by linarith)) (bb84Law_sum q)
    let c := 2 * Real.sqrt (q * (1 - q))
    let A := (1 - c) ^ 2 / (8 * q)
    (Real.log 2 * coherentInfoN N n η - (n : ℝ) * hashingRate (bb84Law q)) +
      (2 * q * s) * relEntropyNat (channelPowerApply N n η.mat) (maxMixedN n).mat ≤
      (n : ℝ) * (2 * (1 + s) * Real.log (1 + Real.exp (-A / (1 + s)))) :=
  lemma1_channels hDPI (bb84Law q) (bb84Law_nonneg hq0.le (by linarith)) (bb84Law_sum q)
    (by positivity)
    (fun m hm ρ => proposition1_local_actual hDPI hJunge hq0 hq1 hs hm ρ) n η

/-- **Proposition 1 (quantum capacity bound for actual BB84 channels)** (`prop:recover`):
for `0 < q < 1/2`, `(ln 2) Q(N) - R_hash ≤ 2 ln(1 + exp(-A))`. -/
theorem proposition1_capacity_actual (hDPI : PartialTraceDPI) (hJunge : JungeRecoveryIneq)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    let N := pauliQuantumChannel (bb84Law q) (bb84Law_nonneg hq0.le (by linarith)) (bb84Law_sum q)
    let c := 2 * Real.sqrt (q * (1 - q))
    let A := (1 - c) ^ 2 / (8 * q)
    Real.log 2 * quantumCapacity N - hashingRate (bb84Law q) ≤
      2 * Real.log (1 + Real.exp (-A)) := by
  intro N c A
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hU : ∀ (n : ℕ), 0 < n → ∀ (η : DensityMatrix (2 ^ n)),
      Real.log 2 * coherentInfoN N n η - (n : ℝ) * hashingRate (bb84Law q) ≤
        (n : ℝ) * (2 * Real.log (1 + Real.exp (-A))) := by
    intro n _ η
    have h := proposition1_block_actual hDPI hJunge hq0 hq1 (le_refl (0 : ℝ)) n η
    simpa using h
  have hQn_le : ∀ n : ℕ, 0 < n →
      coherentInfoRegN N n ≤ (hashingRate (bb84Law q) + 2 * Real.log (1 + Real.exp (-A))) / Real.log 2 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine csSup_le ⟨coherentInfoN N n (maxMixedN n) / (n : ℝ), maxMixedN n, rfl⟩ ?_
    rintro r ⟨η, rfl⟩
    rw [le_div_iff₀ hlog2, div_mul_eq_mul_div, div_le_iff₀ hn_pos]
    linarith [hU n hn η]
  have hQ_le : quantumCapacity N ≤
      (hashingRate (bb84Law q) + 2 * Real.log (1 + Real.exp (-A))) / Real.log 2 :=
    csSup_le ⟨coherentInfoRegN N 1, 1, Nat.one_pos, rfl⟩ (by rintro r ⟨n, hn, rfl⟩; exact hQn_le n hn)
  have hmul := mul_le_mul_of_nonneg_left hQ_le hlog2.le
  rw [mul_div_cancel₀ _ hlog2.ne'] at hmul
  linarith

end

end InfoTheory.PaperProofs.PauliHashingGap
