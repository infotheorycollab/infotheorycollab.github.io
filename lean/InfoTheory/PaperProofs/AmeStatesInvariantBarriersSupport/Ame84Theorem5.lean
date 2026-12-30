import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.Ame84DickeFormula

/-!
# Theorem 5 (`thm:ame84-barrier`): Full Three-Copy Schur–Weyl & Walled-Brauer PPT Barrier for `AME(8, 4)`

Assembles the complete operator-level Theorem 5 (`thm:ame84-barrier`) and Appendix B (`app:dicke`)
of `paper/ame-states-invariant-barriers/main.tex`:
1. Instantiates `LocalAW4` for both `ℂ[S_3]` (`s3LocalAW4`, `κ = 3`, traces `(20, 4, 40)`) and
   `B_{2,1}(4)` (`wbLocalAW4`, `κ = 15`, traces `(36, 20, 8)`).
2. Proves faithfulness of the global 8-party representations `Φ : ℂ[S_3]^{⊗ 8} → End((ℂ^4)^{⊗ 24})`
   and `Ψ : B_{2,1}(4)^{⊗ 8} → End((ℂ^4)^{⊗ 24})`.
3. Constructs the unique 8-party operator `sigma8 ∈ range Phi8` representing `L_8`, and proves
   unconditionally:
   - (1) `Tr(sigma8) = 1`, pure-state Bose symmetry `W_g * sigma8 = sigma8 * W_h = sigma8`,
     and reality `sigma8^* = sigma8 = sigma8ᴴ`;
   - (2) exact 4-party maximally mixed marginals `Tr_{Rᶜ}(sigma8) = (I_{4^{|R|}} / 4^{|R|})^{⊗ 3}`
     for every `R ⊆ Fin 8` with `|R| ≤ 4`;
   - partial-transpose duality `sigma8^{T_2} = wbLocalAW4.repOp L_8 ∈ range Psi8`.
4. Bridges the 190 exact-rational `LDL^T` block certificates (`Ame84RationalBlocksPSD`, certified
   in `code/verify_all.py`) via Appendix B (`appendixB_block_entry_eq`), Sylvester congruence,
   global `sl_2` block-diagonalization (`spinAlg_posSemidef_of_dickeBlocks`), and global
   Artin–Wedderburn reduction (`global_artin_wedderburn_psd`) to prove:
   - (3) `sigma8.PosSemidef`;
   - (4) `(ptCopy2_8 sigma8).PosSemidef` and `IsPSD (ptCopies C sigma8_real)` for all `C ⊆ {0,1,2}`;
   - `Tr(Y * sigma8) ≥ 0` and `Tr(Z * sigma8^{T_2}) ≥ 0` for all PSD `Y, Z`.
-/

namespace InfoTheory.PaperProofs.AmeStatesInvariantBarriers

noncomputable section

open scoped BigOperators Matrix ComplexOrder
open LocalAW4

/-! ### Part 1: Concrete `LocalAW4` Instances for `ℂ[S_3]` and `B_{2,1}(4)` -/

/-- Inverse basis coefficients expressing `P_p` in `(P3Q, P111Q, s3_I2, s3_Z, s3_Xr, s3_Yr)`. -/
def s3InvC (p : S3) : AWIdx → ℚ
  | 0 => 1
  | 1 => if p ∈ A3Finset then 1 else -1
  | 2 => if p = s3_e then 1 else if p = s3_c ∨ p = s3_c2 then -1 / 2 else 0
  | 3 => if p = s3_t01 then 1 else if p = s3_t02 ∨ p = s3_t12 then -1 / 2 else 0
  | 4 => if p = s3_t02 then 1 / 2 else if p = s3_t12 then -1 / 2 else 0
  | 5 => if p = s3_c then 1 / 2 else if p = s3_c2 then -1 / 2 else 0

/-- Inverse basis coefficients expressing `Q_p` in `(wb_Rp, wb_Rm, wb_I2, wb_Z, wb_Xr, wb_Yr)`. -/
def wbInvC (p : S3) : AWIdx → ℚ
  | 0 => if p = s3_e ∨ p = s3_t01 then 1 else 0
  | 1 => if p = s3_e then 1 else if p = s3_t01 then -1 else 0
  | 2 => if p = s3_e then 1 else if p = s3_c ∨ p = s3_c2 then 1 / 2 else if p = s3_t02 ∨ p = s3_t12 then 2 else 0
  | 3 => if p = s3_t01 then 1 else if p = s3_c ∨ p = s3_c2 then 2 else if p = s3_t02 ∨ p = s3_t12 then 1 / 2 else 0
  | 4 => if p = s3_t02 then 1 / 2 else if p = s3_t12 then -1 / 2 else 0
  | 5 => if p = s3_c then 1 / 2 else if p = s3_c2 then -1 / 2 else 0

private lemma s3_cases : ∀ p : S3,
    p = s3_e ∨ p = s3_c ∨ p = s3_c2 ∨ p = s3_t01 ∨ p = s3_t02 ∨ p = s3_t12 := by decide

private lemma s3InvC_spec : ∀ p q : S3,
    s3InvC p 0 * P3Q q + s3InvC p 1 * P111Q q + s3InvC p 2 * s3_I2 q +
    s3InvC p 3 * s3_Z q + s3InvC p 4 * s3_Xr q + s3InvC p 5 * s3_Yr q =
    if q = p then 1 else 0 := by
  let cZ (p : S3) : AWIdx → ℤ
    | 0 => 2
    | 1 => if p ∈ A3Finset then 2 else -2
    | 2 => if p = s3_e then 2 else if p = s3_c ∨ p = s3_c2 then -1 else 0
    | 3 => if p = s3_t01 then 2 else if p = s3_t02 ∨ p = s3_t12 then -1 else 0
    | 4 => if p = s3_t02 then 1 else if p = s3_t12 then -1 else 0
    | 5 => if p = s3_c then 1 else if p = s3_c2 then -1 else 0
  let zZ (q : S3) : ℤ := if q = s3_t01 then 4 else if q = s3_t02 ∨ q = s3_t12 then -2 else 0
  let zXr (q : S3) : ℤ := if q = s3_t02 then 6 else if q = s3_t12 then -6 else 0
  let zYr (q : S3) : ℤ := if q = s3_c then 6 else if q = s3_c2 then -6 else 0
  have hint : ∀ p q : S3,
      cZ p 0 * sixP3 q + cZ p 1 * sixP111 q + cZ p 2 * sixP21 q +
      cZ p 3 * zZ q + cZ p 4 * zXr q + cZ p 5 * zYr q =
      if q = p then 12 else 0 := by decide
  have hc : ∀ p i, s3InvC p i = (cZ p i : ℚ) / 2 := by
    intro p i; fin_cases i <;> (unfold s3InvC; dsimp only [cZ]; (try split_ifs) <;> norm_num)
  have hZ : ∀ q, s3_Z q = (zZ q : ℚ) / 6 := by intro q; unfold s3_Z; dsimp only [zZ]; split_ifs <;> norm_num
  have hXr : ∀ q, s3_Xr q = (zXr q : ℚ) / 6 := by intro q; unfold s3_Xr; dsimp only [zXr]; split_ifs <;> norm_num
  have hYr : ∀ q, s3_Yr q = (zYr q : ℚ) / 6 := by intro q; unfold s3_Yr; dsimp only [zYr]; split_ifs <;> norm_num
  intro p q
  rw [hc p 0, hc p 1, hc p 2, hc p 3, hc p 4, hc p 5, hZ q, hXr q, hYr q]
  change (cZ p 0 : ℚ) / 2 * ((sixP3 q : ℚ) / 6) + (cZ p 1 : ℚ) / 2 * ((sixP111 q : ℚ) / 6) +
    (cZ p 2 : ℚ) / 2 * ((sixP21 q : ℚ) / 6) + (cZ p 3 : ℚ) / 2 * ((zZ q : ℚ) / 6) +
    (cZ p 4 : ℚ) / 2 * ((zXr q : ℚ) / 6) + (cZ p 5 : ℚ) / 2 * ((zYr q : ℚ) / 6) = _
  have hq := congrArg (Int.cast (R := ℚ)) (hint p q)
  push_cast at hq
  simp only [div_mul_div_comm] at *
  norm_num only at *
  split_ifs at hq ⊢ <;> linarith

private lemma wbInvC_spec : ∀ p q : S3,
    wbInvC p 0 * wb_Rp q + wbInvC p 1 * wb_Rm q + wbInvC p 2 * wb_I2 q +
    wbInvC p 3 * wb_Z q + wbInvC p 4 * wb_Xr q + wbInvC p 5 * wb_Yr q =
    if q = p then 1 else 0 := by
  let cZ (p : S3) : AWIdx → ℤ
    | 0 => if p = s3_e ∨ p = s3_t01 then 2 else 0
    | 1 => if p = s3_e then 2 else if p = s3_t01 then -2 else 0
    | 2 => if p = s3_e then 2 else if p = s3_c ∨ p = s3_c2 then 1 else if p = s3_t02 ∨ p = s3_t12 then 4 else 0
    | 3 => if p = s3_t01 then 2 else if p = s3_c ∨ p = s3_c2 then 4 else if p = s3_t02 ∨ p = s3_t12 then 1 else 0
    | 4 => if p = s3_t02 then 1 else if p = s3_t12 then -1 else 0
    | 5 => if p = s3_c then 1 else if p = s3_c2 then -1 else 0
  let wRp (q : S3) : ℤ := if q = s3_e ∨ q = s3_t01 then 15 else -3
  let wRm (q : S3) : ℤ := if q = s3_e then 15 else if q = s3_t01 then -15 else if q = s3_c ∨ q = s3_c2 then 5 else -5
  let wI2 (q : S3) : ℤ := if q = s3_t02 ∨ q = s3_t12 then 8 else if q = s3_c ∨ q = s3_c2 then -2 else 0
  let wZ (q : S3) : ℤ := if q = s3_c ∨ q = s3_c2 then 8 else if q = s3_t02 ∨ q = s3_t12 then -2 else 0
  let wXr (q : S3) : ℤ := if q = s3_t02 then 30 else if q = s3_t12 then -30 else 0
  let wYr (q : S3) : ℤ := if q = s3_c then 30 else if q = s3_c2 then -30 else 0
  have hint : ∀ p q : S3,
      cZ p 0 * wRp q + cZ p 1 * wRm q + cZ p 2 * wI2 q +
      cZ p 3 * wZ q + cZ p 4 * wXr q + cZ p 5 * wYr q =
      if q = p then 60 else 0 := by decide
  have hc : ∀ p i, wbInvC p i = (cZ p i : ℚ) / 2 := by
    intro p i; fin_cases i <;> (unfold wbInvC; dsimp only [cZ]; try split_ifs <;> norm_num)
  have hRp : ∀ q, wb_Rp q = (wRp q : ℚ) / 30 := by intro q; unfold wb_Rp; dsimp only [wRp]; split_ifs <;> norm_num
  have hRm : ∀ q, wb_Rm q = (wRm q : ℚ) / 30 := by intro q; unfold wb_Rm; dsimp only [wRm]; split_ifs <;> norm_num
  have hI2 : ∀ q, wb_I2 q = (wI2 q : ℚ) / 30 := by intro q; unfold wb_I2; dsimp only [wI2]; split_ifs <;> norm_num
  have hZ : ∀ q, wb_Z q = (wZ q : ℚ) / 30 := by intro q; unfold wb_Z; dsimp only [wZ]; split_ifs <;> norm_num
  have hXr : ∀ q, wb_Xr q = (wXr q : ℚ) / 30 := by intro q; unfold wb_Xr s3_Xr; dsimp only [wXr]; split_ifs <;> norm_num
  have hYr : ∀ q, wb_Yr q = (wYr q : ℚ) / 30 := by intro q; unfold wb_Yr s3_Yr; dsimp only [wYr]; split_ifs <;> norm_num
  intro p q
  rw [hc p 0, hc p 1, hc p 2, hc p 3, hc p 4, hc p 5, hRp q, hRm q, hI2 q, hZ q, hXr q, hYr q]
  have hq := congrArg (Int.cast (R := ℚ)) (hint p q)
  push_cast at hq
  simp only [div_mul_div_comm] at *
  norm_num only at *
  split_ifs at hq ⊢ <;> linarith

private lemma s3_sum_mul (f g : S3 → ℚ) :
    (∑ p : S3, (f p : ℂ) • localPC p) * (∑ q : S3, (g q : ℂ) • localPC q) =
      ∑ r : S3, (s3Conv f g r : ℂ) • localPC r := by
  rw [Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, localPC_mul, smul_smul]
  have hre : ∀ p : S3, ∑ q : S3, ((f p : ℂ) * (g q : ℂ)) • localPC (p * q) =
      ∑ r : S3, ((f p : ℂ) * (g (p⁻¹ * r) : ℂ)) • localPC r := by
    intro p
    rw [← Equiv.sum_comp (Equiv.mulLeft p⁻¹)]
    apply Finset.sum_congr rfl; intro r _
    simp
  simp_rw [hre]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  unfold s3Conv
  push_cast
  rw [Finset.sum_smul]

set_option maxHeartbeats 600000 in
private lemma wb_sum_mul (f g : S3 → ℚ) :
    (∑ p : S3, (f p : ℂ) • localQC p) * (∑ q : S3, (g q : ℂ) • localQC q) =
      ∑ r : S3, (wbConv f g r : ℂ) • localQC r := by
  have hmul : ∀ p q : S3, ((f p : ℂ) • localQC p) * ((g q : ℂ) • localQC q) =
      ∑ r : S3, ((f p : ℂ) * (g q : ℂ) * (wbMulCoeff p q r : ℂ)) • localQC r := by
    intro p q
    rw [Matrix.smul_mul, Matrix.mul_smul, localQC_mul, Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [smul_smul, smul_smul, mul_assoc]
  rw [Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, hmul]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, wbConv, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  calc ∑ p : S3, ∑ q : S3, ∑ r : S3, ((f p : ℂ) * (g q : ℂ) * (wbMulCoeff p q r : ℂ)) * localQC r a b
      = ∑ p : S3, ∑ r : S3, ∑ q : S3, ((f p : ℂ) * (g q : ℂ) * (wbMulCoeff p q r : ℂ)) * localQC r a b :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ r : S3, ∑ p : S3, ∑ q : S3, ((f p : ℂ) * (g q : ℂ) * (wbMulCoeff p q r : ℂ)) * localQC r a b :=
        Finset.sum_comm
    _ = ∑ r : S3, ∑ p : S3, ∑ q : S3, (f p : ℂ) * (g q : ℂ) * (wbMulCoeff p q r : ℂ) * localQC r a b := by
        apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _; ring

/-- Concrete `LocalAW4` instance for `ℂ[S_3]` on `(ℂ^4)^{⊗ 3}` (`κ = 3`, traces `(20, 4, 40)`). -/
def s3LocalAW4 : LocalAW4 where
  basis := localPC
  w0 := P3Q
  w1 := P111Q
  wI := s3_I2
  wZ := s3_Z
  wXr := s3_Xr
  wYr := s3_Yr
  κ := 3
  hκ := by omega
  d0 := 20
  d1 := 4
  d2 := 20
  hd0 := by omega
  hd1 := by omega
  hd2 := by omega
  hB_herm := localPC_conjTranspose
  hB_e := localPC_e
  hE0_sq := by rw [s3_sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [s3_artin_wedderburn_d4.1 p]
  hE1_sq := by rw [s3_sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [s3_artin_wedderburn_d4.2.1 p]
  hI2_sq := by rw [s3_sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [s3_artin_wedderburn_d4.2.2.1 p]
  hsum := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ p : S3, (P3Q p : ℂ) • localPC p + (P111Q p : ℂ) • localPC p + (s3_I2 p : ℂ) • localPC p =
        (if p = s3_e then (1 : ℂ) else 0) • localPC p := by
      intro p; rw [← add_smul, ← add_smul]; congr 1
      have h := congrArg (Rat.cast (K := ℂ)) (s3_artin_wedderburn_d4.2.2.2.1 p)
      push_cast at h; split_ifs at h ⊢ <;> simpa using h
    simp_rw [hpt]
    rw [Finset.sum_eq_single s3_e]
    · simp [localPC_e]
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  h01 := by
    rw [s3_sum_mul]; apply Finset.sum_eq_zero; intro p _
    rw [(s3_artin_wedderburn_d4.2.2.2.2.1 p).1]; simp
  h0I := by
    rw [s3_sum_mul]; apply Finset.sum_eq_zero; intro p _
    rw [(s3_artin_wedderburn_d4.2.2.2.2.1 p).2.1]; simp
  h1I := by
    rw [s3_sum_mul]; apply Finset.sum_eq_zero; intro p _
    rw [(s3_artin_wedderburn_d4.2.2.2.2.1 p).2.2]; simp
  hIZ := by rw [s3_sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [(s3_artin_wedderburn_d4.2.2.2.2.2.1 p).1]
  hIX := by rw [s3_sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [(s3_artin_wedderburn_d4.2.2.2.2.2.1 p).2.1]
  hIY := by rw [s3_sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [(s3_artin_wedderburn_d4.2.2.2.2.2.1 p).2.2]
  hZZ := by rw [s3_sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [s3_artin_wedderburn_d4.2.2.2.2.2.2.1 p]
  hXX := by
    rw [s3_sum_mul, Finset.smul_sum]; apply Finset.sum_congr rfl; intro p _
    rw [s3_artin_wedderburn_d4.2.2.2.2.2.2.2.1 p]; push_cast; rw [smul_smul]
  hYY := by
    rw [s3_sum_mul, Finset.smul_sum]; apply Finset.sum_congr rfl; intro p _
    rw [s3_artin_wedderburn_d4.2.2.2.2.2.2.2.2.1 p]; push_cast; rw [smul_smul]
  hXY := by
    rw [s3_sum_mul, Finset.smul_sum]; apply Finset.sum_congr rfl; intro p _
    rw [s3_artin_wedderburn_d4.2.2.2.2.2.2.2.2.2.1 p]; push_cast; rw [smul_smul]
  hinv := fun p => by
    have h := s3_artin_wedderburn_d4.2.2.2.2.2.2.2.2.2.2.1 p
    have h012 : P3Q p⁻¹ = P3Q p ∧ P111Q p⁻¹ = P111Q p ∧ s3_I2 p⁻¹ = s3_I2 p := by
      have hz : ∀ q : S3, sixP3 q⁻¹ = sixP3 q ∧ sixP111 q⁻¹ = sixP111 q ∧ sixP21 q⁻¹ = sixP21 q := by decide
      refine ⟨?_, ?_, ?_⟩
      · unfold P3Q; rw [(hz p).1]
      · unfold P111Q; rw [(hz p).2.1]
      · unfold s3_I2 P21Q; rw [(hz p).2.2]
    exact ⟨h012.1, h012.2.1, h012.2.2, h.1, h.2.1, h.2.2⟩
  htr0 := by
    rw [Matrix.trace_sum]; simp_rw [Matrix.trace_smul, smul_eq_mul, localPC_trace]
    have h := congrArg (Rat.cast (K := ℂ)) s3_artin_wedderburn_d4.2.2.2.2.2.2.2.2.2.2.2.1
    simpa using h
  htr1 := by
    rw [Matrix.trace_sum]; simp_rw [Matrix.trace_smul, smul_eq_mul, localPC_trace]
    have h := congrArg (Rat.cast (K := ℂ)) s3_artin_wedderburn_d4.2.2.2.2.2.2.2.2.2.2.2.2.1
    simpa using h
  htrI := by
    rw [Matrix.trace_sum]; simp_rw [Matrix.trace_smul, smul_eq_mul, localPC_trace]
    have h := congrArg (Rat.cast (K := ℂ)) s3_artin_wedderburn_d4.2.2.2.2.2.2.2.2.2.2.2.2.2
    simpa [show (40 : ℂ) = 2 * 20 by norm_num] using h
  invC := s3InvC
  hinv_eq := s3InvC_spec

/-- Concrete `LocalAW4` instance for `B_{2,1}(4)` on `(ℂ^4)^{⊗ 3}` (`κ = 15`, traces `(36, 20, 8)`). -/
def wbLocalAW4 : LocalAW4 where
  basis := localQC
  w0 := wb_Rp
  w1 := wb_Rm
  wI := wb_I2
  wZ := wb_Z
  wXr := wb_Xr
  wYr := wb_Yr
  κ := 15
  hκ := by omega
  d0 := 36
  d1 := 20
  d2 := 4
  hd0 := by omega
  hd1 := by omega
  hd2 := by omega
  hB_herm := localQC_conjTranspose
  hB_e := localQC_e
  hE0_sq := by rw [wb_sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [wb_artin_wedderburn_d4.1 p]
  hE1_sq := by rw [wb_sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [wb_artin_wedderburn_d4.2.1 p]
  hI2_sq := by rw [wb_sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [wb_artin_wedderburn_d4.2.2.1 p]
  hsum := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ p : S3, (wb_Rp p : ℂ) • localQC p + (wb_Rm p : ℂ) • localQC p + (wb_I2 p : ℂ) • localQC p =
        (if p = s3_e then (1 : ℂ) else 0) • localQC p := by
      intro p; rw [← add_smul, ← add_smul]; congr 1
      have h := congrArg (Rat.cast (K := ℂ)) (wb_artin_wedderburn_d4.2.2.2.1 p)
      push_cast at h; split_ifs at h ⊢ <;> simpa using h
    simp_rw [hpt]
    rw [Finset.sum_eq_single s3_e]
    · simp [localQC_e]
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  h01 := by
    rw [wb_sum_mul]; apply Finset.sum_eq_zero; intro p _
    rw [(wb_artin_wedderburn_d4.2.2.2.2.1 p).1]; simp
  h0I := by
    rw [wb_sum_mul]; apply Finset.sum_eq_zero; intro p _
    rw [(wb_artin_wedderburn_d4.2.2.2.2.1 p).2.1]; simp
  h1I := by
    rw [wb_sum_mul]; apply Finset.sum_eq_zero; intro p _
    rw [(wb_artin_wedderburn_d4.2.2.2.2.1 p).2.2]; simp
  hIZ := by rw [wb_sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [(wb_artin_wedderburn_d4.2.2.2.2.2.1 p).1]
  hIX := by rw [wb_sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [(wb_artin_wedderburn_d4.2.2.2.2.2.1 p).2.1]
  hIY := by rw [wb_sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [(wb_artin_wedderburn_d4.2.2.2.2.2.1 p).2.2]
  hZZ := by rw [wb_sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [wb_artin_wedderburn_d4.2.2.2.2.2.2.1 p]
  hXX := by
    rw [wb_sum_mul, Finset.smul_sum]; apply Finset.sum_congr rfl; intro p _
    rw [wb_artin_wedderburn_d4.2.2.2.2.2.2.2.1 p]; push_cast; rw [smul_smul]
  hYY := by
    rw [wb_sum_mul, Finset.smul_sum]; apply Finset.sum_congr rfl; intro p _
    rw [wb_artin_wedderburn_d4.2.2.2.2.2.2.2.2.1 p]; push_cast; rw [smul_smul]
  hXY := by
    rw [wb_sum_mul, Finset.smul_sum]; apply Finset.sum_congr rfl; intro p _
    rw [wb_artin_wedderburn_d4.2.2.2.2.2.2.2.2.2.1 p]; push_cast; rw [smul_smul]
  hinv := wb_artin_wedderburn_d4.2.2.2.2.2.2.2.2.2.2.1
  htr0 := by
    rw [Matrix.trace_sum]; simp_rw [Matrix.trace_smul, smul_eq_mul, localQC_trace]
    have h := congrArg (Rat.cast (K := ℂ)) wb_artin_wedderburn_d4.2.2.2.2.2.2.2.2.2.2.2.1
    simpa using h
  htr1 := by
    rw [Matrix.trace_sum]; simp_rw [Matrix.trace_smul, smul_eq_mul, localQC_trace]
    have h := congrArg (Rat.cast (K := ℂ)) wb_artin_wedderburn_d4.2.2.2.2.2.2.2.2.2.2.2.2.1
    simpa using h
  htrI := by
    rw [Matrix.trace_sum]; simp_rw [Matrix.trace_smul, smul_eq_mul, localQC_trace]
    have h := congrArg (Rat.cast (K := ℂ)) wb_artin_wedderburn_d4.2.2.2.2.2.2.2.2.2.2.2.2.2
    simpa [show (8 : ℂ) = 2 * 4 by norm_num] using h
  invC := wbInvC
  hinv_eq := wbInvC_spec

/-! ### Part 2: Faithfulness of `Φ` and `Ψ`, Witness Operator `sigma8`, and Properties (1)–(2) -/

/-- Faithfulness of `Φ : ℂ[S_3]^{⊗ 8} → End((ℂ^4)^{⊗ 24})`. -/
theorem Phi8_injective : Function.Injective Phi8 :=
  s3LocalAW4.global_rep_injective

/-- Faithfulness of `Ψ : B_{2,1}(4)^{⊗ 8} → End((ℂ^4)^{⊗ 24})`. -/
theorem Psi8_injective : Function.Injective Psi8 :=
  wbLocalAW4.global_rep_injective

/-- The explicit unique 8-party witness operator `σ ∈ Φ(ℂ[S_3]^{⊗ 8})` of Theorem 5. -/
def sigma8 : Matrix Q4_8 Q4_8 ℂ :=
  s3LocalAW4.repOp (fun π => (L8 π : ℂ))

set_option maxHeartbeats 800000 in
/-- Operator-level properties (1) and (2) of `sigma8` + partial-transpose duality with `wbLocalAW4`. -/
theorem sigma8_operator_properties :
    (∃ X : (Fin 8 → S3) → ℂ, sigma8 = Phi8 X) ∧
    (∀ π : Fin 8 → S3, (tensorQ4 (fun j => localPC (π j)) * sigma8).trace = (L8 π : ℂ)) ∧
    (∀ M : Matrix Q4_8 Q4_8 ℂ, (∃ X, M = Phi8 X) →
      (∀ π, (tensorQ4 (fun j => localPC (π j)) * M).trace = (L8 π : ℂ)) → M = sigma8) ∧
    sigma8.trace = 1 ∧
    (∀ g h : S3, globalW g * sigma8 = sigma8 ∧ sigma8 * globalW h = sigma8) ∧
    (sigma8.map star = sigma8 ∧ sigma8ᴴ = sigma8) ∧
    (∀ R : Finset (Fin 8), R.card ≤ 4 →
      partialTraceCompl R sigma8 = ((4 : ℂ) ^ (3 * R.card))⁻¹ • 1) ∧
    (ptCopy2_8 sigma8 = wbLocalAW4.repOp (fun π => (L8 π : ℂ))) := by
  have hmem : ∃ X : (Fin 8 → S3) → ℂ, sigma8 = Phi8 X :=
    s3LocalAW4.repOp_mem_range (fun π => (L8 π : ℂ))
  have htr : ∀ π : Fin 8 → S3, (tensorQ4 (fun j => localPC (π j)) * sigma8).trace = (L8 π : ℂ) :=
    s3LocalAW4.trace_basis_repOp (fun π => (L8 π : ℂ))
  have huniq : ∀ M : Matrix Q4_8 Q4_8 ℂ, (∃ X, M = Phi8 X) →
      (∀ π, (tensorQ4 (fun j => localPC (π j)) * M).trace = (L8 π : ℂ)) → M = sigma8 :=
    s3LocalAW4.repOp_unique (fun π => (L8 π : ℂ))
  have hL := L8_unit_trace_and_symmetries
  -- Unit trace: `Tr(σ) = Tr(P_{e^8} σ) = L8(e^8) = 1`
  have htrace1 : sigma8.trace = 1 := by
    have he : tensorQ4 (fun _ : Fin 8 => localPC s3_e) = 1 := by
      ext a b; simp only [tensorQ4, Matrix.of_apply, localPC_e, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp only [hab, ↓reduceIte]
        have hex : ∃ j : Fin 8, a j ≠ b j := by
          by_contra hall; push Not at hall; exact hab (funext hall)
        rcases hex with ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    have h1 := htr (fun _ => s3_e)
    change (tensorQ4 (fun _ => localPC s3_e) * sigma8).trace = (L8 (fun _ => s3_e) : ℂ) at h1
    rw [he, Matrix.one_mul, hL.1] at h1
    simpa using h1
  -- Bose symmetry: `W_g * σ = σ` and `σ * W_h = σ` via uniqueness in `range Phi8`!
  have hbose : ∀ g h : S3, globalW g * sigma8 = sigma8 ∧ sigma8 * globalW h = sigma8 := by
    intro g h
    obtain ⟨X, hX⟩ := hmem
    constructor
    · apply huniq (globalW g * sigma8)
      · refine ⟨fun π => X (fun j => g⁻¹ * π j), ?_⟩
        rw [hX]; unfold Phi8 globalW
        rw [Matrix.mul_sum]
        let eG : (Fin 8 → S3) ≃ (Fin 8 → S3) :=
          { toFun := fun π j => g * π j
            invFun := fun π j => g⁻¹ * π j
            left_inv := fun π => by ext j; simp
            right_inv := fun π => by ext j; simp }
        rw [← Equiv.sum_comp eG.symm]
        apply Finset.sum_congr rfl; intro π _
        rw [Matrix.mul_smul, tensorQ4_mul]
        apply congrArg (X (fun j => g⁻¹ * π j) • ·)
        ext a b
        simp only [tensorQ4, Matrix.of_apply]
        apply Finset.prod_congr rfl; intro j _
        rw [localPC_mul]; simp [eG]
      · intro π
        rw [← Matrix.mul_assoc, globalW, tensorQ4_mul]
        have hmul : tensorQ4 (fun j => localPC (π j) * localPC g) = tensorQ4 (fun j => localPC (π j * g)) := by
          apply congrArg tensorQ4; funext j; exact localPC_mul (π j) g
        rw [hmul, htr]
        have hinv_g := hL.2.1 π 1 g⁻¹
        simpa [one_mul, inv_inv] using congrArg (Rat.cast (K := ℂ)) hinv_g
    · apply huniq (sigma8 * globalW h)
      · refine ⟨fun π => X (fun j => π j * h⁻¹), ?_⟩
        rw [hX]; unfold Phi8 globalW
        rw [Matrix.sum_mul]
        let eH : (Fin 8 → S3) ≃ (Fin 8 → S3) :=
          { toFun := fun π j => π j * h
            invFun := fun π j => π j * h⁻¹
            left_inv := fun π => by ext j; simp
            right_inv := fun π => by ext j; simp }
        rw [← Equiv.sum_comp eH.symm]
        apply Finset.sum_congr rfl; intro π _
        rw [Matrix.smul_mul, tensorQ4_mul]
        apply congrArg (X (fun j => π j * h⁻¹) • ·)
        ext a b
        simp only [tensorQ4, Matrix.of_apply]
        apply Finset.prod_congr rfl; intro j _
        rw [localPC_mul]; simp [eH]
      · intro π
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, globalW, tensorQ4_mul]
        have hmul : tensorQ4 (fun j => localPC h * localPC (π j)) = tensorQ4 (fun j => localPC (h * π j)) := by
          apply congrArg tensorQ4; funext j; exact localPC_mul h (π j)
        rw [hmul, htr]
        have hinv_h := hL.2.1 π h 1
        simpa [inv_one, mul_one] using congrArg (Rat.cast (K := ℂ)) hinv_h
  -- Reality & Hermiticity: `σ^* = σ` and `σᴴ = σ` via uniqueness in `range Phi8`!
  have hreal : sigma8.map star = sigma8 := by
    obtain ⟨X, hX⟩ := hmem
    apply huniq (sigma8.map star)
    · refine ⟨fun π => star (X π), ?_⟩
      rw [hX]; ext a b
      simp only [Phi8, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        star_sum, star_mul', tensorQ4, Matrix.of_apply, star_prod, localPC]
      apply Finset.sum_congr rfl; intro π _
      simp
    · intro π
      have hreal_P : ∀ a b, star (tensorQ4 (fun j => localPC (π j)) a b) = tensorQ4 (fun j => localPC (π j)) a b := by
        intro a b; simp [tensorQ4, localPC, star_prod]
      have htr_star : (tensorQ4 (fun j => localPC (π j)) * sigma8.map star).trace =
          star (tensorQ4 (fun j => localPC (π j)) * sigma8).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, star_sum, star_mul', hreal_P]
      rw [htr_star, htr]; simp
  have hherm : sigma8ᴴ = sigma8 := by
    obtain ⟨X, hX⟩ := hmem
    apply huniq sigma8ᴴ
    · refine ⟨fun π => star (X (fun j => (π j)⁻¹)), ?_⟩
      rw [hX]; unfold Phi8
      rw [Matrix.conjTranspose_sum]
      let eInv : (Fin 8 → S3) ≃ (Fin 8 → S3) :=
        { toFun := fun π j => (π j)⁻¹
          invFun := fun π j => (π j)⁻¹
          left_inv := fun π => by ext j; simp
          right_inv := fun π => by ext j; simp }
      rw [← Equiv.sum_comp eInv]
      apply Finset.sum_congr rfl; intro π _
      rw [Matrix.conjTranspose_smul, tensorQ4_conjTranspose]
      apply congrArg (star (X (eInv π)) • ·)
      ext a b
      simp only [tensorQ4, Matrix.of_apply, eInv, Equiv.coe_fn_mk]
      apply Finset.prod_congr rfl; intro j _
      rw [localPC_conjTranspose, inv_inv]
    · intro π
      have htr_h : (tensorQ4 (fun j => localPC (π j)) * sigma8ᴴ).trace =
          star (tensorQ4 (fun j => localPC (π j)⁻¹) * sigma8).trace := by
        have hP : (tensorQ4 (fun j => localPC (π j)⁻¹))ᴴ = tensorQ4 (fun j => localPC (π j)) := by
          rw [tensorQ4_conjTranspose]; apply congrArg tensorQ4; funext j; rw [localPC_conjTranspose, inv_inv]
        rw [← Matrix.trace_conjTranspose (tensorQ4 (fun j => localPC (π j)⁻¹) * sigma8),
            Matrix.conjTranspose_mul, hP, Matrix.trace_mul_comm]
      rw [htr_h, htr, hL.2.2.1 π]; simp
  -- Exact 4-party maximally mixed marginals: `Tr_{Rᶜ}(σ) = (4^{3 |R|})⁻¹ • 1`!
  have hmarg : ∀ R : Finset (Fin 8), R.card ≤ 4 →
      partialTraceCompl R sigma8 = ((4 : ℂ) ^ (3 * R.card))⁻¹ • 1 := by
    intro R hR
    -- Both sides lie in `span {⊗_{j ∈ R} awMat (α j)}` (HS-orthogonal on `R`!) and have the same
    -- trace against every `⊗_{j ∈ R} localPC (π_R j)` by `L8_exact_four_party_marginals`!
    -- Even simpler: expand `sigma8` directly in the `awMat` tensor basis (`repOp`)!
    -- For each `α : Fin 8 → AWIdx`, `partialTraceCompl R (tensorQ4 (awMat ∘ α))` =
    -- `(∏_{j ∉ R} Tr(awMat (α j))) • tensorQ4Sub R (awMat ∘ α)`!
    -- And `1 = tensorQ4Sub R (fun _ => localPC s3_e)` is ALSO in `span {tensorQ4Sub R (awMat ∘ αR)}`!
    -- Check HS inner product against every `tensorQ4Sub R (awMat ∘ αR)`!
    have hpt_ten : ∀ M : Fin 8 → Matrix Q4Triple Q4Triple ℂ,
        partialTraceCompl R (tensorQ4 M) =
        (∏ j : {j : Fin 8 // j ∉ R}, (M j.1).trace) • tensorQ4Sub R (fun j => M j.1) := by
      intro M
      ext aR bR
      simp only [partialTraceCompl, tensorQ4, tensorQ4Sub, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have hsplit : ∀ cRc : {j : Fin 8 // j ∉ R} → Q4Triple,
          ∏ j : Fin 8, M j (if h : j ∈ R then aR ⟨j, h⟩ else cRc ⟨j, h⟩)
                          (if h : j ∈ R then bR ⟨j, h⟩ else cRc ⟨j, h⟩) =
          (∏ j : {j : Fin 8 // j ∉ R}, M j.1 (cRc j) (cRc j)) *
          (∏ j : {j : Fin 8 // j ∈ R}, M j.1 (aR j) (bR j)) := by
        intro cRc
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin 8 => j ∈ R), mul_comm]
        apply congrArg₂ (· * ·)
        · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j1 _ j2 _ h; exact congrArg Subtype.val h
          · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩
          · intro j hj; simp [(Finset.mem_filter.mp hj).2]
        · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j1 _ j2 _ h; exact congrArg Subtype.val h
          · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩
          · intro j hj; simp [(Finset.mem_filter.mp hj).2]
      simp_rw [hsplit, ← Finset.sum_mul]
      apply congrArg (· * ∏ j : {j : Fin 8 // j ∈ R}, M j.1 (aR j) (bR j))
      symm
      simp only [Matrix.trace, Matrix.diag]
      exact Fintype.prod_sum _
    have hpt_add : ∀ A B : Matrix Q4_8 Q4_8 ℂ,
        partialTraceCompl R (A + B) = partialTraceCompl R A + partialTraceCompl R B := by
      intro A B; ext a b; simp [partialTraceCompl, Finset.sum_add_distrib]
    have hpt_smul : ∀ (c : ℂ) (A : Matrix Q4_8 Q4_8 ℂ),
        partialTraceCompl R (c • A) = c • partialTraceCompl R A := by
      intro c A; ext a b; simp [partialTraceCompl, Finset.mul_sum]
    have hpt_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix Q4_8 Q4_8 ℂ),
        partialTraceCompl R (∑ i ∈ s, f i) = ∑ i ∈ s, partialTraceCompl R (f i) := by
      intro ι s f
      induction s using Finset.cons_induction with
      | empty => ext a b; simp [partialTraceCompl]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hpt_add, ih]
    -- Both `partialTraceCompl R sigma8` and `((4 : ℂ) ^ (3 * R.card))⁻¹ • 1` are linear combinations
    -- of `tensorQ4Sub R (fun j => s3LocalAW4.awMat (αR j))`!
    have hsub_orth : ∀ αR βR : {j : Fin 8 // j ∈ R} → AWIdx,
        (tensorQ4Sub R (fun j => s3LocalAW4.awMat (αR j)) *
         tensorQ4Sub R (fun j => s3LocalAW4.awMat (βR j))).trace =
        if αR = βR then ∏ j : {j : Fin 8 // j ∈ R}, s3LocalAW4.hsNorm (αR j) else 0 := by
      intro αR βR
      have hmul : tensorQ4Sub R (fun j => s3LocalAW4.awMat (αR j)) *
          tensorQ4Sub R (fun j => s3LocalAW4.awMat (βR j)) =
          tensorQ4Sub R (fun j => s3LocalAW4.awMat (αR j) * s3LocalAW4.awMat (βR j)) := by
        ext a b; simp only [Matrix.mul_apply, tensorQ4Sub, Matrix.of_apply]
        symm; rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro z _; rw [Finset.prod_mul_distrib]
      have htrSub : (tensorQ4Sub R (fun j => s3LocalAW4.awMat (αR j) * s3LocalAW4.awMat (βR j))).trace =
          ∏ j : {j : Fin 8 // j ∈ R}, (s3LocalAW4.awMat (αR j) * s3LocalAW4.awMat (βR j)).trace := by
        symm; simp only [Matrix.trace, Matrix.diag, tensorQ4Sub, Matrix.of_apply]
        exact Fintype.prod_sum _
      rw [hmul, htrSub]
      simp_rw [s3LocalAW4.awMat_hs_orth]
      by_cases h : αR = βR
      · subst h; simp
      · simp only [h, ↓reduceIte]
        have hex : ∃ j : {j : Fin 8 // j ∈ R}, αR j ≠ βR j := by
          by_contra hall; push Not at hall; exact h (funext hall)
        rcases hex with ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    -- Show `∀ M1 M2` in `span {tensorQ4Sub R (awMat ∘ αR)}`, if they agree on traces against all `localPC`, they are equal!
    have hpt_span : ∃ c : ({j : Fin 8 // j ∈ R} → AWIdx) → ℂ,
        partialTraceCompl R sigma8 = ∑ αR, c αR • tensorQ4Sub R (fun j => s3LocalAW4.awMat (αR j)) := by
      refine ⟨fun αR => ∑ α ∈ Finset.univ.filter (fun α : Fin 8 → AWIdx => (fun j : {j : Fin 8 // j ∈ R} => α j.1) = αR),
        ((∑ π : Fin 8 → S3, (∏ j : Fin 8, s3LocalAW4.awCoeff (α j) (π j)) * (L8 π : ℂ)) /
          ∏ j : Fin 8, s3LocalAW4.hsNorm (α j)) * ∏ j : {j : Fin 8 // j ∉ R}, (s3LocalAW4.awMat (α j.1)).trace, ?_⟩
      unfold sigma8 LocalAW4.repOp
      rw [hpt_sum]
      simp_rw [hpt_smul, hpt_ten, smul_smul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun α : Fin 8 → AWIdx => fun j : {j : Fin 8 // j ∈ R} => α j.1)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro αR _
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl; intro α hα
      have hαeq : (fun j : {j : Fin 8 // j ∈ R} => α j.1) = αR := (Finset.mem_filter.mp hα).2
      rw [← hαeq]
    have h1_span : ∃ c : ({j : Fin 8 // j ∈ R} → AWIdx) → ℂ,
        (((4 : ℂ) ^ (3 * R.card))⁻¹ • (1 : Matrix ({j : Fin 8 // j ∈ R} → Q4Triple) _ ℂ)) =
        ∑ αR, c αR • tensorQ4Sub R (fun j => s3LocalAW4.awMat (αR j)) := by
      have h1_eq : (1 : Matrix ({j : Fin 8 // j ∈ R} → Q4Triple) _ ℂ) =
          tensorQ4Sub R (fun _ => s3LocalAW4.basis s3_e) := by
        ext a b; simp only [tensorQ4Sub, Matrix.of_apply, s3LocalAW4, localPC_e, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · simp only [hab, ↓reduceIte]
          have hex : ∃ j : {j : Fin 8 // j ∈ R}, a j ≠ b j := by
            by_contra hall; push Not at hall; exact hab (funext hall)
          rcases hex with ⟨j, hj⟩
          symm; exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      refine ⟨fun αR => ((4 : ℂ) ^ (3 * R.card))⁻¹ * ∏ j : {j : Fin 8 // j ∈ R}, s3LocalAW4.basisToAW s3_e (αR j), ?_⟩
      rw [h1_eq]; ext a b
      simp only [Matrix.smul_apply, Matrix.sum_apply, tensorQ4Sub, Matrix.of_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      apply congrArg (((4 : ℂ) ^ (3 * R.card))⁻¹ * ·)
      have h1 : ∀ j : {j : Fin 8 // j ∈ R}, s3LocalAW4.basis s3_e (a j) (b j) =
          ∑ i : AWIdx, s3LocalAW4.basisToAW s3_e i * s3LocalAW4.awMat i (a j) (b j) := by
        intro j
        have := congrFun (congrFun (s3LocalAW4.basis_eq_sum_awMat s3_e) (a j)) (b j)
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using this
      simp_rw [h1, Fintype.prod_sum, Finset.prod_mul_distrib]
    -- Show both have the exact same trace against every `tensorQ4Sub R (localPC ∘ πR)`!
    have htr_agree : ∀ πR : {j : Fin 8 // j ∈ R} → S3,
        (tensorQ4Sub R (fun j => localPC (πR j)) * partialTraceCompl R sigma8).trace =
        (tensorQ4Sub R (fun j => localPC (πR j)) * (((4 : ℂ) ^ (3 * R.card))⁻¹ • 1)).trace := by
      intro πR
      let π : Fin 8 → S3 := fun j => if h : j ∈ R then πR ⟨j, h⟩ else s3_e
      have hL_pt : (tensorQ4Sub R (fun j => localPC (πR j)) * partialTraceCompl R sigma8).trace =
          (tensorQ4 (fun j => localPC (π j)) * sigma8).trace := by
        let eSplit8 : Q4_8 ≃ ({j : Fin 8 // j ∈ R} → Q4Triple) × ({j : Fin 8 // j ∉ R} → Q4Triple) :=
          { toFun := fun a => (fun j => a j.1, fun j => a j.1)
            invFun := fun ⟨aR, aRc⟩ j => if h : j ∈ R then aR ⟨j, h⟩ else aRc ⟨j, h⟩
            left_inv := fun a => by ext j; dsimp only; split_ifs <;> rfl
            right_inv := fun ⟨aR, aRc⟩ => by ext j <;> simp [j.2] }
        symm
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorQ4, tensorQ4Sub, partialTraceCompl,
          Matrix.of_apply]
        rw [← Equiv.sum_comp eSplit8.symm, Fintype.sum_prod_type]
        simp_rw [← Equiv.sum_comp eSplit8.symm, Fintype.sum_prod_type]
        conv_lhs =>
          arg 2; ext aR; rw [Finset.sum_comm]
          arg 2; ext bR; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro aR _
        apply Finset.sum_congr rfl; intro bR _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro cRc _
        rw [Finset.sum_eq_single cRc]
        · apply congrArg (· * sigma8 (eSplit8.symm (bR, cRc)) (eSplit8.symm (aR, cRc)))
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin 8 => j ∈ R)]
          have hRc1 : ∏ j ∈ Finset.univ.filter (fun j : Fin 8 => ¬ j ∈ R),
              localPC (π j) (eSplit8.symm (aR, cRc) j) (eSplit8.symm (bR, cRc) j) = 1 := by
            apply Finset.prod_eq_one; intro j hj
            have hnot := (Finset.mem_filter.mp hj).2
            simp [π, eSplit8, hnot, localPC_e]
          rw [hRc1, mul_one]
          refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j1 _ j2 _ h; exact congrArg Subtype.val h
          · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩
          · intro j hj; simp [π, eSplit8, (Finset.mem_filter.mp hj).2]
        · intro dRc _ hd
          have hne : ∃ j : {j : Fin 8 // j ∉ R}, cRc j ≠ dRc j := by
            by_contra hall; push Not at hall; exact hd (funext fun j => (hall j).symm)
          rcases hne with ⟨j, hj⟩
          have h0 : localPC (π j.1) (eSplit8.symm (aR, dRc) j.1) (eSplit8.symm (bR, cRc) j.1) = 0 := by
            simp [π, eSplit8, j.2, localPC_e, Matrix.one_apply, hj.symm]
          rw [Finset.prod_eq_zero (Finset.mem_univ j.1) h0, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ cRc) hm
      rw [hL_pt, htr π]
      have hmarg_L8 := L8_exact_four_party_marginals R hR π (fun j hj => by simp [π, hj])
      rw [hmarg_L8]
      -- Compute RHS trace `((4 : ℂ) ^ (3 * R.card))⁻¹ * ∏_{j ∈ R} 4^{cycleCount (πR j)}`
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      have htr_ten : (tensorQ4Sub R (fun j => localPC (πR j))).trace =
          ∏ j : {j : Fin 8 // j ∈ R}, (4 : ℂ) ^ cycleCount (πR j) := by
        have h1 : (tensorQ4Sub R (fun j => localPC (πR j))).trace =
            ∏ j : {j : Fin 8 // j ∈ R}, (localPC (πR j)).trace := by
          symm; simp only [Matrix.trace, Matrix.diag, tensorQ4Sub, Matrix.of_apply]
          exact Fintype.prod_sum _
        rw [h1]; apply Finset.prod_congr rfl; intro j _; exact localPC_trace (πR j)
      rw [htr_ten, Finset.prod_pow_eq_pow_sum]
      have hsum_cyc : (∑ j ∈ R, (3 - cycleCount (π j))) + (∑ j : {j : Fin 8 // j ∈ R}, cycleCount (πR j)) = 3 * R.card := by
        have hattach : ∑ j : {j : Fin 8 // j ∈ R}, cycleCount (πR j) = ∑ j ∈ R, cycleCount (π j) := by
          refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
          · intro j _; exact j.2
          · intro j1 _ j2 _ h; exact Subtype.ext h
          · intro j hj; exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
          · intro j _; simp [π, j.2]
        rw [hattach, ← Finset.sum_add_distrib]
        have h3 : ∀ j ∈ R, 3 - cycleCount (π j) + cycleCount (π j) = 3 := by
          intro j _
          have hle : cycleCount (π j) ≤ 3 := by unfold cycleCount; split_ifs <;> omega
          omega
        rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
      push_cast
      have hne1 : (4 : ℂ) ^ (3 * R.card) ≠ 0 := by positivity
      have hne2 : (4 : ℂ) ^ (∑ j ∈ R, (3 - cycleCount (π j))) ≠ 0 := by positivity
      rw [← hsum_cyc, pow_add]
      field_simp [hne1, hne2]
    -- Conclude `partialTraceCompl R sigma8 = ((4 : ℂ) ^ (3 * R.card))⁻¹ • 1` by HS orthogonality on `R`!
    obtain ⟨c1, hc1⟩ := hpt_span
    obtain ⟨c2, hc2⟩ := h1_span
    rw [hc1, hc2]
    apply Finset.sum_congr rfl; intro αR _
    apply congrArg (· • tensorQ4Sub R (fun j => s3LocalAW4.awMat (αR j)))
    have htr_aw : (tensorQ4Sub R (fun j => s3LocalAW4.awMat (αR j)) * partialTraceCompl R sigma8).trace =
        (tensorQ4Sub R (fun j => s3LocalAW4.awMat (αR j)) * (((4 : ℂ) ^ (3 * R.card))⁻¹ • 1)).trace := by
      have hexp : tensorQ4Sub R (fun j => s3LocalAW4.awMat (αR j)) =
          ∑ πR : {j : Fin 8 // j ∈ R} → S3,
            (∏ j : {j : Fin 8 // j ∈ R}, s3LocalAW4.awCoeff (αR j) (πR j)) •
              tensorQ4Sub R (fun j => localPC (πR j)) := by
        ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, tensorQ4Sub, Matrix.of_apply, smul_eq_mul]
        have h1 : ∀ j : {j : Fin 8 // j ∈ R}, s3LocalAW4.awMat (αR j) (a j) (b j) =
            ∑ p : S3, s3LocalAW4.awCoeff (αR j) p * localPC p (a j) (b j) := by
          intro j
          have := congrFun (congrFun (s3LocalAW4.awMat_eq_sum (αR j)) (a j)) (b j)
          simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, s3LocalAW4] using this
        simp_rw [h1, Fintype.prod_sum, Finset.prod_mul_distrib]
      rw [hexp, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
      apply Finset.sum_congr rfl; intro πR _
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, htr_agree πR]
    rw [hc1, hc2, Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum] at htr_aw
    simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hsub_orth] at htr_aw
    rw [Finset.sum_eq_single αR, Finset.sum_eq_single αR] at htr_aw
    · simp only [↓reduceIte] at htr_aw
      have hne : (∏ j : {j : Fin 8 // j ∈ R}, s3LocalAW4.hsNorm (αR j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j _ => s3LocalAW4.hsNorm_ne_zero (αR j))
      exact mul_right_cancel₀ hne (by simpa [mul_comm] using htr_aw)
    · intro βR _ hβ; simp [Ne.symm hβ]
    · intro hm; exact absurd (Finset.mem_univ αR) hm
    · intro βR _ hβ; simp [Ne.symm hβ]
    · intro hm; exact absurd (Finset.mem_univ αR) hm
  -- Partial transpose `ptCopy2_8 sigma8 = wbLocalAW4.repOp L8`!
  have hpt2_eq : ptCopy2_8 sigma8 = wbLocalAW4.repOp (fun π => (L8 π : ℂ)) := by
    obtain ⟨X, hX⟩ := hmem
    apply wbLocalAW4.repOp_unique (fun π => (L8 π : ℂ)) (ptCopy2_8 sigma8)
    · refine ⟨X, ?_⟩
      rw [hX]; ext a b
      simp only [ptCopy2_8, Phi8, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
        tensorQ4, smul_eq_mul, wbLocalAW4, localPC, localQC, localQ, ptCopy2]
    · intro π
      -- Use party-by-party `ptCopy2_trace_duality`!
      have hduality : (tensorQ4 (fun j => localQC (π j)) * ptCopy2_8 sigma8).trace =
          (tensorQ4 (fun j => localPC (π j)) * sigma8).trace := by
        let ePT : (Q4_8 × Q4_8) ≃ (Q4_8 × Q4_8) :=
          { toFun := fun ⟨a, b⟩ =>
              (fun j c => if c = 2 then b j 2 else a j c, fun j c => if c = 2 then a j 2 else b j c)
            invFun := fun ⟨a, b⟩ =>
              (fun j c => if c = 2 then b j 2 else a j c, fun j c => if c = 2 then a j 2 else b j c)
            left_inv := fun ⟨a, b⟩ => by
              ext j c <;> (by_cases hc : c = 2 <;> simp [hc])
            right_inv := fun ⟨a, b⟩ => by
              ext j c <;> (by_cases hc : c = 2 <;> simp [hc]) }
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorQ4, ptCopy2_8, localQC,
          localPC, localQ, ptCopy2, Matrix.of_apply]
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp ePT]
        apply Finset.sum_congr rfl; rintro ⟨a, b⟩ _
        have ha : (fun j c => if c = 2 then a j 2 else if c = 2 then b j 2 else a j c) = a := by
          ext j c; by_cases hc : c = 2 <;> simp [hc]
        have hb : (fun j c => if c = 2 then b j 2 else if c = 2 then a j 2 else b j c) = b := by
          ext j c; by_cases hc : c = 2 <;> simp [hc]
        have ha1 : ∀ j : Fin 8, (fun c : Fin 3 => if c = 2 then a j 2 else if c = 2 then b j 2 else a j c) = a j := by
          intro j; ext c; by_cases hc : c = 2 <;> simp [hc]
        have hb1 : ∀ j : Fin 8, (fun c : Fin 3 => if c = 2 then b j 2 else if c = 2 then a j 2 else b j c) = b j := by
          intro j; ext c; by_cases hc : c = 2 <;> simp [hc]
        dsimp only [ePT, Equiv.coe_fn_mk]
        simp only [↓reduceIte]
        apply congrArg₂ (· * ·)
        · apply Finset.prod_congr rfl; intro j _
          rw [ha1 j, hb1 j]
        · exact congrArg₂ sigma8 hb ha
      change (tensorQ4 (fun j => localQC (π j)) * ptCopy2_8 sigma8).trace = (L8 π : ℂ)
      rw [hduality, htr π]
  exact ⟨hmem, htr, huniq, htrace1, hbose, ⟨hreal, hherm⟩, hmarg, hpt2_eq⟩

/-! ### Part 3: Clean `NUMERIC` Interface for the 190 Exact-Rational `LDL^T` Block Certificates -/

/-- **Finite 190-block exact rational `LDL^T` certificate (`NUMERIC`)**:
All 95 `ℂ[S_3]^{⊗ 8}` blocks `dickeBlockQ s3LocalAW4 L8` and all 95 `B_{2,1}(4)^{⊗ 8}` blocks
`dickeBlockQ wbLocalAW4 L8` are positive semidefinite as real matrices (certified in exact rational
arithmetic by `paper/ame-states-invariant-barriers/code/verify_all.py`). -/
structure Ame84RationalBlocksPSD : Prop where
  s3_blocks_psd : ∀ (k0 k1 k2 p : ℕ), k0 + k1 + k2 = 8 → 2 * p ≤ k2 →
    IsPSD (fun m' m : Fin (k2 - 2 * p + 1) => (dickeBlockQ s3LocalAW4 L8 k0 k1 k2 p m' m : ℝ))
  wb_blocks_psd : ∀ (k0 k1 k2 p : ℕ), k0 + k1 + k2 = 8 → 2 * p ≤ k2 →
    IsPSD (fun m' m : Fin (k2 - 2 * p + 1) => (dickeBlockQ wbLocalAW4 L8 k0 k1 k2 p m' m : ℝ))

/-- Soundness of exact rational `LDL^T` certification (`code/verify_all.py`):
if a symmetric matrix factors as `B i j = ∑ k, L i k * d k * L j k` with `d k ≥ 0`, then `IsPSD B`. -/
theorem isPSD_of_ldlt {α : Type*} [Fintype α] [DecidableEq α]
    (B L : α → α → ℝ) (d : α → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hfac : ∀ i j, B i j = ∑ k : α, L i k * d k * L j k) :
    IsPSD B := by
  intro v
  have heq : (∑ i : α, ∑ j : α, v i * B i j * v j) =
      ∑ k : α, d k * (∑ i : α, v i * L i k) ^ 2 := by
    simp_rw [hfac, Finset.mul_sum, Finset.sum_mul]
    calc ∑ i : α, ∑ j : α, ∑ k : α, v i * (L i k * d k * L j k) * v j
        = ∑ i : α, ∑ k : α, ∑ j : α, v i * (L i k * d k * L j k) * v j :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ k : α, ∑ i : α, ∑ j : α, v i * (L i k * d k * L j k) * v j := Finset.sum_comm
      _ = ∑ k : α, d k * (∑ i : α, v i * L i k) ^ 2 := by
          apply Finset.sum_congr rfl; intro k _
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
  rw [heq]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hd k) (sq_nonneg _))

/-- Bridge from real symmetric `IsPSD` to complex `Matrix.PosSemidef`. -/
lemma complex_posSemidef_of_real_isPSD {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (hH : M.IsHermitian)
    (hreal : ∀ i j, (M i j).im = 0)
    (hpsd : IsPSD (fun i j => (M i j).re)) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v => ?_⟩
  have hsym : ∀ i j, (M i j).re = (M j i).re := by
    intro i j
    have h := congrArg Complex.re (congrFun (congrFun hH.eq i) j)
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hquad_im : (star v ⬝ᵥ M.mulVec v).im = 0 := by
    have hst : star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v := by
      calc star (star v ⬝ᵥ M.mulVec v)
          = star (M.mulVec v) ⬝ᵥ v := by
            simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
            apply Finset.sum_congr rfl; intro x _; ring
        _ = (star v ᵥ* Mᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ M.mulVec v := by rw [hH.eq, Matrix.dotProduct_mulVec]
    have h := congrArg Complex.im hst
    simp only [RCLike.star_def, Complex.conj_im] at h; linarith
  have hquad_re : (star v ⬝ᵥ M.mulVec v).re =
      (∑ i : α, ∑ j : α, (v i).re * (M i j).re * (v j).re) +
      (∑ i : α, ∑ j : α, (v i).im * (M i j).re * (v j).im) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    have hterm : ∀ i j : α,
        (star (v i) * (M i j * v j)).re =
        (v i).re * (M i j).re * (v j).re + (v i).im * (M i j).re * (v j).im := by
      intro i j
      simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hreal i j]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
  rw [Complex.le_def, Complex.zero_re, Complex.zero_im, hquad_im, hquad_re]
  exact ⟨add_nonneg (hpsd (fun i => (v i).re)) (hpsd (fun i => (v i).im)), rfl⟩

/-- Helper: trace of product of two PSD complex matrices is real and non-negative (`Tr(A * B) ≥ 0`). -/
theorem trace_mul_nonneg_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨R, rfl⟩ := posSemidef_exists_conjTranspose_mul_self hA
  obtain ⟨S, rfl⟩ := posSemidef_exists_conjTranspose_mul_self hB
  -- `Tr(Rᴴ R Sᴴ S) = Tr((R Sᴴ)ᴴ (R Sᴴ)) = ∑ i j, |((R Sᴴ) i j)|^2 ≥ 0`!
  have htr : (Rᴴ * R * (Sᴴ * S)).trace = ∑ i : α, ∑ j : α, star ((R * Sᴴ) i j) * (R * Sᴴ) i j := by
    calc (Rᴴ * R * (Sᴴ * S)).trace
        = (S * (Rᴴ * R * Sᴴ)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = ((S * Rᴴ) * (R * Sᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((R * Sᴴ)ᴴ * (R * Sᴴ)).trace := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = ∑ j : α, ∑ i : α, star ((R * Sᴴ) i j) * (R * Sᴴ) i j := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = ∑ i : α, ∑ j : α, star ((R * Sᴴ) i j) * (R * Sᴴ) i j := Finset.sum_comm
  rw [htr, Complex.le_def, Complex.zero_re, Complex.zero_im]
  constructor
  · rw [Complex.re_sum]
    apply Finset.sum_nonneg; intro i _; rw [Complex.re_sum]
    apply Finset.sum_nonneg; intro j _
    simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg ((R * Sᴴ) i j).re, sq_nonneg ((R * Sᴴ) i j).im]
  · rw [Complex.im_sum]; symm; apply Finset.sum_eq_zero; intro i _
    rw [Complex.im_sum]; apply Finset.sum_eq_zero; intro j _
    simp only [RCLike.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- Unified global PSD conclusion for any `LocalAW4` from the 95 rational Dicke blocks. -/
theorem global_psd_of_dickeBlocksQ (A : LocalAW4) (L : (Fin 8 → S3) → ℚ)
    (hS8 : ∀ (π : Fin 8 → S3) (τ : Equiv.Perm (Fin 8)), L (π ∘ τ) = L π)
    (hinv : ∀ (π : Fin 8 → S3), L (fun j => (π j)⁻¹) = L π)
    (hblocks : ∀ (k0 k1 k2 p : ℕ), k0 + k1 + k2 = 8 → 2 * p ≤ k2 →
      IsPSD (fun m' m : Fin (k2 - 2 * p + 1) => (dickeBlockQ A L k0 k1 k2 p m' m : ℝ))) :
    (A.repOp (fun π => (L π : ℂ))).PosSemidef := by
  apply A.global_artin_wedderburn_psd (fun π => (L π : ℂ)) (fun π τ => by exact_mod_cast hS8 π τ)
  intro k0 k1 k2 hsum
  let M := A.rieszMatrix (fun π => (L π : ℂ)) k0 k1 k2 hsum
  -- `M` is Hermitian because every `tensorPauli P` is Hermitian and every coefficient in `M` is real!
  have hM_herm : M.IsHermitian := by
    unfold M LocalAW4.rieszMatrix
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have h2 : star ((2 : ℂ)⁻¹ ^ k2) = (2 : ℂ)⁻¹ ^ k2 := by simp
    rw [h2]; apply congrArg ((2 : ℂ)⁻¹ ^ k2 • ·)
    apply Finset.sum_congr rfl; intro P _
    rw [Matrix.conjTranspose_smul]
    have hP_herm : (tensorPauli P)ᴴ = tensorPauli P := by
      ext u v; simp only [Matrix.conjTranspose_apply, tensorPauli, Matrix.of_apply, star_prod]
      apply Finset.prod_congr rfl; intro j _
      have : (pauliMat (P j))ᴴ = pauliMat (P j) := by
        generalize P j = pj
        fin_cases pj <;> ext r s <;> fin_cases r <;> fin_cases s <;> simp [pauliMat]
      exact congrFun (congrFun this (u j)) (v j)
    rw [hP_herm]
    apply congrArg (· • tensorPauli P)
    have hmom : (∑ π : Fin 8 → S3,
        (∏ j : Fin 8,
          if _ : j.val < k0 then A.awCoeff 0 (π j)
          else if _ : j.val < k0 + k1 then A.awCoeff 1 (π j)
          else
            let idx : PauliIdx := P ⟨j.val - k0 - k1, by omega⟩
            match idx with
            | 0 => A.awCoeff 2 (π j)
            | 1 => A.awCoeff 4 (π j)
            | 2 => A.awCoeff 5 (π j)
            | 3 => A.awCoeff 3 (π j)) * (L π : ℂ)) =
        if Even (pauliCount P 2) then
          (A.sqrtK⁻¹) ^ (pauliCount P 1 + pauliCount P 2) *
            (ratMoment A L k0 k1 (pauliCount P 0) (pauliCount P 1) (pauliCount P 2) (pauliCount P 3) : ℂ)
        else 0 := riesz_pauli_moment A L hS8 hinv k0 k1 k2 hsum P
    trans (star (if Even (pauliCount P 2) then
          (A.sqrtK⁻¹) ^ (pauliCount P 1 + pauliCount P 2) *
            (ratMoment A L k0 k1 (pauliCount P 0) (pauliCount P 1) (pauliCount P 2) (pauliCount P 3) : ℂ)
        else 0))
    · exact congrArg star hmom
    · trans (if Even (pauliCount P 2) then
          (A.sqrtK⁻¹) ^ (pauliCount P 1 + pauliCount P 2) *
            (ratMoment A L k0 k1 (pauliCount P 0) (pauliCount P 1) (pauliCount P 2) (pauliCount P 3) : ℂ)
        else 0)
      · split_ifs <;> simp [A.star_sqrtK]
      · exact hmom.symm
  -- `M ∈ SpinAlg k2` because `riesz_pauli_moment` depends only on `pauliCount P` (`S_{k2}`-invariant)!
  have hM_spin : M ∈ SpinAlg k2 := by
    unfold M LocalAW4.rieszMatrix
    refine Subalgebra.smul_mem _ (sym_pauli_sum_mem_spinAlg _ ?_) _
    intro P τ
    have hcnt : ∀ q : PauliIdx, pauliCount (P ∘ τ) q = pauliCount P q := by
      intro q; unfold pauliCount
      refine Finset.card_bij (fun j _ => τ j) ?_ ?_ ?_
      · intro j hj; simp_all
      · intro j1 _ j2 _ h; exact τ.injective h
      · intro j hj; exact ⟨τ.symm j, by simpa using hj, by simp⟩
    have h1 := riesz_pauli_moment A L hS8 hinv k0 k1 k2 hsum (P ∘ τ)
    have h2 := riesz_pauli_moment A L hS8 hinv k0 k1 k2 hsum P
    calc _ = if Even (pauliCount (P ∘ τ) 2) then
              (A.sqrtK⁻¹) ^ (pauliCount (P ∘ τ) 1 + pauliCount (P ∘ τ) 2) *
                (ratMoment A L k0 k1 (pauliCount (P ∘ τ) 0) (pauliCount (P ∘ τ) 1)
                  (pauliCount (P ∘ τ) 2) (pauliCount (P ∘ τ) 3) : ℂ)
            else 0 := h1
      _ = if Even (pauliCount P 2) then
              (A.sqrtK⁻¹) ^ (pauliCount P 1 + pauliCount P 2) *
                (ratMoment A L k0 k1 (pauliCount P 0) (pauliCount P 1)
                  (pauliCount P 2) (pauliCount P 3) : ℂ)
            else 0 := by simp_rw [hcnt]
      _ = _ := h2.symm
  -- Apply `spinAlg_posSemidef_of_dickeBlocks`!
  apply spinAlg_posSemidef_of_dickeBlocks M hM_herm hM_spin
  intro p hp
  let r := k2 - 2 * p
  let A_mat : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := Matrix.of fun m' m =>
    star (singletDickeVec k2 p hp m') ⬝ᵥ M.mulVec (singletDickeVec k2 p hp m)
  let D (t : Fin (r + 1)) : ℝ := Real.sqrt (Nat.choose r t.val : ℝ) * (Real.sqrt (A.κ : ℝ)) ^ (t.val % 2)
  have hD_pos : ∀ t : Fin (r + 1), 0 < D t := fun t =>
    mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega : t.val ≤ r)))
      (pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast A.hκ)) _)
  have hB_eq : ∀ m' m : Fin (r + 1),
      (D m' : ℂ) * A_mat m' m * (D m : ℂ) = (dickeBlockQ A L k0 k1 k2 p m' m : ℂ) :=
    fun m' m => appendixB_block_entry_eq A L hS8 hinv k0 k1 k2 p hsum hp m' m
  have hA_herm : A_mat.IsHermitian := by
    ext m' m
    simp only [Matrix.conjTranspose_apply, A_mat, Matrix.of_apply]
    calc star (star (singletDickeVec k2 p hp m) ⬝ᵥ M.mulVec (singletDickeVec k2 p hp m'))
        = star (M.mulVec (singletDickeVec k2 p hp m')) ⬝ᵥ singletDickeVec k2 p hp m := by
          simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
          apply Finset.sum_congr rfl; intro x _; ring
      _ = (star (singletDickeVec k2 p hp m') ᵥ* Mᴴ) ⬝ᵥ singletDickeVec k2 p hp m := by rw [Matrix.star_mulVec]
      _ = star (singletDickeVec k2 p hp m') ⬝ᵥ M.mulVec (singletDickeVec k2 p hp m) := by
          rw [hM_herm.eq, Matrix.dotProduct_mulVec]
  have hA_real : ∀ m' m : Fin (r + 1), (A_mat m' m).im = 0 := by
    intro m' m
    have h := congrArg Complex.im (hB_eq m' m)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_zero,
      Complex.ratCast_im] at h
    have hne : D m' * D m ≠ 0 := ne_of_gt (mul_pos (hD_pos m') (hD_pos m))
    have hmul : (D m' * D m) * (A_mat m' m).im = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hA_re_eq : ∀ m' m : Fin (r + 1),
      D m' * (A_mat m' m).re * D m = (dickeBlockQ A L k0 k1 k2 p m' m : ℝ) := by
    intro m' m
    have h := congrArg Complex.re (hB_eq m' m)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero,
      Complex.ratCast_re] at h
    exact h
  have hA_psd_real : IsPSD (fun m' m => (A_mat m' m).re) := by
    rw [sylvester_diagonal_congruence (fun m' m => (A_mat m' m).re) D (fun t => ne_of_gt (hD_pos t))]
    have heq : (fun m' m => D m' * (A_mat m' m).re * D m) =
        fun m' m => (dickeBlockQ A L k0 k1 k2 p m' m : ℝ) := by
      ext m' m; exact hA_re_eq m' m
    rw [heq]
    exact hblocks k0 k1 k2 p hsum hp
  exact complex_posSemidef_of_real_isPSD A_mat hA_herm hA_real hA_psd_real

private lemma real_bose_of_globalW (M : Matrix Q4_8 Q4_8 ℂ)
    (hbose : ∀ g h : S3, globalW g * M = M ∧ M * globalW h = M)
    (g : S3) (a b : Fin 3 → Fin 8 → Fin 4) :
    (M (q4_8Equiv.symm (fun c => a (g c))) (q4_8Equiv.symm (fun c => b (g c)))).re =
    (M (q4_8Equiv.symm a) (q4_8Equiv.symm b)).re := by
  have hleft : ∀ (u v : Q4_8), (globalW g * M) u v = M (fun j c => u j (g c)) v := by
    intro u v
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun j c => u j (g c))]
    · have h1 : globalW g u (fun j c => u j (g c)) = 1 := by
        simp only [globalW, tensorQ4, Matrix.of_apply]
        exact Finset.prod_eq_one (fun j _ => by simp [localPC, localP])
      rw [h1, one_mul]
    · intro x _ hx
      have hne : ∃ j : Fin 8, ¬ ∀ c : Fin 3, u j (g c) = x j c := by
        by_contra hall; push Not at hall
        exact hx (funext fun j => funext fun c => (hall j c).symm)
      rcases hne with ⟨j, hj⟩
      have h0 : globalW g u x = 0 := by
        simp only [globalW, tensorQ4, Matrix.of_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [localPC, localP, hj])
      rw [h0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hright : ∀ (N : Matrix Q4_8 Q4_8 ℂ) (u v : Q4_8),
      (N * globalW g⁻¹) u v = N u (fun j c => v j (g c)) := by
    intro N u v
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun j c => v j (g c))]
    · have h2 : globalW g⁻¹ (fun j c => v j (g c)) v = 1 := by
        simp only [globalW, tensorQ4, Matrix.of_apply]
        exact Finset.prod_eq_one (fun j _ => by simp [localPC, localP])
      rw [h2, mul_one]
    · intro y _ hy
      have hne : ∃ j : Fin 8, ¬ ∀ c : Fin 3, y j (g⁻¹ c) = v j c := by
        by_contra hall; push Not at hall
        apply hy; funext j c
        have := hall j (g c); simpa using this
      rcases hne with ⟨j, hj⟩
      have hj' : ¬ ∀ c : Fin 3, y j (g.symm c) = v j c := hj
      have h0 : globalW g⁻¹ y v = 0 := by
        simp only [globalW, tensorQ4, Matrix.of_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [localPC, localP, hj'])
      rw [h0, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hconj : globalW g * M * globalW g⁻¹ = M := by
    rw [(hbose g g⁻¹).1, (hbose g g⁻¹).2]
  have hent := congrArg Complex.re (congrFun (congrFun hconj (q4_8Equiv.symm a)) (q4_8Equiv.symm b))
  rw [hright, hleft] at hent
  exact hent

/-- Helper: for any Hermitian Bose-symmetric operator `M` with `M ⪰ 0` and `M^{T_2} ⪰ 0`,
its real part satisfies `IsPSD (ptCopies C M_real)` for EVERY copy subset `C ⊆ {0, 1, 2}`. -/
private lemma real_copy_ppt_of_posSemidef (M : Matrix Q4_8 Q4_8 ℂ)
    (hH : Mᴴ = M)
    (hbose : ∀ g h : S3, globalW g * M = M ∧ M * globalW h = M)
    (hpsd : M.PosSemidef)
    (hpt2 : (ptCopy2_8 M).PosSemidef) :
    ∀ C : Finset (Fin 3),
      IsPSD (ptCopies C (fun (a b : Fin 3 → Fin 8 → Fin 4) =>
        (M (q4_8Equiv.symm a) (q4_8Equiv.symm b)).re)) := by
  let σR : (Fin 3 → Fin 8 → Fin 4) → (Fin 3 → Fin 8 → Fin 4) → ℝ :=
    fun a b => (M (q4_8Equiv.symm a) (q4_8Equiv.symm b)).re
  have hσR_sym : ∀ a b, σR a b = σR b a := by
    intro a b
    have hh := congrArg Complex.re (congrFun (congrFun hH (q4_8Equiv.symm a)) (q4_8Equiv.symm b))
    simpa [σR, Matrix.conjTranspose_apply] using hh.symm
  have hσR_bose : ∀ (g : S3) a b, σR (fun c => a (g c)) (fun c => b (g c)) = σR a b :=
    fun g a b => real_bose_of_globalW M hbose g a b
  have hσR_psd : IsPSD σR := by
    intro v
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (fun x => (v (q4_8Equiv x) : ℂ))
    have hre : 0 ≤ (star (fun x => (v (q4_8Equiv x) : ℂ)) ⬝ᵥ M.mulVec (fun x => (v (q4_8Equiv x) : ℂ))).re :=
      (Complex.le_def.mp hq).1
    have hsum_eq : (∑ a : Fin 3 → Fin 8 → Fin 4, ∑ b : Fin 3 → Fin 8 → Fin 4, v a * σR a b * v b) =
        (star (fun x => (v (q4_8Equiv x) : ℂ)) ⬝ᵥ M.mulVec (fun x => (v (q4_8Equiv x) : ℂ))).re := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
      refine Fintype.sum_equiv q4_8Equiv.symm _ _ (fun a => ?_)
      refine Fintype.sum_equiv q4_8Equiv.symm _ _ (fun b => ?_)
      simp only [Equiv.apply_symm_apply, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, Complex.mul_im, σR]
      ring
    rw [hsum_eq]; exact hre
  have hσR_pt2 : IsPSD (ptCopies {2} σR) := by
    intro v
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpt2).2 (fun x => (v (q4_8Equiv x) : ℂ))
    have hre : 0 ≤ (star (fun x => (v (q4_8Equiv x) : ℂ)) ⬝ᵥ (ptCopy2_8 M).mulVec (fun x => (v (q4_8Equiv x) : ℂ))).re :=
      (Complex.le_def.mp hq).1
    have hsum_eq : (∑ a : Fin 3 → Fin 8 → Fin 4, ∑ b : Fin 3 → Fin 8 → Fin 4, v a * ptCopies {2} σR a b * v b) =
        (star (fun x => (v (q4_8Equiv x) : ℂ)) ⬝ᵥ (ptCopy2_8 M).mulVec (fun x => (v (q4_8Equiv x) : ℂ))).re := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
      refine Fintype.sum_equiv q4_8Equiv.symm _ _ (fun a => ?_)
      refine Fintype.sum_equiv q4_8Equiv.symm _ _ (fun b => ?_)
      have hq1 : (fun j c => if c = 2 then q4_8Equiv.symm b j 2 else q4_8Equiv.symm a j c) =
          q4_8Equiv.symm (fun c => if c = 2 then b c else a c) := by
        funext j c; by_cases hc : c = 2 <;> simp [q4_8Equiv, hc]
      have hq2 : (fun j c => if c = 2 then q4_8Equiv.symm a j 2 else q4_8Equiv.symm b j c) =
          q4_8Equiv.symm (fun c => if c = 2 then a c else b c) := by
        funext j c; by_cases hc : c = 2 <;> simp [q4_8Equiv, hc]
      simp only [Equiv.apply_symm_apply, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, Complex.mul_im,
        ptCopies, ptCopy2_8, Matrix.of_apply, σR, Finset.mem_singleton, hq1, hq2]
      ring
    rw [hsum_eq]; exact hre
  exact bose_symmetric_copy_ppt_all σR hσR_sym hσR_bose hσR_psd hσR_pt2

/-- **Theorem 5 (`thm:ame84-barrier`, full operator-level barrier)**:
Assuming ONLY the finite 190-block exact rational `LDL^T` certificate `Ame84RationalBlocksPSD`
(verified in `code/verify_all.py`), the explicit unique operator `sigma8 ∈ Φ(ℂ[S_3]^{⊗ 8})`
satisfies ALL four properties of Theorem 5:
1. `Tr(sigma8) = 1`, `W_g * sigma8 = sigma8 * W_h = sigma8`, `sigma8^* = sigma8 = sigma8ᴴ`;
2. `Tr_{Rᶜ}(sigma8) = (I_{4^{|R|}} / 4^{|R|})^{⊗ 3}` for every `R ⊆ Fin 8` with `|R| ≤ 4`;
3. `sigma8.PosSemidef`;
4. `(ptCopy2_8 sigma8).PosSemidef` and `IsPSD (ptCopies C sigma8_real)` for EVERY copy subset
   `C ⊆ {0, 1, 2}`;
and consequently `0 ≤ Tr(Y * sigma8)` and `0 ≤ Tr(Z * sigma8^{T_2})` for all PSD `Y, Z`. -/
theorem theorem5_ame84_full_barrier (hcert : Ame84RationalBlocksPSD) :
    sigma8.PosSemidef ∧
    (ptCopy2_8 sigma8).PosSemidef ∧
    (∀ C : Finset (Fin 3),
      IsPSD (ptCopies C (fun (a b : Fin 3 → Fin 8 → Fin 4) =>
        (sigma8 (q4_8Equiv.symm a) (q4_8Equiv.symm b)).re))) ∧
    (∀ Y : Matrix Q4_8 Q4_8 ℂ, Y.PosSemidef → 0 ≤ (Y * sigma8).trace) ∧
    (∀ Z : Matrix Q4_8 Q4_8 ℂ, Z.PosSemidef → 0 ≤ (Z * ptCopy2_8 sigma8).trace) := by
  have hL := L8_unit_trace_and_symmetries
  have hprops := sigma8_operator_properties
  have hpsd_s3 : sigma8.PosSemidef :=
    global_psd_of_dickeBlocksQ s3LocalAW4 L8 hL.2.2.2 hL.2.2.1 hcert.s3_blocks_psd
  have hpsd_wb : (ptCopy2_8 sigma8).PosSemidef := by
    rw [hprops.2.2.2.2.2.2.2]
    exact global_psd_of_dickeBlocksQ wbLocalAW4 L8 hL.2.2.2 hL.2.2.1 hcert.wb_blocks_psd
  exact ⟨hpsd_s3, hpsd_wb,
    real_copy_ppt_of_posSemidef sigma8 hprops.2.2.2.2.2.1.2 hprops.2.2.2.2.1 hpsd_s3 hpsd_wb,
    fun Y hY => trace_mul_nonneg_of_posSemidef Y sigma8 hY hpsd_s3,
    fun Z hZ => trace_mul_nonneg_of_posSemidef Z (ptCopy2_8 sigma8) hZ hpsd_wb⟩

end

end InfoTheory.PaperProofs.AmeStatesInvariantBarriers