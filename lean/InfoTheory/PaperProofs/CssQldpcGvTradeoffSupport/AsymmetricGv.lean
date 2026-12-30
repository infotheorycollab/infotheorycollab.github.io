import InfoTheory.Problems.QuantumLdpcRateDistance
import InfoTheory.PaperProofs.QuantumLdpcCssTransport
import InfoTheory.PaperProofs.QuantumLdpcCssBlockMixing
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.MatchingCut
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.RsInner
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Asymmetric and symmetric CSS Gilbert–Varshamov attainment (`thm:asymmetric-gv`, `cor:symmetric-gv`)

Parametrized by the cited Leverrier–Zémor (2022/2024, Theorem 1) high-rate asymptotically good
binary CSS LDPC base family (`HasHighRateBaseFamily`), this module assembles:
1. `MatchingCut.lem_matching_cut` (random-matching cut expansion),
2. `RsInner.lem_rs_inner` (nested Reed–Solomon pure CSS inner code),
3. `QuantumLdpcCssBlockMixing.exists_css_of_block_distance` (reciprocal-scalar mixing),
4. Tightened locality accounting `w = m * Δ * (wb + 1)`,
to prove `thm_asymmetric_gv` and `cor_symmetric_gv` (yielding the frozen `ExistsQLDPCCSSCode`).
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.AsymmetricGv

open InfoTheory InfoTheory.Problems.QuantumLdpcRateDistance
open InfoTheory.PaperProofs.QuantumLdpcCssTransport
open InfoTheory.PaperProofs.QuantumLdpcCssBlockMixing
open InfoTheory.Solutions.QuantumLdpcRateDistanceSupport
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.MatchingCut
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.RsInner

/-- Asymmetric version of `ExistsQLDPCCSSCode` allowing distinct `X`- and `Z`-distances. -/
def ExistsQLDPCCSSCodeAsym (n k dX dZ w : ℕ) : Prop :=
  ∃ (mX mZ : ℕ)
    (Hx : Matrix (Fin mX) (Fin n) (ZMod 2))
    (Hz : Matrix (Fin mZ) (Fin n) (ZMod 2)),
    (∀ (i : Fin mX) (j : Fin mZ), ∑ t : Fin n, Hx i t * Hz j t = 0) ∧
    (∀ i : Fin mX, binWeight (fun t : Fin n => Hx i t) ≤ w) ∧
    (∀ t : Fin n, binWeight (fun i : Fin mX => Hx i t) ≤ w) ∧
    (∀ j : Fin mZ, binWeight (fun t : Fin n => Hz j t) ≤ w) ∧
    (∀ t : Fin n, binWeight (fun j : Fin mZ => Hz j t) ≤ w) ∧
    k + Module.finrank (ZMod 2) (rowSpace Hx) + Module.finrank (ZMod 2) (rowSpace Hz) ≤ n ∧
    (∀ v : Fin n → ZMod 2,
      (∀ i : Fin mX, ∑ t : Fin n, Hx i t * v t = 0) →
      v ∉ rowSpace Hz → dZ ≤ binWeight v) ∧
    (∀ v : Fin n → ZMod 2,
      (∀ j : Fin mZ, ∑ t : Fin n, Hz j t * v t = 0) →
      v ∉ rowSpace Hx → dX ≤ binWeight v)

theorem ExistsQLDPCCSSCodeAsym.toSym {n k d w : ℕ}
    (h : ExistsQLDPCCSSCodeAsym n k d d w) : ExistsQLDPCCSSCode n k d w := h

/-- External cited hypothesis: Leverrier–Zémor (2022, Thm. 1; 2024, Thm. 1), existence of
arbitrarily high-rate asymptotically good strict `wb`-LDPC binary CSS codes. -/
def HasHighRateBaseFamily : Prop :=
  ∀ ξ : ℝ, 0 < ξ →
    ∃ (wb : ℕ) (δb : ℝ), 0 < δb ∧ δb < 1 / 2 ∧
      ∀ N0 : ℕ, ∃ (n kb db : ℕ), N0 ≤ n ∧ 0 < n ∧
        (1 - ξ) * (n : ℝ) ≤ (kb : ℝ) ∧
        δb * (n : ℝ) ≤ (db : ℝ) ∧
        ExistsQLDPCCSSCode n kb db wb

/-- Asymmetric finite distance amplification by reciprocal scalar mixing, with an explicit
row/column weight bound `w_out` (allowing the tightened `m * Δ * (wb + 1)` bound). -/
theorem exists_css_asym_of_block_distance
    {B m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] [Algebra.IsSeparable (ZMod 2) K] [Fintype K]
    {mX mZ k dX dZ DZ DX SZ SX wOut : ℕ}
    (b : Module.Basis (Fin m) (ZMod 2) K)
    (Hx : Matrix (Fin mX) (Fin (B * m)) (ZMod 2))
    (Hz : Matrix (Fin mZ) (Fin (B * m)) (ZMod 2))
    (hcomm : ∀ i j, ∑ t, Hx i t * Hz j t = 0)
    (hxr_blk : ∀ i : Fin mX,
      (Finset.univ.filter fun j : Fin B => ∃ r : Fin m, Hx i (finProdFinEquiv (j, r)) ≠ 0).card * m ≤ wOut)
    (hzr_blk : ∀ i : Fin mZ,
      (Finset.univ.filter fun j : Fin B => ∃ r : Fin m, Hz i (finProdFinEquiv (j, r)) ≠ 0).card * m ≤ wOut)
    (hxc_blk : ∀ j : Fin B,
      (Finset.univ.filter fun i : Fin mX => ∃ r : Fin m, Hx i (finProdFinEquiv (j, r)) ≠ 0).card ≤ wOut)
    (hzc_blk : ∀ j : Fin B,
      (Finset.univ.filter fun i : Fin mZ => ∃ r : Fin m, Hz i (finProdFinEquiv (j, r)) ≠ 0).card ≤ wOut)
    (hk : k + Module.finrank (ZMod 2) (rowSpace Hx) +
      Module.finrank (ZMod 2) (rowSpace Hz) ≤ B * m)
    (hDZ : 0 < DZ) (hDX : 0 < DX)
    (hshortZ : ∀ u : Fin (B * m) → ZMod 2, Hx *ᵥ u = 0 →
      (blockSupport (blockCoordinates b u)).card < DZ → u ∈ rowSpace Hz)
    (hshortX : ∀ u : Fin (B * m) → ZMod 2, Hz *ᵥ u = 0 →
      (blockSupport (blockCoordinates b.traceDual u)).card < DX → u ∈ rowSpace Hx)
    (hSZ : (shortBlockWords b (rowSpace Hz) DZ).card ≤ SZ)
    (hSX : (shortBlockWords b.traceDual (rowSpace Hx) DX).card ≤ SX)
    (hcount : (lightBinaryWords (B * m) dZ).card * (SZ * Fintype.card K ^ (B + 1 - DZ)) +
      (lightBinaryWords (B * m) dX).card * (SX * Fintype.card K ^ (B + 1 - DX)) <
        (Fintype.card K - 1) ^ B) :
    ExistsQLDPCCSSCodeAsym (B * m) k dX dZ wOut := by
  classical
  let q := Fintype.card K
  let lightZ := lightBinaryWords (B * m) dZ
  let lightX := lightBinaryWords (B * m) dX
  let NZ := blockSpace b (LinearMap.ker Hx.mulVecLin)
  let NX := blockSpace b.traceDual (LinearMap.ker Hz.mulVecLin)
  let blocksZ := blockSpace b (rowSpace Hz)
  let blocksX := blockSpace b.traceDual (rowSpace Hx)
  let testZ := lightZ.map (blockCoordinates b).toEquiv.toEmbedding
  let testX := lightX.map (blockCoordinates b.traceDual).toEquiv.toEmbedding
  let targetZ := Finset.univ.filter fun u => u ∈ NZ ∧ u ∉ blocksZ
  let targetX := Finset.univ.filter fun u => u ∈ NX ∧ u ∉ blocksX
  have hsZ : ∀ u ∈ NZ, (blockSupport u).card < DZ → u ∈ blocksZ := by
    intro u hu hs
    obtain ⟨v, rfl⟩ := (blockCoordinates b).surjective u
    exact (blockCoordinates_mem_blockSpace ..).mpr
      (hshortZ v ((blockCoordinates_mem_blockSpace ..).mp hu) hs)
  have hsX : ∀ u ∈ NX, (blockSupport u).card < DX → u ∈ blocksX := by
    intro u hu hs
    obtain ⟨v, rfl⟩ := (blockCoordinates b.traceDual).surjective u
    exact (blockCoordinates_mem_blockSpace ..).mpr
      (hshortX v ((blockCoordinates_mem_blockSpace ..).mp hu) hs)
  have hcZ : scalarExclusionCount testZ targetZ ≤ lightZ.card * (SZ * q ^ (B + 1 - DZ)) := by
    refine (scalarExclusionCount_logical_le testZ NZ blocksZ hDZ hsZ).trans ?_
    rw [show testZ.card = lightZ.card from Finset.card_map _]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hSZ)
  have hcX : scalarExclusionCount testX targetX ≤ lightX.card * (SX * q ^ (B + 1 - DX)) := by
    refine (scalarExclusionCount_logical_le testX NX blocksX hDX hsX).trans ?_
    rw [show testX.card = lightX.card from Finset.card_map _]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hSX)
  obtain ⟨a, haZ, haX⟩ := exists_reciprocal_scalars_avoiding testZ testX targetZ targetX (by
    rw [Fintype.card_fin]
    exact (Nat.add_le_add hcZ hcX).trans_lt hcount)
  let P := scalarMatrix b a
  let Q := scalarMatrix b.traceDual fun i => (a i)⁻¹
  have hPQ : P * Qᵀ = 1 := scalarMatrix_mul_reciprocal_transpose b a
  have hQP : Q * Pᵀ = 1 := by
    simpa [P, Q] using congrArg Matrix.transpose hPQ
  -- Helper: block-diagonal `P` vanishes across distinct blocks
  have hblk_zero : ∀ (b' : Module.Basis (Fin m) (ZMod 2) K) (s : Fin B → Kˣ)
      (t u : Fin (B * m)), (finProdFinEquiv.symm t).1 ≠ (finProdFinEquiv.symm u).1 →
      scalarMatrix b' s t u = 0 := by
    intro b' s t u hne
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective u
    have hij : i ≠ i' := by simpa using hne
    let v : Fin (B * m) → ZMod 2 := Pi.single (finProdFinEquiv (i', j')) 1
    have hz : (fun k : Fin m => v (finProdFinEquiv (i, k))) = 0 := by
      funext k; dsimp only [v]; rw [Pi.single_eq_of_ne]
      · rfl
      · intro he; exact hij (congrArg Prod.fst (finProdFinEquiv.injective he))
    rw [scalarMatrix, LinearMap.toMatrix'_apply]
    change b'.equivFun (scaleBlocks s (blockCoordinates b' v) (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = 0
    rw [Equiv.symm_apply_apply]
    change b'.equivFun ((s i : K) * b'.equivFun.symm (fun k => v (finProdFinEquiv (i, k)))) j = 0
    rw [hz]; simp
  -- Tightened row and column weight bounds for `H * scalarMatrix b' s`
  have hrow_wt : ∀ {r : ℕ} (H : Matrix (Fin r) (Fin (B * m)) (ZMod 2))
      (b' : Module.Basis (Fin m) (ZMod 2) K) (s : Fin B → Kˣ) (i : Fin r),
      (Finset.univ.filter fun j : Fin B => ∃ t : Fin m, H i (finProdFinEquiv (j, t)) ≠ 0).card * m ≤ wOut →
      binWeight (fun u => (H * scalarMatrix b' s) i u) ≤ wOut := by
    intro r H b' s i hb
    let S := Finset.univ.filter fun j : Fin B => ∃ t : Fin m, H i (finProdFinEquiv (j, t)) ≠ 0
    let T := S.biUnion fun j => Finset.univ.image fun t : Fin m => finProdFinEquiv (j, t)
    have hsub : ∀ u, (H * scalarMatrix b' s) i u ≠ 0 → u ∈ T := by
      intro u hu
      rw [Matrix.mul_apply] at hu
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      have hHv : H i v ≠ 0 := left_ne_zero_of_mul hv
      have hSv : scalarMatrix b' s v u ≠ 0 := right_ne_zero_of_mul hv
      have hsame : (finProdFinEquiv.symm v).1 = (finProdFinEquiv.symm u).1 :=
        not_not.mp fun h => hSv (hblk_zero b' s v u h)
      obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective u
      obtain ⟨⟨jv, tv⟩, rfl⟩ := finProdFinEquiv.surjective v
      have hj_eq : jv = j := by simpa using hsame
      subst hj_eq
      exact Finset.mem_biUnion.mpr ⟨jv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, tv, hHv⟩,
        Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
    refine (binWeight_le_of_subset hsub).trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ j ∈ S, (Finset.univ.image fun t : Fin m => finProdFinEquiv (j, t)).card
        ≤ ∑ _j ∈ S, m := Finset.sum_le_sum fun j _ =>
          Finset.card_image_le.trans (by simp)
      _ = S.card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ wOut := hb
  have hcol_wt : ∀ {r : ℕ} (H : Matrix (Fin r) (Fin (B * m)) (ZMod 2))
      (b' : Module.Basis (Fin m) (ZMod 2) K) (s : Fin B → Kˣ) (u : Fin (B * m)),
      (Finset.univ.filter fun i : Fin r => ∃ t : Fin m,
        H i (finProdFinEquiv ((finProdFinEquiv.symm u).1, t)) ≠ 0).card ≤ wOut →
      binWeight (fun i => (H * scalarMatrix b' s) i u) ≤ wOut := by
    intro r H b' s u hb
    let j := (finProdFinEquiv.symm u).1
    let S := Finset.univ.filter fun i : Fin r => ∃ t : Fin m, H i (finProdFinEquiv (j, t)) ≠ 0
    refine (binWeight_le_of_subset fun i hi => ?_).trans hb
    rw [Matrix.mul_apply] at hi
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have hHv : H i v ≠ 0 := left_ne_zero_of_mul hv
    have hSv : scalarMatrix b' s v u ≠ 0 := right_ne_zero_of_mul hv
    have hsame : (finProdFinEquiv.symm v).1 = j :=
      not_not.mp fun h => hSv (hblk_zero b' s v u h)
    obtain ⟨⟨jv, tv⟩, rfl⟩ := finProdFinEquiv.surjective v
    have hj_eq : jv = j := by simpa using hsame
    subst hj_eq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, tv, hHv⟩
  refine ⟨mX, mZ, Hx * P, Hz * Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have h : (Hx * P) * (Hz * Q)ᵀ = 0 := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Hx P Qᵀ, hPQ, Matrix.mul_one]
      ext a c; exact hcomm a c
    have := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at this
    simpa [Matrix.mul_apply, mul_comm] using this
  · intro i; exact hrow_wt Hx b a i (hxr_blk i)
  · intro u; exact hcol_wt Hx b a u (hxc_blk _)
  · intro i; exact hrow_wt Hz b.traceDual _ i (hzr_blk i)
  · intro u; exact hcol_wt Hz b.traceDual _ u (hzc_blk _)
  · rw [finrank_rowSpace_mul Hx hPQ, finrank_rowSpace_mul Hz hQP]; exact hk
  · intro v hker hnot
    have htr := (zLogical_transport_iff Hx Hz hPQ v).mp ⟨(ker_iff_mulVec _ _).mp hker, hnot⟩
    by_contra! hlt
    have hback : P *ᵥ v = P *ᵥ v := rfl
    have ht : blockCoordinates b v ∈ testZ :=
      Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    apply haZ _ ht
    have heq : scaleBlocks a (blockCoordinates b v) = blockCoordinates b (P *ᵥ v) :=
      (blockCoordinates_scalarMatrix_mulVec b a v).symm
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (blockCoordinates_mem_blockSpace ..).mpr htr.1,
      fun hn => htr.2 ((blockCoordinates_mem_blockSpace ..).mp hn)⟩
  · intro v hker hnot
    have htr := (xLogical_transport_iff Hx Hz hPQ v).mp ⟨(ker_iff_mulVec _ _).mp hker, hnot⟩
    by_contra! hlt
    have ht : blockCoordinates b.traceDual v ∈ testX :=
      Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    apply haX _ ht
    have heq : scaleBlocks (fun i => (a i)⁻¹) (blockCoordinates b.traceDual v) =
        blockCoordinates b.traceDual (Q *ᵥ v) :=
      (blockCoordinates_scalarMatrix_mulVec b.traceDual (fun i => (a i)⁻¹) v).symm
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (blockCoordinates_mem_blockSpace ..).mpr htr.1,
      fun hn => htr.2 ((blockCoordinates_mem_blockSpace ..).mp hn)⟩

/-- Helper: `log 2 > 0` and `(1 - 2^(-m)) -> 1`, so `(h2(γ) - log_2(1 - 2^(-m))) / m < η / 4`
for sufficiently large `m`. -/
theorem exists_large_b_for_eta {Δ : ℕ} {γ η : ℝ} (hΔ : 1 ≤ Δ) (hη : 0 < η)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ b : ℕ, 1 ≤ b ∧ Δ ≤ 2 ^ b ∧ 2 ≤ b * Δ ∧
      (binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(b * Δ : ℤ))) / Real.log 2) /
        ((b * Δ : ℕ) : ℝ) < η / 4 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos_m : ∃ m0 : ℕ, 2 ≤ m0 ∧ (binaryEntropy γ + 1) / (m0 : ℝ) < η / 4 := by
    obtain ⟨m0, hm0⟩ := exists_nat_gt (max 2 ((binaryEntropy γ + 1) / (η / 4)))
    have hm0_2 : 2 ≤ m0 := by
      have : (2 : ℝ) ≤ (m0 : ℝ) := (le_max_left _ _).trans hm0.le
      exact_mod_cast this
    refine ⟨m0, hm0_2, ?_⟩
    have hm0_pos : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt : (binaryEntropy γ + 1) / (η / 4) < (m0 : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hm0
    rw [div_lt_iff₀ hm0_pos]
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < η / 4)] at hgt
    linarith
  obtain ⟨m0, hm0_2, hm0_lt⟩ := hpos_m
  let b : ℕ := max Δ m0
  have hb1 : 1 ≤ b := le_trans hΔ (le_max_left _ _)
  have hq : Δ ≤ 2 ^ b := le_trans (le_max_left _ _) (Nat.lt_two_pow_self.le)
  have hm_ge : m0 ≤ b * Δ := by
    calc m0 ≤ b := le_max_right _ _
      _ = b * 1 := (mul_one b).symm
      _ ≤ b * Δ := Nat.mul_le_mul_left b hΔ
  have hm2 : 2 ≤ b * Δ := hm0_2.trans hm_ge
  have hlog_le : -Real.log (1 - (2 : ℝ) ^ (-(b * Δ : ℤ))) / Real.log 2 ≤ 1 := by
    have hpow_le : (2 : ℝ) ^ (-(b * Δ : ℤ)) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (b * Δ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [show (-(b * Δ : ℤ)) = -((b * Δ : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
      have : (2 : ℝ) ^ (b * Δ) ≥ 2 := by simpa using h1
      exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    have hge_half : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(b * Δ : ℤ)) := by linarith
    have hl : Real.log (1 / 2) ≤ Real.log (1 - (2 : ℝ) ^ (-(b * Δ : ℤ))) :=
      Real.log_le_log (by norm_num) hge_half
    have hl2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [div_le_one hlog2]; linarith
  refine ⟨b, hb1, hq, hm2, ?_⟩
  have h1 : binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(b * Δ : ℤ))) / Real.log 2 ≤
      binaryEntropy γ + 1 := by linarith [show -Real.log (1 - (2 : ℝ) ^ (-(b * Δ : ℤ))) / Real.log 2 =
      -(Real.log (1 - (2 : ℝ) ^ (-(b * Δ : ℤ))) / Real.log 2) by ring]
  calc (binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(b * Δ : ℤ))) / Real.log 2) / ((b * Δ : ℕ) : ℝ)
      ≤ (binaryEntropy γ + 1) / ((b * Δ : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
    _ ≤ (binaryEntropy γ + 1) / (m0 : ℝ) := by
        apply div_le_div_of_nonneg_left _ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hm_ge)
        have h0 : 0 ≤ binaryEntropy γ := by
          unfold binaryEntropy negPLogP InfoTheory.log2
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h1 : 0 ≤ (if γ ≤ 0 then (0 : ℝ) else -γ * (Real.log γ / Real.log 2)) := by
            split_ifs with h
            · rfl
            · have hp : 0 < γ := lt_of_not_ge h
              exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
                (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp.le hγ1) hlog2.le)
          have h2 : 0 ≤ (if 1 - γ ≤ 0 then (0 : ℝ) else -(1 - γ) * (Real.log (1 - γ) / Real.log 2)) := by
            split_ifs with h
            · rfl
            · have hq : 0 < 1 - γ := lt_of_not_ge h
              exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
                (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hq.le (by linarith)) hlog2.le)
          exact add_nonneg h1 h2
        linarith
    _ < η / 4 := hm0_lt

/-! ## Reusable AEL Outer CSS Code Construction (Steps 1–4 of `thm:asymmetric-gv`) -/

/-- Right-block support of a binary vector on `n` blocks of `m` bits. -/
def blockSupp {n m : ℕ} (u : Fin (n * m) → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => ∃ r : Fin m, u (finProdFinEquiv (j, r)) ≠ 0

/-- Membership characterization for `rowSpace H` as linear combinations of rows. -/
theorem mem_rowSpace_iff_vecMul {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (u : Fin n → ZMod 2) :
    u ∈ rowSpace H ↔ ∃ α : Fin r → ZMod 2, α ᵥ* H = u := by
  have hset : { v : Fin n → ZMod 2 | ∃ i : Fin r, v = fun t : Fin n => H i t } =
      Set.range (fun i : Fin r => H i) := by
    ext v; simp [eq_comm]
  rw [rowSpace, hset, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨α, funext fun t => by simp [Matrix.vecMul, dotProduct]⟩
  · rintro ⟨α, rfl⟩
    exact ⟨α, funext fun t => by simp [Matrix.vecMul, dotProduct]⟩

theorem blockSupport_blockCoordinates_eq_blockSupp {n m : ℕ} {K : Type*} [Field K]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (b : Module.Basis (Fin m) (ZMod 2) K) (u : Fin (n * m) → ZMod 2) :
    blockSupport (blockCoordinates b u) = blockSupp u := by
  classical
  ext j
  constructor
  · intro hne
    have h1 : blockCoordinates b u j ≠ 0 := by
      simpa [blockSupport] using hne
    by_contra hall
    have hall' : ∀ r : Fin m, u (finProdFinEquiv (j, r)) = 0 := by
      intro r; by_contra hr
      exact hall (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr⟩)
    apply h1
    have hz : (fun r : Fin m => u (finProdFinEquiv (j, r))) = 0 := funext hall'
    change b.equivFun.symm (fun r => u (finProdFinEquiv (j, r))) = 0
    rw [hz, map_zero]
  · intro hmem
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hmem).2
    have h1 : blockCoordinates b u j ≠ 0 := fun hz => by
      have hfun : (fun t : Fin m => u (finProdFinEquiv (j, t))) = 0 := by
        funext t
        have := congrArg (fun f => f t) (congrArg b.equivFun hz)
        simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
        have heq : (blockCoordinates b) u j = b.equivFun.symm (fun s => u (finProdFinEquiv (j, s))) := rfl
        rw [heq] at this
        have hval := congrArg (fun f => f t) (b.equivFun.apply_symm_apply (fun s => u (finProdFinEquiv (j, s))))
        exact hval.symm.trans this
      exact hr (congrFun hfun r)
    simpa [blockSupport] using h1

/-- Binary entropy helper: `0 ≤ binaryEntropy δ` for `δ ∈ [0, 1]`. -/
theorem binaryEntropy_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : 0 ≤ binaryEntropy δ := by
  unfold binaryEntropy negPLogP InfoTheory.log2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      0 ≤ (if x ≤ 0 then (0 : ℝ) else -x * (Real.log x / Real.log 2)) := fun x hx0 hx1 => by
    split_ifs with h
    · rfl
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (lt_of_not_ge h).le hx1) hlog2.le)
  exact add_nonneg (ht δ h0 h1) (ht (1 - δ) (by linarith) (by linarith))

/-- Convert `lightBinaryWords_mul_exp_le_one` into base-2 entropy form. -/
theorem card_lightBinaryWords_le_two_pow {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    {n d : ℕ} (hd : ((d - 1 : ℕ) : ℝ) ≤ δ * (n : ℝ)) :
    ((lightBinaryWords n d).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy δ) := by
  have hmul := lightBinaryWords_mul_exp_le_one hδ hhalf hd
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < Real.exp ((n : ℝ) * (δ * Real.log δ + (1 - δ) * Real.log (1 - δ))) :=
    Real.exp_pos _
  have hle : ((lightBinaryWords n d).card : ℝ) ≤
      Real.exp (-(n : ℝ) * (δ * Real.log δ + (1 - δ) * Real.log (1 - δ))) := by
    have := (le_div_iff₀ hpos).mpr hmul
    rw [one_div, ← Real.exp_neg] at this
    simpa [neg_mul] using this
  refine hle.trans_eq ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  unfold binaryEntropy negPLogP InfoTheory.log2
  have h1 : ¬ δ ≤ 0 := not_le_of_gt hδ
  have h2 : ¬ 1 - δ ≤ 0 := by linarith
  simp only [h1, h2, ite_false]
  field_simp [hlog2.ne']; ring

/-- Short-stabilizer count bound: the number of binary vectors on `n` blocks of `m` bits with
block support size strictly below `⌊γ n⌋ + 1` is at most `2^(n * h2(γ) + γ * (n * m))`. -/
theorem card_short_blockSupp_le {n m : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγhalf : γ ≤ 1 / 2)
    (S : Finset (Fin (n * m) → ZMod 2))
    (hS : ∀ u ∈ S, (blockSupp u).card < Nat.floor (γ * (n : ℝ)) + 1) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * ((n * m : ℕ) : ℝ)) := by
  classical
  let d : ℕ := Nat.floor (γ * (n : ℝ)) + 1
  let supps := Finset.univ.filter fun U : Finset (Fin n) => U.card < d
  have hsupps_card : supps.card = (lightBinaryWords n d).card := by
    refine Finset.card_bij (fun U _ j => if j ∈ U then (1 : ZMod 2) else 0) ?_ ?_ ?_
    · intro U hU
      have hlt : U.card < d := (Finset.mem_filter.mp hU).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq : binWeight (fun j : Fin n => if j ∈ U then (1 : ZMod 2) else 0) = U.card := by
        unfold binWeight; congr 1; ext j; by_cases hj : j ∈ U <;> simp [hj]
      rwa [heq]
    · intro U₁ _ U₂ _ h
      ext j
      have hj := congrFun h j
      by_cases h1 : j ∈ U₁ <;> by_cases h2 : j ∈ U₂ <;> simp [h1, h2] at hj ⊢
    · intro v hv
      let U : Finset (Fin n) := Finset.univ.filter fun j => v j ≠ 0
      refine ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, ?_⟩
      funext j
      by_cases hj : v j = 0
      · simp [U, hj]
      · have h1 : v j = 1 := by
          have := v j |>.val_lt
          have hne : (v j).val ≠ 0 := fun h0 => hj (by
            have := ZMod.natCast_zmod_val (v j); rw [h0] at this; simpa using this.symm)
          have hval : (v j).val = 1 := by omega
          exact (ZMod.natCast_zmod_val (v j)).symm.trans (by simp [hval])
        simp [U, hj, h1]
  have hfib_le : ∀ U ∈ supps,
      (S.filter fun u => blockSupp u = U).card ≤ 2 ^ (m * Nat.floor (γ * (n : ℝ))) := by
    intro U hU
    have hUcard : U.card ≤ Nat.floor (γ * (n : ℝ)) := Nat.lt_succ_iff.mp (Finset.mem_filter.mp hU).2
    let f : (Fin (n * m) → ZMod 2) → (U × Fin m → ZMod 2) :=
      fun u p => u (finProdFinEquiv (p.1.val, p.2))
    have hinj : Set.InjOn f (S.filter fun u => blockSupp u = U) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : blockSupp u₁ = U := (Finset.mem_filter.mp hu₁).2
      have h2 : blockSupp u₂ = U := (Finset.mem_filter.mp hu₂).2
      funext t
      obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective t
      by_cases hj : j ∈ U
      · exact congrFun heq (⟨j, hj⟩, r)
      · have h01 : u₁ (finProdFinEquiv (j, r)) = 0 := by
          by_contra hnz
          exact hj (h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hnz⟩)
        have h02 : u₂ (finProdFinEquiv (j, r)) = 0 := by
          by_contra hnz
          exact hj (h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hnz⟩)
        rw [h01, h02]
    calc (S.filter fun u => blockSupp u = U).card
        ≤ Fintype.card (U × Fin m → ZMod 2) :=
            Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
      _ = 2 ^ (U.card * m) := by simp [Fintype.card_fun, Fintype.card_prod]
      _ ≤ 2 ^ (m * Nat.floor (γ * (n : ℝ))) :=
            Nat.pow_le_pow_right (by norm_num) (by rw [mul_comm]; exact Nat.mul_le_mul_left m hUcard)
  have hS_nat : S.card ≤ (lightBinaryWords n d).card * 2 ^ (m * Nat.floor (γ * (n : ℝ))) := by
    have hpart : S.card = ∑ U ∈ supps, (S.filter fun u => blockSupp u = U).card :=
      Finset.card_eq_sum_card_fiberwise fun u hu =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS u hu⟩
    rw [hpart]
    calc ∑ U ∈ supps, (S.filter fun u => blockSupp u = U).card
        ≤ ∑ _U ∈ supps, 2 ^ (m * Nat.floor (γ * (n : ℝ))) := Finset.sum_le_sum hfib_le
      _ = supps.card * 2 ^ (m * Nat.floor (γ * (n : ℝ))) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (lightBinaryWords n d).card * 2 ^ (m * Nat.floor (γ * (n : ℝ))) := by rw [hsupps_card]
  have hd_le : ((d - 1 : ℕ) : ℝ) ≤ γ * (n : ℝ) := by
    have : d - 1 = Nat.floor (γ * (n : ℝ)) := by simp [d]
    rw [this]; exact Nat.floor_le (by positivity)
  have hball := card_lightBinaryWords_le_two_pow hγ0 hγhalf hd_le
  have hpow_le : ((2 ^ (m * Nat.floor (γ * (n : ℝ))) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (γ * ((n * m : ℕ) : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have := Nat.floor_le (by positivity : 0 ≤ γ * (n : ℝ))
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  calc (S.card : ℝ)
      ≤ ((lightBinaryWords n d).card : ℝ) * ((2 ^ (m * Nat.floor (γ * (n : ℝ))) : ℕ) : ℝ) := by
          exact_mod_cast hS_nat
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ) * (2 : ℝ) ^ (γ * ((n * m : ℕ) : ℝ)) :=
          mul_le_mul hball hpow_le (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * ((n * m : ℕ) : ℝ)) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **Reusable AEL outer CSS code builder** (Steps 1–4 of `thm:asymmetric-gv`, shared with
`thm:pauli-hashing`). For any base sequence parameter `N0`, outputs an outer CSS code on
`Fin (n * m)` (`m = Δ * b`, `n ≥ N0`) with exact block distances `DX = ⌊τX n⌋ + 1`,
`DZ = ⌊τZ n⌋ + 1`, short-stabilizer counts bounded by `2^(n * h2(γ) + γ * (n * m))`,
rate `≥ (1 - ξ) * (k0 / Δ)`, and tightened block-weight bound `wOut = m * Δ * (wb + 1)`. -/
theorem build_ael_outer_css (wb : ℕ) {δb : ℝ} (hδb0 : 0 < δb) (hδb_half : δb < 1 / 2)
    {αX αZ τX τZ γ ξ : ℝ} {Δ b : ℕ}
    (hbase : ∀ N0 : ℕ, ∃ (n kb db : ℕ), N0 ≤ n ∧ 0 < n ∧
      (1 - ξ) * (n : ℝ) ≤ (kb : ℝ) ∧ δb * (n : ℝ) ≤ (db : ℝ) ∧
      ExistsQLDPCCSSCode n kb db wb)
    (hτX0 : 0 ≤ τX) (hτXα : τX < αX) (hαX1 : αX < 1)
    (hτZ0 : 0 ≤ τZ) (hτZα : τZ < αZ) (hαZ1 : αZ < 1)
    (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) (hγδ : γ ≤ δb)
    (hΔ2 : 2 ≤ Δ)
    (hΔcut : 6 * Real.log 2 / (γ * (min (αX - τX) (αZ - τZ)) ^ 2) < (Δ : ℝ))
    (haX1 : 1 ≤ Nat.ceil (αX * (Δ : ℝ)))
    (haZ1 : 1 ≤ Nat.ceil (αZ * (Δ : ℝ)))
    (hk0_pos : 1 ≤ Δ - Nat.ceil (αX * (Δ : ℝ)) - Nat.ceil (αZ * (Δ : ℝ)))
    (hb1 : 1 ≤ b) (hq : Δ ≤ 2 ^ b) :
    let aX := Nat.ceil (αX * (Δ : ℝ))
    let aZ := Nat.ceil (αZ * (Δ : ℝ))
    let k0 := Δ - aX - aZ
    let m := Δ * b
    ∀ N0 : ℕ, ∃ (n mX mZ k : ℕ)
      (Hx : Matrix (Fin mX) (Fin (n * m)) (ZMod 2))
      (Hz : Matrix (Fin mZ) (Fin (n * m)) (ZMod 2)),
      N0 ≤ n ∧ 1 ≤ n ∧
      (∀ i j, ∑ t, Hx i t * Hz j t = 0) ∧
      (∀ i : Fin mX,
        (Finset.univ.filter fun j : Fin n => ∃ r : Fin m, Hx i (finProdFinEquiv (j, r)) ≠ 0).card * m ≤
          m * Δ * (wb + 1)) ∧
      (∀ i : Fin mZ,
        (Finset.univ.filter fun j : Fin n => ∃ r : Fin m, Hz i (finProdFinEquiv (j, r)) ≠ 0).card * m ≤
          m * Δ * (wb + 1)) ∧
      (∀ j : Fin n,
        (Finset.univ.filter fun i : Fin mX => ∃ r : Fin m, Hx i (finProdFinEquiv (j, r)) ≠ 0).card ≤
          m * Δ * (wb + 1)) ∧
      (∀ j : Fin n,
        (Finset.univ.filter fun i : Fin mZ => ∃ r : Fin m, Hz i (finProdFinEquiv (j, r)) ≠ 0).card ≤
          m * Δ * (wb + 1)) ∧
      k + Module.finrank (ZMod 2) (rowSpace Hx) +
        Module.finrank (ZMod 2) (rowSpace Hz) ≤ n * m ∧
      (1 - ξ) * ((k0 : ℝ) / (Δ : ℝ)) * ((n * m : ℕ) : ℝ) ≤ (k : ℝ) ∧
      (∀ u : Fin (n * m) → ZMod 2, Hx *ᵥ u = 0 →
        (blockSupp u).card < Nat.floor (τZ * (n : ℝ)) + 1 → u ∈ rowSpace Hz) ∧
      (∀ u : Fin (n * m) → ZMod 2, Hz *ᵥ u = 0 →
        (blockSupp u).card < Nat.floor (τX * (n : ℝ)) + 1 → u ∈ rowSpace Hx) ∧
      ((Finset.univ.filter fun u : Fin (n * m) → ZMod 2 =>
          u ∈ rowSpace Hz ∧ (blockSupp u).card < Nat.floor (τZ * (n : ℝ)) + 1).card : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * ((n * m : ℕ) : ℝ)) ∧
      ((Finset.univ.filter fun u : Fin (n * m) → ZMod 2 =>
          u ∈ rowSpace Hx ∧ (blockSupp u).card < Nat.floor (τX * (n : ℝ)) + 1).card : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * ((n * m : ℕ) : ℝ)) := by
  classical
  dsimp only
  set aX := Nat.ceil (αX * (Δ : ℝ))
  set aZ := Nat.ceil (αZ * (Δ : ℝ))
  set k0 := Δ - aX - aZ
  set m := Δ * b
  intro N0
  obtain ⟨n, kb, db, hnN0, hn_pos, hkb_ge, hdb_ge,
    mXb, mZb, Hxb, Hzb, hcomm_b, hxr_b, hxc_b, hzr_b, hzc_b, hdim_b, hdz_b, hdx_b⟩ :=
    hbase (max N0 1)
  have hn1 : 1 ≤ n := (le_max_right N0 1).trans hnN0
  have hnN : N0 ≤ n := (le_max_left N0 1).trans hnN0
  -- Step 2: Nested RS inner code from `RsInner.lem_rs_inner`
  obtain ⟨SX, SZ, NX, NZ, EX, EZ,
    hSXNX, hSZNZ, hNXSZ, hNZSX, hSX_orth, hSZ_orth,
    hdimSX, hdimSZ, hdimNX, hdimNZ,
    hEX_inj, hEZ_inj, hEX_mem, hEZ_mem,
    hNX_sup, hNX_disj, hNZ_sup, hNZ_disj,
    hdot_EXZ, hdistNX, hdistNZ⟩ :=
    lem_rs_inner hΔ2 haX1 haZ1 hk0_pos hb1 hq
  -- Choose finite bases for `SX` and `SZ`
  let basSX : Module.Basis (Fin (b * aZ)) (ZMod 2) SX := Module.finBasisOfFinrankEq _ _ hdimSX
  let basSZ : Module.Basis (Fin (b * aX)) (ZMod 2) SZ := Module.finBasisOfFinrankEq _ _ hdimSZ
  -- Random-matching permutations from `MatchingCut.lem_matching_cut`
  obtain ⟨π, hcutX, hcutZ⟩ :=
    lem_matching_cut hτX0 hτXα hαX1 hτZ0 hτZα hαZ1 hγ0 hΔcut hn1
  -- AEL coordinate permutation `σ : Fin (n * m) ≃ Fin (n * m)`
  let midPerm : (Fin n × (Fin Δ × Fin b)) ≃ (Fin n × (Fin Δ × Fin b)) :=
    { toFun := fun ⟨i, e, j⟩ => (π e i, (e, j))
      invFun := fun ⟨i', e, j⟩ => ((π e).symm i', (e, j))
      left_inv := fun ⟨i, e, j⟩ => by simp
      right_inv := fun ⟨i', e, j⟩ => by simp }
  let σ : Fin (n * m) ≃ Fin (n * m) :=
    finProdFinEquiv.symm.trans <|
      (Equiv.prodCongr (Equiv.refl (Fin n)) finProdFinEquiv.symm).trans <|
      midPerm.trans <|
      (Equiv.prodCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finProdFinEquiv
  -- Helper: extract block `i : Fin n` from a vector on `Fin (n * m)`
  let blk {L : ℕ} (v : Fin (L * m) → ZMod 2) (i : Fin L) : Fin m → ZMod 2 :=
    fun r => v (finProdFinEquiv (i, r))
  -- Pre-permutation concatenated check matrices indexed by `Fin (n * (b * aZ) + (b * k0) * mXb)`
  let mX := n * (b * aZ) + (b * k0) * mXb
  let mZ := n * (b * aX) + (b * k0) * mZb
  let idxX : Fin mX ≃ (Fin n × Fin (b * aZ)) ⊕ (Fin (b * k0) × Fin mXb) :=
    (finSumFinEquiv.symm).trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)
  let idxZ : Fin mZ ≃ (Fin n × Fin (b * aX)) ⊕ (Fin (b * k0) × Fin mZb) :=
    (finSumFinEquiv.symm).trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)
  let HxCat : Matrix (Fin mX) (Fin (n * m)) (ZMod 2) := fun row t =>
    let ⟨i, r⟩ := finProdFinEquiv.symm t
    match idxX row with
    | Sum.inl ⟨i0, s⟩ => if i = i0 then (basSX s).val r else 0
    | Sum.inr ⟨c, p⟩ => Hxb p i * EX (Pi.single c 1) r
  let HzCat : Matrix (Fin mZ) (Fin (n * m)) (ZMod 2) := fun row t =>
    let ⟨i, r⟩ := finProdFinEquiv.symm t
    match idxZ row with
    | Sum.inl ⟨i0, s⟩ => if i = i0 then (basSZ s).val r else 0
    | Sum.inr ⟨c, q⟩ => Hzb q i * EZ (Pi.single c 1) r
  -- Apply AEL permutation `σ` to columns
  let Hx : Matrix (Fin mX) (Fin (n * m)) (ZMod 2) := fun row t => HxCat row (σ.symm t)
  let Hz : Matrix (Fin mZ) (Fin (n * m)) (ZMod 2) := fun row t => HzCat row (σ.symm t)
  have hblk_Hx_inl : ∀ rX i0 sX i, idxX rX = Sum.inl (i0, sX) →
      blk (HxCat rX) i = if i = i0 then (basSX sX).val else 0 := fun rX i0 sX i hx =>
    funext fun r => by
      dsimp only [blk, HxCat]; rw [Equiv.symm_apply_apply, hx]
      by_cases h : i = i0 <;> simp [h]
  have hblk_Hx_inr : ∀ rX c p i, idxX rX = Sum.inr (c, p) →
      blk (HxCat rX) i = Hxb p i • EX (Pi.single c 1) := fun rX c p i hx =>
    funext fun r => by
      dsimp only [blk, HxCat]; rw [Equiv.symm_apply_apply, hx]; rfl
  have hblk_Hz_inl : ∀ rZ j0 sZ i, idxZ rZ = Sum.inl (j0, sZ) →
      blk (HzCat rZ) i = if i = j0 then (basSZ sZ).val else 0 := fun rZ j0 sZ i hz =>
    funext fun r => by
      dsimp only [blk, HzCat]; rw [Equiv.symm_apply_apply, hz]
      by_cases h : i = j0 <;> simp [h]
  have hblk_Hz_inr : ∀ rZ c q i, idxZ rZ = Sum.inr (c, q) →
      blk (HzCat rZ) i = Hzb q i • EZ (Pi.single c 1) := fun rZ c q i hz =>
    funext fun r => by
      dsimp only [blk, HzCat]; rw [Equiv.symm_apply_apply, hz]; rfl
  -- Helper: inner product over `Fin (n * m)` equals sum of block inner products
  have hsum_blk : ∀ f g : Fin (n * m) → ZMod 2,
      ∑ t : Fin (n * m), f t * g t = ∑ i : Fin n, blk f i ⬝ᵥ blk g i := fun f g => by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    rfl
  -- Helper: permute columns preserves dot product
  have hsum_perm : ∀ f g : Fin (n * m) → ZMod 2,
      ∑ t : Fin (n * m), f (σ.symm t) * g (σ.symm t) = ∑ t : Fin (n * m), f t * g t :=
    fun f g => σ.symm.sum_comp fun t => f t * g t
  -- Helper: `finProdFinEquiv (i, r)` round-trips cleanly
  have hdiv : ∀ (i : Fin n) (r : Fin m), (finProdFinEquiv (i, r)).divNat = i := fun i r => by
    have := finProdFinEquiv.symm_apply_apply (i, r); exact congrArg Prod.fst this
  have hmod : ∀ (i : Fin n) (r : Fin m), (finProdFinEquiv (i, r)).modNat = r := fun i r => by
    have := finProdFinEquiv.symm_apply_apply (i, r); exact congrArg Prod.snd this
  -- 1. CSS orthogonality of `HxCat, HzCat` and hence `Hx, Hz`
  have hcommCat : ∀ rX rZ, ∑ t : Fin (n * m), HxCat rX t * HzCat rZ t = 0 := by
    intro rX rZ
    rw [hsum_blk]
    cases hx : idxX rX with
    | inl pairX =>
      rcases pairX with ⟨i0, sX⟩
      cases hz : idxZ rZ with
      | inl pairZ =>
        rcases pairZ with ⟨j0, sZ⟩
        apply Finset.sum_eq_zero; intro i _
        rw [hblk_Hx_inl rX i0 sX i hx, hblk_Hz_inl rZ j0 sZ i hz]
        by_cases h1 : i = i0 <;> by_cases h2 : i = j0
        · rw [ite_eq_left h1, ite_eq_left h2]
          exact hNXSZ _ (hSXNX (basSX sX).property) _ (basSZ sZ).property
        · rw [ite_eq_left h1, ite_eq_right h2, dotProduct_zero]
        · rw [ite_eq_right h1, zero_dotProduct]
        · rw [ite_eq_right h1, zero_dotProduct]
      | inr pairZ =>
        rcases pairZ with ⟨c, q⟩
        apply Finset.sum_eq_zero; intro i _
        rw [hblk_Hx_inl rX i0 sX i hx, hblk_Hz_inr rZ c q i hz]
        by_cases h1 : i = i0
        · rw [ite_eq_left h1, dotProduct_smul, hNZSX _ (hEZ_mem _) _ (basSX sX).property, smul_zero]
        · rw [ite_eq_right h1, zero_dotProduct]
    | inr pairX =>
      rcases pairX with ⟨cX, p⟩
      cases hz : idxZ rZ with
      | inl pairZ =>
        rcases pairZ with ⟨j0, sZ⟩
        apply Finset.sum_eq_zero; intro i _
        rw [hblk_Hx_inr rX cX p i hx, hblk_Hz_inl rZ j0 sZ i hz]
        by_cases h2 : i = j0
        · rw [ite_eq_left h2, smul_dotProduct, hNXSZ _ (hEX_mem _) _ (basSZ sZ).property, smul_zero]
        · rw [ite_eq_right h2, dotProduct_zero]
      | inr pairZ =>
        rcases pairZ with ⟨cZ, q⟩
        have hsum_eq : ∑ i : Fin n, blk (HxCat rX) i ⬝ᵥ blk (HzCat rZ) i =
            (∑ i : Fin n, Hxb p i * Hzb q i) * (EX (Pi.single cX 1) ⬝ᵥ EZ (Pi.single cZ 1)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hblk_Hx_inr rX cX p i hx, hblk_Hz_inr rZ cZ q i hz,
            smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        rw [hsum_eq, hcomm_b p q, zero_mul]
  have hcomm : ∀ rX rZ, ∑ t : Fin (n * m), Hx rX t * Hz rZ t = 0 := fun rX rZ => by
    rw [show (∑ t : Fin (n * m), Hx rX t * Hz rZ t) =
      ∑ t : Fin (n * m), HxCat rX (σ.symm t) * HzCat rZ (σ.symm t) from rfl]
    rw [hsum_perm, hcommCat]
  -- 2. Decomposition characterization of `ker HzCat`, `ker HxCat`, `rowSpace HxCat`, `rowSpace HzCat`
  -- Extract the coordinate equivalence `x ↦ (u_c, s_i)` on `NX^n` and `NZ^n`
  have hdecompX : ∀ x : Fin m → ZMod 2, x ∈ NX →
      ∃! (pair : (Fin (b * k0) → ZMod 2) × SX), x = EX pair.1 + pair.2.val := by
    intro x hx
    rw [hNX_sup] at hx
    obtain ⟨y, hy, s, hs, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u, rfl⟩ := hy
    refine ⟨⟨u, ⟨s, hs⟩⟩, rfl, ?_⟩
    rintro ⟨u', ⟨s', hs'⟩⟩ heq
    have hdiff : EX (u' - u) = s - s' := by
      have h1 : EX u' - EX u = s - s' := by
        have := congrArg (fun z => z - EX u - s') heq
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this.symm
      rwa [← map_sub] at h1
    have hmem_inf : EX (u' - u) ∈ LinearMap.range EX ⊓ SX :=
      ⟨⟨u' - u, rfl⟩, hdiff ▸ Submodule.sub_mem SX hs hs'⟩
    have hzero : EX (u' - u) = 0 := by
      rw [hNX_disj.eq_bot] at hmem_inf; exact hmem_inf
    have hu_eq : u' = u := sub_eq_zero.mp (hEX_inj (by rw [hzero, map_zero]))
    have hs_eq : s' = s := (sub_eq_zero.mp (by rw [← hdiff, hzero])).symm
    ext
    · exact congrFun hu_eq _
    · exact congrFun hs_eq _
  have hdecompZ : ∀ z : Fin m → ZMod 2, z ∈ NZ →
      ∃! (pair : (Fin (b * k0) → ZMod 2) × SZ), z = EZ pair.1 + pair.2.val := by
    intro z hz
    rw [hNZ_sup] at hz
    obtain ⟨y, hy, s, hs, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨v, rfl⟩ := hy
    refine ⟨⟨v, ⟨s, hs⟩⟩, rfl, ?_⟩
    rintro ⟨v', ⟨s', hs'⟩⟩ heq
    have hdiff : EZ (v' - v) = s - s' := by
      have h1 : EZ v' - EZ v = s - s' := by
        have := congrArg (fun w => w - EZ v - s') heq
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this.symm
      rwa [← map_sub] at h1
    have hmem_inf : EZ (v' - v) ∈ LinearMap.range EZ ⊓ SZ :=
      ⟨⟨v' - v, rfl⟩, hdiff ▸ Submodule.sub_mem SZ hs hs'⟩
    have hzero : EZ (v' - v) = 0 := by
      rw [hNZ_disj.eq_bot] at hmem_inf; exact hmem_inf
    have hv_eq : v' = v := sub_eq_zero.mp (hEZ_inj (by rw [hzero, map_zero]))
    have hs_eq : s' = s := (sub_eq_zero.mp (by rw [← hdiff, hzero])).symm
    ext
    · exact congrFun hv_eq _
    · exact congrFun hs_eq _
  -- Helper: `rowSpace HxCat` is the image of `(c ↦ rowSpace Hxb) × (i ↦ SX)`
  let encodeX : (Fin (b * k0) → Fin n → ZMod 2) → (Fin n → SX) → (Fin (n * m) → ZMod 2) :=
    fun u s t =>
      let ⟨i, r⟩ := finProdFinEquiv.symm t
      EX (fun c => u c i) r + (s i).val r
  let encodeZ : (Fin (b * k0) → Fin n → ZMod 2) → (Fin n → SZ) → (Fin (n * m) → ZMod 2) :=
    fun v s t =>
      let ⟨i, r⟩ := finProdFinEquiv.symm t
      EZ (fun c => v c i) r + (s i).val r
  have hblk_encodeX : ∀ u s i, blk (encodeX u s) i = EX (fun c => u c i) + (s i).val :=
    fun u s i => funext fun r => by simp [blk, encodeX, hdiv, hmod]
  have hblk_encodeZ : ∀ v s i, blk (encodeZ v s) i = EZ (fun c => v c i) + (s i).val :=
    fun v s i => funext fun r => by simp [blk, encodeZ, hdiv, hmod]
  have hkerZ_iff : ∀ x : Fin (n * m) → ZMod 2,
      HzCat *ᵥ x = 0 ↔ ∃ (u : Fin (b * k0) → Fin n → ZMod 2) (s : Fin n → SX),
        x = encodeX u s ∧ ∀ c, Hzb *ᵥ u c = 0 := by
    intro x
    constructor
    · intro hker
      have hblk_NX : ∀ i : Fin n, blk x i ∈ NX := by
        intro i
        refine (hSZ_orth (blk x i)).mp fun z hz => ?_
        have hz_eq : z = ∑ s : Fin (b * aX), basSZ.repr ⟨z, hz⟩ s • (basSZ s).val := by
          have h1 : (⟨z, hz⟩ : SZ).val = (∑ s : Fin (b * aX), basSZ.repr ⟨z, hz⟩ s • basSZ s).val :=
            congrArg Subtype.val (basSZ.sum_repr ⟨z, hz⟩).symm
          change (⟨z, hz⟩ : SZ).val = _
          rw [h1]; simp only [Submodule.coe_sum, SetLike.val_smul]
        rw [hz_eq, dotProduct_sum]
        apply Finset.sum_eq_zero; intro s _
        rw [dotProduct_smul]
        have h0 := congrFun hker (idxZ.symm (Sum.inl (i, s)))
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
        have heq_row : ∑ t : Fin (n * m), HzCat (idxZ.symm (Sum.inl (i, s))) t * x t =
            blk x i ⬝ᵥ (basSZ s).val := by
          rw [hsum_blk]
          rw [Finset.sum_eq_single i]
          · have hZ := hblk_Hz_inl (idxZ.symm (Sum.inl (i, s))) i s i (Equiv.apply_symm_apply _ _)
            rw [ite_eq_left rfl] at hZ
            rw [hZ, dotProduct_comm]
          · intro j _ hne
            have hZ := hblk_Hz_inl (idxZ.symm (Sum.inl (i, s))) i s j (Equiv.apply_symm_apply _ _)
            rw [ite_eq_right hne] at hZ
            rw [hZ, zero_dotProduct]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [heq_row] at h0
        rw [h0, smul_zero]
      let u : Fin (b * k0) → Fin n → ZMod 2 := fun c i =>
        (Classical.choose (hdecompX (blk x i) (hblk_NX i))).1 c
      let s : Fin n → SX := fun i =>
        (Classical.choose (hdecompX (blk x i) (hblk_NX i))).2
      have hx_eq : x = encodeX u s := by
        funext t
        obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective t
        have hsp := (Classical.choose_spec (hdecompX (blk x i) (hblk_NX i))).1
        have := congrFun hsp r
        have henc : encodeX u s (finProdFinEquiv (i, r)) = EX (fun c => u c i) r + (s i).val r := by
          dsimp only [encodeX]; rw [Equiv.symm_apply_apply]
        rw [henc]; exact this
      refine ⟨u, s, hx_eq, fun c => funext fun q => ?_⟩
      have h0 := congrFun hker (idxZ.symm (Sum.inr (c, q)))
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
      rw [hx_eq, hsum_blk] at h0
      have hrew : ∑ i : Fin n, blk (HzCat (idxZ.symm (Sum.inr (c, q)))) i ⬝ᵥ blk (encodeX u s) i =
          (Hzb *ᵥ u c) q := by
        change ∑ i : Fin n, blk (HzCat (idxZ.symm (Sum.inr (c, q)))) i ⬝ᵥ blk (encodeX u s) i =
          ∑ i : Fin n, Hzb q i * u c i
        refine Finset.sum_congr rfl fun i _ => ?_
        have hZ := hblk_Hz_inr (idxZ.symm (Sum.inr (c, q))) c q i (Equiv.apply_symm_apply _ _)
        rw [hZ, hblk_encodeX, smul_dotProduct, dotProduct_add,
          dotProduct_comm (EZ _) (s i).val, hNZSX _ (hEZ_mem _) _ (s i).property, add_zero,
          dotProduct_comm (EZ _), hdot_EXZ]
        simp [dotProduct, smul_eq_mul, Pi.single_apply]
      rwa [hrew] at h0
    · rintro ⟨u, s, rfl, hu⟩
      funext rZ
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [hsum_blk]
      cases hz : idxZ rZ with
      | inl pairZ =>
        rcases pairZ with ⟨i0, sZ⟩
        apply Finset.sum_eq_zero; intro i _
        have hZ := hblk_Hz_inl rZ i0 sZ i hz
        by_cases h1 : i = i0
        · rw [ite_eq_left h1] at hZ
          rw [hZ, hblk_encodeX, dotProduct_add,
            dotProduct_comm (basSZ sZ).val (EX _),
            hNXSZ _ (hEX_mem _) _ (basSZ sZ).property,
            dotProduct_comm (basSZ sZ).val (s i).val,
            hNXSZ _ (hSXNX (s i).property) _ (basSZ sZ).property, add_zero]
        · rw [ite_eq_right h1] at hZ
          rw [hZ, zero_dotProduct]
      | inr pairZ =>
        rcases pairZ with ⟨c, q⟩
        have hrew : ∑ i : Fin n, blk (HzCat rZ) i ⬝ᵥ blk (encodeX u s) i = (Hzb *ᵥ u c) q := by
          change ∑ i : Fin n, blk (HzCat rZ) i ⬝ᵥ blk (encodeX u s) i =
            ∑ i : Fin n, Hzb q i * u c i
          refine Finset.sum_congr rfl fun i _ => ?_
          have hZ := hblk_Hz_inr rZ c q i hz
          rw [hZ, hblk_encodeX, smul_dotProduct, dotProduct_add,
            dotProduct_comm (EZ _) (s i).val, hNZSX _ (hEZ_mem _) _ (s i).property, add_zero,
            dotProduct_comm (EZ _), hdot_EXZ]
          simp [dotProduct, smul_eq_mul, Pi.single_apply]
        rw [hrew, hu c]; rfl
  have hkerX_iff : ∀ z : Fin (n * m) → ZMod 2,
      HxCat *ᵥ z = 0 ↔ ∃ (v : Fin (b * k0) → Fin n → ZMod 2) (s : Fin n → SZ),
        z = encodeZ v s ∧ ∀ c, Hxb *ᵥ v c = 0 := by
    intro z
    constructor
    · intro hker
      have hblk_NZ : ∀ i : Fin n, blk z i ∈ NZ := by
        intro i
        refine (hSX_orth (blk z i)).mp fun x hx => ?_
        have hx_eq : x = ∑ s : Fin (b * aZ), basSX.repr ⟨x, hx⟩ s • (basSX s).val := by
          have h1 : (⟨x, hx⟩ : SX).val = (∑ s : Fin (b * aZ), basSX.repr ⟨x, hx⟩ s • basSX s).val :=
            congrArg Subtype.val (basSX.sum_repr ⟨x, hx⟩).symm
          change (⟨x, hx⟩ : SX).val = _
          rw [h1]; simp only [Submodule.coe_sum, SetLike.val_smul]
        rw [hx_eq, sum_dotProduct]
        apply Finset.sum_eq_zero; intro s _
        rw [smul_dotProduct]
        have h0 := congrFun hker (idxX.symm (Sum.inl (i, s)))
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
        have heq_row : ∑ t : Fin (n * m), HxCat (idxX.symm (Sum.inl (i, s))) t * z t =
            (basSX s).val ⬝ᵥ blk z i := by
          rw [hsum_blk]
          rw [Finset.sum_eq_single i]
          · have hX := hblk_Hx_inl (idxX.symm (Sum.inl (i, s))) i s i (Equiv.apply_symm_apply _ _)
            rw [ite_eq_left rfl] at hX
            rw [hX]
          · intro j _ hne
            have hX := hblk_Hx_inl (idxX.symm (Sum.inl (i, s))) i s j (Equiv.apply_symm_apply _ _)
            rw [ite_eq_right hne] at hX
            rw [hX, zero_dotProduct]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [heq_row] at h0
        rw [h0, smul_zero]
      let v : Fin (b * k0) → Fin n → ZMod 2 := fun c i =>
        (Classical.choose (hdecompZ (blk z i) (hblk_NZ i))).1 c
      let s : Fin n → SZ := fun i =>
        (Classical.choose (hdecompZ (blk z i) (hblk_NZ i))).2
      have hz_eq : z = encodeZ v s := by
        funext t
        obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective t
        have hsp := (Classical.choose_spec (hdecompZ (blk z i) (hblk_NZ i))).1
        have := congrFun hsp r
        have henc : encodeZ v s (finProdFinEquiv (i, r)) = EZ (fun c => v c i) r + (s i).val r := by
          dsimp only [encodeZ]; rw [Equiv.symm_apply_apply]
        rw [henc]; exact this
      refine ⟨v, s, hz_eq, fun c => funext fun p => ?_⟩
      have h0 := congrFun hker (idxX.symm (Sum.inr (c, p)))
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
      rw [hz_eq, hsum_blk] at h0
      have hrew : ∑ i : Fin n, blk (HxCat (idxX.symm (Sum.inr (c, p)))) i ⬝ᵥ blk (encodeZ v s) i =
          (Hxb *ᵥ v c) p := by
        change ∑ i : Fin n, blk (HxCat (idxX.symm (Sum.inr (c, p)))) i ⬝ᵥ blk (encodeZ v s) i =
          ∑ i : Fin n, Hxb p i * v c i
        refine Finset.sum_congr rfl fun i _ => ?_
        have hX := hblk_Hx_inr (idxX.symm (Sum.inr (c, p))) c p i (Equiv.apply_symm_apply _ _)
        rw [hX, hblk_encodeZ, smul_dotProduct, dotProduct_add,
          hNXSZ _ (hEX_mem _) _ (s i).property, add_zero, hdot_EXZ]
        simp [dotProduct, smul_eq_mul, Pi.single_apply]
      rwa [hrew] at h0
    · rintro ⟨v, s, rfl, hv⟩
      funext rX
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [hsum_blk]
      cases hx : idxX rX with
      | inl pairX =>
        rcases pairX with ⟨i0, sX⟩
        apply Finset.sum_eq_zero; intro i _
        have hX := hblk_Hx_inl rX i0 sX i hx
        by_cases h1 : i = i0
        · rw [ite_eq_left h1] at hX
          rw [hX, hblk_encodeZ, dotProduct_add,
            hNZSX _ (hEZ_mem _) _ (basSX sX).property,
            hNZSX _ (hSZNZ (s i).property) _ (basSX sX).property, add_zero]
        · rw [ite_eq_right h1] at hX
          rw [hX, zero_dotProduct]
      | inr pairX =>
        rcases pairX with ⟨c, p⟩
        have hrew : ∑ i : Fin n, blk (HxCat rX) i ⬝ᵥ blk (encodeZ v s) i = (Hxb *ᵥ v c) p := by
          change ∑ i : Fin n, blk (HxCat rX) i ⬝ᵥ blk (encodeZ v s) i =
            ∑ i : Fin n, Hxb p i * v c i
          refine Finset.sum_congr rfl fun i _ => ?_
          have hX := hblk_Hx_inr rX c p i hx
          rw [hX, hblk_encodeZ, smul_dotProduct, dotProduct_add,
            hNXSZ _ (hEX_mem _) _ (s i).property, add_zero, hdot_EXZ]
          simp [dotProduct, smul_eq_mul, Pi.single_apply]
        rw [hrew, hv c]; rfl
  -- Row-space characterizations
  have hrowX_iff : ∀ x : Fin (n * m) → ZMod 2,
      x ∈ rowSpace HxCat ↔ ∃ (u : Fin (b * k0) → Fin n → ZMod 2) (s : Fin n → SX),
        x = encodeX u s ∧ ∀ c, u c ∈ rowSpace Hxb := by
    intro x
    rw [mem_rowSpace_iff_vecMul]
    constructor
    · rintro ⟨α, rfl⟩
      let u : Fin (b * k0) → Fin n → ZMod 2 := fun c i =>
        ∑ p : Fin mXb, α (idxX.symm (Sum.inr (c, p))) * Hxb p i
      let s : Fin n → SX := fun i =>
        ∑ r : Fin (b * aZ), α (idxX.symm (Sum.inl (i, r))) • basSX r
      refine ⟨u, s, ?_, fun c => (mem_rowSpace_iff_vecMul Hxb (u c)).mpr
        ⟨fun p => α (idxX.symm (Sum.inr (c, p))), funext fun i => rfl⟩⟩
      funext t
      obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective t
      simp only [Matrix.vecMul, dotProduct, encodeX, Equiv.symm_apply_apply]
      rw [← idxX.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hL : ∑ i0 : Fin n, ∑ s0 : Fin (b * aZ),
          α (idxX.symm (Sum.inl (i0, s0))) * HxCat (idxX.symm (Sum.inl (i0, s0))) (finProdFinEquiv (i, r)) =
          (s i).val r := by
        rw [Finset.sum_eq_single i]
        · have hs_eq : (s i).val r = ∑ s0 : Fin (b * aZ), α (idxX.symm (Sum.inl (i, s0))) * (basSX s0).val r := by
            simp [s, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [hs_eq]
          refine Finset.sum_congr rfl fun s0 _ => ?_
          have hX := congrFun (hblk_Hx_inl (idxX.symm (Sum.inl (i, s0))) i s0 i (Equiv.apply_symm_apply _ _)) r
          rw [ite_eq_left rfl] at hX
          change α _ * blk (HxCat _) i r = _; rw [hX]
        · intro i0 _ hne; exact Finset.sum_eq_zero fun s0 _ => by
            have hX := congrFun (hblk_Hx_inl (idxX.symm (Sum.inl (i0, s0))) i0 s0 i (Equiv.apply_symm_apply _ _)) r
            rw [ite_eq_right hne.symm] at hX
            change α _ * blk (HxCat _) i r = 0; rw [hX]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : ∑ c : Fin (b * k0), ∑ p : Fin mXb,
          α (idxX.symm (Sum.inr (c, p))) * HxCat (idxX.symm (Sum.inr (c, p))) (finProdFinEquiv (i, r)) =
          EX (fun c => u c i) r := by
        have hu_sum : (fun c : Fin (b * k0) => u c i) =
            ∑ c : Fin (b * k0), u c i • Pi.single c (1 : ZMod 2) := by
          funext c; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hu_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        simp only [u, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hX := congrFun (hblk_Hx_inr (idxX.symm (Sum.inr (c, p))) c p i (Equiv.apply_symm_apply _ _)) r
        change α _ * blk (HxCat _) i r = _; rw [hX, Pi.smul_apply, smul_eq_mul]; ring
      rw [hL, hR, add_comm]
    · rintro ⟨u, s, rfl, hu⟩
      have hchoose : ∀ c, ∃ β : Fin mXb → ZMod 2, β ᵥ* Hxb = u c :=
        fun c => (mem_rowSpace_iff_vecMul Hxb (u c)).mp (hu c)
      let β : Fin (b * k0) → Fin mXb → ZMod 2 := fun c => Classical.choose (hchoose c)
      have hβ : ∀ c, β c ᵥ* Hxb = u c := fun c => Classical.choose_spec (hchoose c)
      let α : Fin mX → ZMod 2 := fun row =>
        match idxX row with
        | Sum.inl ⟨i, r⟩ => basSX.repr (s i) r
        | Sum.inr ⟨c, p⟩ => β c p
      refine ⟨α, ?_⟩
      funext t
      obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective t
      simp only [Matrix.vecMul, dotProduct, encodeX, Equiv.symm_apply_apply]
      rw [← idxX.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hL : ∑ i0 : Fin n, ∑ s0 : Fin (b * aZ),
          α (idxX.symm (Sum.inl (i0, s0))) * HxCat (idxX.symm (Sum.inl (i0, s0))) (finProdFinEquiv (i, r)) =
          (s i).val r := by
        rw [Finset.sum_eq_single i]
        · have hrep := congrFun (congrArg Subtype.val (basSX.sum_repr (s i))) r
          simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul] at hrep
          rw [← hrep]
          refine Finset.sum_congr rfl fun s0 _ => ?_
          have hX := congrFun (hblk_Hx_inl (idxX.symm (Sum.inl (i, s0))) i s0 i (Equiv.apply_symm_apply _ _)) r
          rw [ite_eq_left rfl] at hX
          change α _ * blk (HxCat _) i r = _; rw [hX]; simp [α]
        · intro i0 _ hne; exact Finset.sum_eq_zero fun s0 _ => by
            have hX := congrFun (hblk_Hx_inl (idxX.symm (Sum.inl (i0, s0))) i0 s0 i (Equiv.apply_symm_apply _ _)) r
            rw [ite_eq_right hne.symm] at hX
            change α _ * blk (HxCat _) i r = 0; rw [hX]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : ∑ c : Fin (b * k0), ∑ p : Fin mXb,
          α (idxX.symm (Sum.inr (c, p))) * HxCat (idxX.symm (Sum.inr (c, p))) (finProdFinEquiv (i, r)) =
          EX (fun c => u c i) r := by
        have hu_sum : (fun c : Fin (b * k0) => u c i) =
            ∑ c : Fin (b * k0), u c i • Pi.single c (1 : ZMod 2) := by
          funext c; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hu_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul, ← hβ c]
        simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hX := congrFun (hblk_Hx_inr (idxX.symm (Sum.inr (c, p))) c p i (Equiv.apply_symm_apply _ _)) r
        change α _ * blk (HxCat _) i r = _; rw [hX, Pi.smul_apply, smul_eq_mul]; simp [α]; ring
      rw [hL, hR, add_comm]
  have hrowZ_iff : ∀ z : Fin (n * m) → ZMod 2,
      z ∈ rowSpace HzCat ↔ ∃ (v : Fin (b * k0) → Fin n → ZMod 2) (s : Fin n → SZ),
        z = encodeZ v s ∧ ∀ c, v c ∈ rowSpace Hzb := by
    intro z
    rw [mem_rowSpace_iff_vecMul]
    constructor
    · rintro ⟨α, rfl⟩
      let v : Fin (b * k0) → Fin n → ZMod 2 := fun c i =>
        ∑ q : Fin mZb, α (idxZ.symm (Sum.inr (c, q))) * Hzb q i
      let s : Fin n → SZ := fun i =>
        ∑ r : Fin (b * aX), α (idxZ.symm (Sum.inl (i, r))) • basSZ r
      refine ⟨v, s, ?_, fun c => (mem_rowSpace_iff_vecMul Hzb (v c)).mpr
        ⟨fun q => α (idxZ.symm (Sum.inr (c, q))), funext fun i => rfl⟩⟩
      funext t
      obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective t
      simp only [Matrix.vecMul, dotProduct, encodeZ, Equiv.symm_apply_apply]
      rw [← idxZ.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hL : ∑ i0 : Fin n, ∑ s0 : Fin (b * aX),
          α (idxZ.symm (Sum.inl (i0, s0))) * HzCat (idxZ.symm (Sum.inl (i0, s0))) (finProdFinEquiv (i, r)) =
          (s i).val r := by
        rw [Finset.sum_eq_single i]
        · have hs_eq : (s i).val r = ∑ s0 : Fin (b * aX), α (idxZ.symm (Sum.inl (i, s0))) * (basSZ s0).val r := by
            simp [s, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [hs_eq]
          refine Finset.sum_congr rfl fun s0 _ => ?_
          have hZ := congrFun (hblk_Hz_inl (idxZ.symm (Sum.inl (i, s0))) i s0 i (Equiv.apply_symm_apply _ _)) r
          rw [ite_eq_left rfl] at hZ
          change α _ * blk (HzCat _) i r = _; rw [hZ]
        · intro i0 _ hne; exact Finset.sum_eq_zero fun s0 _ => by
            have hZ := congrFun (hblk_Hz_inl (idxZ.symm (Sum.inl (i0, s0))) i0 s0 i (Equiv.apply_symm_apply _ _)) r
            rw [ite_eq_right hne.symm] at hZ
            change α _ * blk (HzCat _) i r = 0; rw [hZ]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : ∑ c : Fin (b * k0), ∑ q : Fin mZb,
          α (idxZ.symm (Sum.inr (c, q))) * HzCat (idxZ.symm (Sum.inr (c, q))) (finProdFinEquiv (i, r)) =
          EZ (fun c => v c i) r := by
        have hv_sum : (fun c : Fin (b * k0) => v c i) =
            ∑ c : Fin (b * k0), v c i • Pi.single c (1 : ZMod 2) := by
          funext c; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        simp only [v, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hZ := congrFun (hblk_Hz_inr (idxZ.symm (Sum.inr (c, q))) c q i (Equiv.apply_symm_apply _ _)) r
        change α _ * blk (HzCat _) i r = _; rw [hZ, Pi.smul_apply, smul_eq_mul]; ring
      rw [hL, hR, add_comm]
    · rintro ⟨v, s, rfl, hv⟩
      have hchoose : ∀ c, ∃ β : Fin mZb → ZMod 2, β ᵥ* Hzb = v c :=
        fun c => (mem_rowSpace_iff_vecMul Hzb (v c)).mp (hv c)
      let β : Fin (b * k0) → Fin mZb → ZMod 2 := fun c => Classical.choose (hchoose c)
      have hβ : ∀ c, β c ᵥ* Hzb = v c := fun c => Classical.choose_spec (hchoose c)
      let α : Fin mZ → ZMod 2 := fun row =>
        match idxZ row with
        | Sum.inl ⟨i, r⟩ => basSZ.repr (s i) r
        | Sum.inr ⟨c, q⟩ => β c q
      refine ⟨α, ?_⟩
      funext t
      obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective t
      simp only [Matrix.vecMul, dotProduct, encodeZ, Equiv.symm_apply_apply]
      rw [← idxZ.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hL : ∑ i0 : Fin n, ∑ s0 : Fin (b * aX),
          α (idxZ.symm (Sum.inl (i0, s0))) * HzCat (idxZ.symm (Sum.inl (i0, s0))) (finProdFinEquiv (i, r)) =
          (s i).val r := by
        rw [Finset.sum_eq_single i]
        · have hrep := congrFun (congrArg Subtype.val (basSZ.sum_repr (s i))) r
          simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul] at hrep
          rw [← hrep]
          refine Finset.sum_congr rfl fun s0 _ => ?_
          have hZ := congrFun (hblk_Hz_inl (idxZ.symm (Sum.inl (i, s0))) i s0 i (Equiv.apply_symm_apply _ _)) r
          rw [ite_eq_left rfl] at hZ
          change α _ * blk (HzCat _) i r = _; rw [hZ]; simp [α]
        · intro i0 _ hne; exact Finset.sum_eq_zero fun s0 _ => by
            have hZ := congrFun (hblk_Hz_inl (idxZ.symm (Sum.inl (i0, s0))) i0 s0 i (Equiv.apply_symm_apply _ _)) r
            rw [ite_eq_right hne.symm] at hZ
            change α _ * blk (HzCat _) i r = 0; rw [hZ]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : ∑ c : Fin (b * k0), ∑ q : Fin mZb,
          α (idxZ.symm (Sum.inr (c, q))) * HzCat (idxZ.symm (Sum.inr (c, q))) (finProdFinEquiv (i, r)) =
          EZ (fun c => v c i) r := by
        have hv_sum : (fun c : Fin (b * k0) => v c i) =
            ∑ c : Fin (b * k0), v c i • Pi.single c (1 : ZMod 2) := by
          funext c; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul, ← hβ c]
        simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hZ := congrFun (hblk_Hz_inr (idxZ.symm (Sum.inr (c, q))) c q i (Equiv.apply_symm_apply _ _)) r
        change α _ * blk (HzCat _) i r = _; rw [hZ, Pi.smul_apply, smul_eq_mul]; simp [α]; ring
      rw [hL, hR, add_comm]
  -- 3. Dimension calculation via column-permutation invariance
  let permLin : (Fin (n * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n * m) → ZMod 2) :=
    { toFun := fun v t => v (σ.symm t)
      invFun := fun v t => v (σ t)
      left_inv := fun v => funext fun t => by simp
      right_inv := fun v => funext fun t => by simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrowX_perm : ∀ u, u ∈ rowSpace Hx ↔ permLin.symm u ∈ rowSpace HxCat := fun u => by
    rw [mem_rowSpace_iff_vecMul, mem_rowSpace_iff_vecMul]
    constructor
    · rintro ⟨α, rfl⟩; exact ⟨α, funext fun t => by simp [permLin, Hx, Matrix.vecMul, dotProduct]⟩
    · rintro ⟨α, hα⟩; exact ⟨α, funext fun t => by
        simpa [permLin, Hx, Matrix.vecMul, dotProduct] using congrFun hα (σ.symm t)⟩
  have hrowZ_perm : ∀ u, u ∈ rowSpace Hz ↔ permLin.symm u ∈ rowSpace HzCat := fun u => by
    rw [mem_rowSpace_iff_vecMul, mem_rowSpace_iff_vecMul]
    constructor
    · rintro ⟨α, rfl⟩; exact ⟨α, funext fun t => by simp [permLin, Hz, Matrix.vecMul, dotProduct]⟩
    · rintro ⟨α, hα⟩; exact ⟨α, funext fun t => by
        simpa [permLin, Hz, Matrix.vecMul, dotProduct] using congrFun hα (σ.symm t)⟩
  have hkerX_perm : ∀ u, Hx *ᵥ u = 0 ↔ HxCat *ᵥ permLin.symm u = 0 := fun u => by
    constructor <;> intro h <;> funext r
    · have := congrFun h r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, permLin, Hx, LinearEquiv.coe_symm_mk] at this ⊢
      rw [← σ.symm.sum_comp]; simpa using this
    · have := congrFun h r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, permLin, Hx, LinearEquiv.coe_symm_mk] at this ⊢
      rw [← σ.symm.sum_comp] at this; simpa using this
  have hkerZ_perm : ∀ u, Hz *ᵥ u = 0 ↔ HzCat *ᵥ permLin.symm u = 0 := fun u => by
    constructor <;> intro h <;> funext r
    · have := congrFun h r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, permLin, Hz, LinearEquiv.coe_symm_mk] at this ⊢
      rw [← σ.symm.sum_comp]; simpa using this
    · have := congrFun h r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, permLin, Hz, LinearEquiv.coe_symm_mk] at this ⊢
      rw [← σ.symm.sum_comp] at this; simpa using this
  -- Compute `finrank (rowSpace HxCat)` and `finrank (rowSpace HzCat)` via linear equivs
  have hdim_rowX : Module.finrank (ZMod 2) (rowSpace HxCat) =
      (b * k0) * Module.finrank (ZMod 2) (rowSpace Hxb) + n * (b * aZ) := by
    let fX : ((Fin (b * k0) → rowSpace Hxb) × (Fin n → SX)) →ₗ[ZMod 2] rowSpace HxCat :=
      { toFun := fun p => ⟨encodeX (fun c => (p.1 c).val) p.2,
          (hrowX_iff _).mpr ⟨fun c => (p.1 c).val, p.2, rfl, fun c => (p.1 c).property⟩⟩
        map_add' := fun p₁ p₂ => Subtype.ext (funext fun t => by
          dsimp only [encodeX]
          have hadd : (fun c => ((p₁.1 + p₂.1) c).val (finProdFinEquiv.symm t).1) =
              (fun c => (p₁.1 c).val (finProdFinEquiv.symm t).1) +
              (fun c => (p₂.1 c).val (finProdFinEquiv.symm t).1) := rfl
          rw [Prod.fst_add, Prod.snd_add, hadd, map_add]
          simp only [Pi.add_apply, Submodule.coe_add]
          ring)
        map_smul' := fun a p => Subtype.ext (funext fun t => by
          dsimp only [encodeX]
          have hsmul : (fun c => ((a • p.1) c).val (finProdFinEquiv.symm t).1) =
              a • (fun c => (p.1 c).val (finProdFinEquiv.symm t).1) := rfl
          rw [Prod.smul_fst, Prod.smul_snd, hsmul, map_smul]
          simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, RingHom.id_apply]
          ring) }
    let eX : ((Fin (b * k0) → rowSpace Hxb) × (Fin n → SX)) ≃ₗ[ZMod 2] rowSpace HxCat :=
      LinearEquiv.ofBijective fX
        ⟨fun p₁ p₂ h => by
          rcases p₁ with ⟨u₁, s₁⟩; rcases p₂ with ⟨u₂, s₂⟩
          have hall : ∀ i : Fin n, EX (fun c => (u₁ c).val i) + (s₁ i).val =
              EX (fun c => (u₂ c).val i) + (s₂ i).val := fun i =>
            funext fun r => by
              have := congrFun (congrArg Subtype.val h) (finProdFinEquiv (i, r))
              dsimp only [fX, LinearMap.coe_mk, AddHom.coe_mk, encodeX] at this
              rw [Equiv.symm_apply_apply] at this
              exact this
          have hpair : ∀ i : Fin n, (fun c => (u₁ c).val i) = (fun c => (u₂ c).val i) ∧ s₁ i = s₂ i :=
            fun i => by
              have hu := hdecompX (EX (fun c => (u₁ c).val i) + (s₁ i).val)
                (Submodule.add_mem _ (hEX_mem (fun c => (u₁ c).val i)) (hSXNX (s₁ i).property))
              have h12 := hu.unique (y₁ := ⟨fun c => (u₁ c).val i, s₁ i⟩)
                (y₂ := ⟨fun c => (u₂ c).val i, s₂ i⟩) rfl (hall i)
              exact ⟨congrArg Prod.fst h12, congrArg Prod.snd h12⟩
          apply Prod.ext
          · funext c; apply Subtype.ext; funext i; exact congrFun (hpair i).1 c
          · funext i; exact (hpair i).2,
         fun ⟨x, hx⟩ => by
          obtain ⟨u, s, rfl, hu⟩ := (hrowX_iff x).mp hx
          exact ⟨⟨fun c => ⟨u c, hu c⟩, s⟩, Subtype.ext rfl⟩⟩
    rw [← eX.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp [Finset.sum_const, smul_eq_mul, hdimSX]
  have hdim_rowZ : Module.finrank (ZMod 2) (rowSpace HzCat) =
      (b * k0) * Module.finrank (ZMod 2) (rowSpace Hzb) + n * (b * aX) := by
    let fZ : ((Fin (b * k0) → rowSpace Hzb) × (Fin n → SZ)) →ₗ[ZMod 2] rowSpace HzCat :=
      { toFun := fun p => ⟨encodeZ (fun c => (p.1 c).val) p.2,
          (hrowZ_iff _).mpr ⟨fun c => (p.1 c).val, p.2, rfl, fun c => (p.1 c).property⟩⟩
        map_add' := fun p₁ p₂ => Subtype.ext (funext fun t => by
          dsimp only [encodeZ]
          have hadd : (fun c => ((p₁.1 + p₂.1) c).val (finProdFinEquiv.symm t).1) =
              (fun c => (p₁.1 c).val (finProdFinEquiv.symm t).1) +
              (fun c => (p₂.1 c).val (finProdFinEquiv.symm t).1) := rfl
          rw [Prod.fst_add, Prod.snd_add, hadd, map_add]
          simp only [Pi.add_apply, Submodule.coe_add]
          ring)
        map_smul' := fun a p => Subtype.ext (funext fun t => by
          dsimp only [encodeZ]
          have hsmul : (fun c => ((a • p.1) c).val (finProdFinEquiv.symm t).1) =
              a • (fun c => (p.1 c).val (finProdFinEquiv.symm t).1) := rfl
          rw [Prod.smul_fst, Prod.smul_snd, hsmul, map_smul]
          simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, RingHom.id_apply]
          ring) }
    let eZ : ((Fin (b * k0) → rowSpace Hzb) × (Fin n → SZ)) ≃ₗ[ZMod 2] rowSpace HzCat :=
      LinearEquiv.ofBijective fZ
        ⟨fun p₁ p₂ h => by
          rcases p₁ with ⟨v₁, s₁⟩; rcases p₂ with ⟨v₂, s₂⟩
          have hall : ∀ i : Fin n, EZ (fun c => (v₁ c).val i) + (s₁ i).val =
              EZ (fun c => (v₂ c).val i) + (s₂ i).val := fun i =>
            funext fun r => by
              have := congrFun (congrArg Subtype.val h) (finProdFinEquiv (i, r))
              dsimp only [fZ, LinearMap.coe_mk, AddHom.coe_mk, encodeZ] at this
              rw [Equiv.symm_apply_apply] at this
              exact this
          have hpair : ∀ i : Fin n, (fun c => (v₁ c).val i) = (fun c => (v₂ c).val i) ∧ s₁ i = s₂ i :=
            fun i => by
              have hv := hdecompZ (EZ (fun c => (v₁ c).val i) + (s₁ i).val)
                (Submodule.add_mem _ (hEZ_mem (fun c => (v₁ c).val i)) (hSZNZ (s₁ i).property))
              have h12 := hv.unique (y₁ := ⟨fun c => (v₁ c).val i, s₁ i⟩)
                (y₂ := ⟨fun c => (v₂ c).val i, s₂ i⟩) rfl (hall i)
              exact ⟨congrArg Prod.fst h12, congrArg Prod.snd h12⟩
          apply Prod.ext
          · funext c; apply Subtype.ext; funext i; exact congrFun (hpair i).1 c
          · funext i; exact (hpair i).2,
         fun ⟨z, hz⟩ => by
          obtain ⟨v, s, rfl, hv⟩ := (hrowZ_iff z).mp hz
          exact ⟨⟨fun c => ⟨v c, hv c⟩, s⟩, Subtype.ext rfl⟩⟩
    rw [← eZ.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp [Finset.sum_const, smul_eq_mul, hdimSZ]
  have hfin_X_eq : Module.finrank (ZMod 2) (rowSpace Hx) = Module.finrank (ZMod 2) (rowSpace HxCat) := by
    let e : rowSpace Hx ≃ₗ[ZMod 2] rowSpace HxCat :=
      LinearEquiv.ofBijective
        { toFun := fun x => ⟨permLin.symm x.val, (hrowX_perm x.val).mp x.property⟩
          map_add' := fun _ _ => Subtype.ext rfl
          map_smul' := fun _ _ => Subtype.ext rfl }
        ⟨fun x y h => Subtype.ext (permLin.symm.injective (congrArg Subtype.val h)),
         fun y => ⟨⟨permLin y.val, (hrowX_perm _).mpr (by simpa using y.property)⟩, Subtype.ext (by simp)⟩⟩
    exact e.finrank_eq
  have hfin_Z_eq : Module.finrank (ZMod 2) (rowSpace Hz) = Module.finrank (ZMod 2) (rowSpace HzCat) := by
    let e : rowSpace Hz ≃ₗ[ZMod 2] rowSpace HzCat :=
      LinearEquiv.ofBijective
        { toFun := fun z => ⟨permLin.symm z.val, (hrowZ_perm z.val).mp z.property⟩
          map_add' := fun _ _ => Subtype.ext rfl
          map_smul' := fun _ _ => Subtype.ext rfl }
        ⟨fun x y h => Subtype.ext (permLin.symm.injective (congrArg Subtype.val h)),
         fun y => ⟨⟨permLin y.val, (hrowZ_perm _).mpr (by simpa using y.property)⟩, Subtype.ext (by simp)⟩⟩
    exact e.finrank_eq
  let k : ℕ := (b * k0) * kb
  have hk_dim : k + Module.finrank (ZMod 2) (rowSpace Hx) +
      Module.finrank (ZMod 2) (rowSpace Hz) ≤ n * m := by
    rw [hfin_X_eq, hfin_Z_eq, hdim_rowX, hdim_rowZ]
    have hm_eq : b * aZ + b * aX + b * k0 = m := by
      have : aZ + aX + k0 = Δ := by simp [k0]; omega
      calc b * aZ + b * aX + b * k0 = b * (aZ + aX + k0) := by ring
        _ = b * Δ := by rw [this]
        _ = m := mul_comm b Δ
    calc k + ((b * k0) * Module.finrank (ZMod 2) (rowSpace Hxb) + n * (b * aZ)) +
          ((b * k0) * Module.finrank (ZMod 2) (rowSpace Hzb) + n * (b * aX))
        = (b * k0) * (kb + Module.finrank (ZMod 2) (rowSpace Hxb) +
            Module.finrank (ZMod 2) (rowSpace Hzb)) + n * (b * aZ + b * aX) := by
              simp only [k]; ring
      _ ≤ (b * k0) * n + n * (b * aZ + b * aX) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hdim_b) _
      _ = n * (b * aZ + b * aX + b * k0) := by ring
      _ = n * m := by rw [hm_eq]
  have hk_rate : (1 - ξ) * ((k0 : ℝ) / (Δ : ℝ)) * ((n * m : ℕ) : ℝ) ≤ (k : ℝ) := by
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrew : (1 - ξ) * ((k0 : ℝ) / (Δ : ℝ)) * ((n * m : ℕ) : ℝ) =
        ((b * k0 : ℕ) : ℝ) * ((1 - ξ) * (n : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      field_simp [hΔ_pos.ne']
    rw [hrew]
    have hk_cast : (k : ℝ) = ((b * k0 : ℕ) : ℝ) * (kb : ℝ) := by simp [k]
    rw [hk_cast]
    exact mul_le_mul_of_nonneg_left hkb_ge (Nat.cast_nonneg _)
  -- 4. Outer block distance and cut expansion (`hshortZ`, `hshortX`)
  have hcut_step : ∀ (x : Fin (n * m) → ZMod 2) (aS : ℕ) (αS τS : ℝ)
      (hα_le : αS * (Δ : ℝ) ≤ (aS : ℝ))
      (hτS0 : 0 ≤ τS)
      (hcut_S : ∀ U T : Finset (Fin n), γ * (n : ℝ) ≤ (U.card : ℝ) → (T.card : ℝ) ≤ τS * (n : ℝ) →
        (matchingCutCount π U T : ℝ) < αS * (Δ : ℝ) * (U.card : ℝ))
      (hT_lt : (blockSupp x).card < Nat.floor (τS * (n : ℝ)) + 1)
      (hU_min : ∀ i ∈ blockSupp (permLin.symm x),
        aS + 1 ≤ (Finset.univ.filter fun e : Fin Δ =>
          ∃ j : Fin b, blk (permLin.symm x) i (finProdFinEquiv (e, j)) ≠ 0).card),
      ((blockSupp (permLin.symm x)).card : ℝ) < γ * (n : ℝ) := by
    intro x aS αS τS hα_le hτS0 hcut_S hT_lt hU_min
    let U := blockSupp (permLin.symm x)
    let T := blockSupp x
    have hT_le : (T.card : ℝ) ≤ τS * (n : ℝ) := by
      have : T.card ≤ Nat.floor (τS * (n : ℝ)) := Nat.lt_succ_iff.mp hT_lt
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le (mul_nonneg hτS0 (Nat.cast_nonneg n)))
    by_contra hU_ge
    push Not at hU_ge
    have hU_pos : 0 < U.card := by
      have : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le (mul_pos hγ0 (Nat.cast_pos.mpr (by omega))) hU_ge
      exact_mod_cast this
    have hcount_ge : (aS + 1) * U.card ≤ matchingCutCount π U T := by
      unfold matchingCutCount
      calc (aS + 1) * U.card
          = ∑ _i ∈ U, (aS + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ U, (Finset.univ.filter fun e : Fin Δ =>
              ∃ j : Fin b, blk (permLin.symm x) i (finProdFinEquiv (e, j)) ≠ 0).card :=
            Finset.sum_le_sum hU_min
        _ ≤ ∑ i ∈ U, (Finset.univ.filter fun e : Fin Δ => π e i ∈ T).card := by
            apply Finset.sum_le_sum; intro i _
            apply Finset.card_le_card; intro e he
            obtain ⟨j, hj⟩ := (Finset.mem_filter.mp he).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              finProdFinEquiv (e, j), ?_⟩⟩
            have hσ : σ.symm (finProdFinEquiv (π e i, finProdFinEquiv (e, j))) =
                finProdFinEquiv (i, finProdFinEquiv (e, j)) := by
              dsimp only [σ, midPerm]
              simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk]
              simp [Equiv.prodCongr_apply]
            have : x (finProdFinEquiv (π e i, finProdFinEquiv (e, j))) =
                blk (permLin.symm x) i (finProdFinEquiv (e, j)) := by
              change x (finProdFinEquiv (π e i, finProdFinEquiv (e, j))) =
                x (σ (finProdFinEquiv (i, finProdFinEquiv (e, j))))
              have hσ' : σ (finProdFinEquiv (i, finProdFinEquiv (e, j))) =
                  finProdFinEquiv (π e i, finProdFinEquiv (e, j)) :=
                (σ.symm_apply_eq.mp hσ).symm
              rw [hσ']
            exact this ▸ hj
        _ = ∑ i ∈ U, (Finset.univ.filter fun e : Fin Δ => π e i ∈ T).card := rfl
        _ ≤ ∑ e : Fin Δ, (U.filter fun u : Fin n => π e u ∈ T).card := by
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
            exact (Finset.sum_comm).le
    have hcard_cut : matchingCutCount π U T = ∑ e : Fin Δ, (U.filter fun u : Fin n => π e u ∈ T).card := rfl
    have hstrict : αS * (Δ : ℝ) * (U.card : ℝ) < (matchingCutCount π U T : ℝ) := by
      have hU_rpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_pos
      have h2 : αS * (Δ : ℝ) * (U.card : ℝ) < ((aS + 1 : ℕ) : ℝ) * (U.card : ℝ) :=
        mul_lt_mul_of_pos_right (by push_cast; linarith) hU_rpos
      have h3 : ((aS + 1 : ℕ) : ℝ) * (U.card : ℝ) ≤ (matchingCutCount π U T : ℝ) := by
        exact_mod_cast hcount_ge
      exact lt_of_lt_of_le h2 h3
    linarith [hcut_S U T hU_ge hT_le]
  have hshortZ : ∀ x : Fin (n * m) → ZMod 2, Hx *ᵥ x = 0 →
      (blockSupp x).card < Nat.floor (τZ * (n : ℝ)) + 1 → x ∈ rowSpace Hz := by
    intro x hker hT_lt
    -- Actually wait: `Hx *ᵥ x = 0` means `x` is a Z-normalizer! So `blk (permLin.symm x) i ∈ NZ`
    have hkerC : HxCat *ᵥ permLin.symm x = 0 := (hkerX_perm x).mp hker
    obtain ⟨v, s, hxeq, hv⟩ := (hkerX_iff (permLin.symm x)).mp hkerC
    have hU_min : ∀ i ∈ blockSupp (permLin.symm x),
        aZ + 1 ≤ (Finset.univ.filter fun e : Fin Δ =>
          ∃ j : Fin b, blk (permLin.symm x) i (finProdFinEquiv (e, j)) ≠ 0).card := by
      intro i hi
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).2
      have hmem : blk (permLin.symm x) i ∈ NZ := by
        rw [hxeq, hblk_encodeZ]; exact Submodule.add_mem _ (hEZ_mem _) (hSZNZ (s i).property)
      have hne : blk (permLin.symm x) i ≠ 0 := fun h0 => hr (congrFun h0 r)
      exact hdistNZ _ hmem hne
    have hU_lt : ((blockSupp (permLin.symm x)).card : ℝ) < γ * (n : ℝ) :=
      hcut_step x aZ αZ τZ (Nat.le_ceil _) hτZ0 hcutZ hT_lt hU_min
    have hvc : ∀ c, v c ∈ rowSpace Hzb := by
      intro c
      by_contra hnot
      have hw : db ≤ binWeight (v c) := hdz_b (v c) (fun p => congrFun (hv c) p) hnot
      have hsub : binWeight (v c) ≤ (blockSupp (permLin.symm x)).card := by
        apply Finset.card_le_card; intro i hi
        have hnz : v c i ≠ 0 := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hall; push Not at hall
        have h0 : blk (permLin.symm x) i = 0 := funext hall
        rw [hxeq, hblk_encodeZ] at h0
        have hpair := (hdecompZ 0 (Submodule.zero_mem _)).unique
          (y₁ := ⟨fun c' => v c' i, s i⟩) (y₂ := ⟨0, 0⟩) h0.symm (by simp)
        exact hnz (congrFun (congrArg Prod.fst hpair) c)
      have hle : δb * (n : ℝ) ≤ ((blockSupp (permLin.symm x)).card : ℝ) :=
        hdb_ge.trans (by exact_mod_cast (hw.trans hsub))
      have hγn : γ * (n : ℝ) ≤ δb * (n : ℝ) := mul_le_mul_of_nonneg_right hγδ (Nat.cast_nonneg n)
      linarith
    exact (hrowZ_perm x).mpr ((hrowZ_iff _).mpr ⟨v, s, hxeq, hvc⟩)
  have hshortX : ∀ x : Fin (n * m) → ZMod 2, Hz *ᵥ x = 0 →
      (blockSupp x).card < Nat.floor (τX * (n : ℝ)) + 1 → x ∈ rowSpace Hx := by
    intro x hker hT_lt
    have hkerC : HzCat *ᵥ permLin.symm x = 0 := (hkerZ_perm x).mp hker
    obtain ⟨u, s, hxeq, hu⟩ := (hkerZ_iff (permLin.symm x)).mp hkerC
    have hU_min : ∀ i ∈ blockSupp (permLin.symm x),
        aX + 1 ≤ (Finset.univ.filter fun e : Fin Δ =>
          ∃ j : Fin b, blk (permLin.symm x) i (finProdFinEquiv (e, j)) ≠ 0).card := by
      intro i hi
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).2
      have hmem : blk (permLin.symm x) i ∈ NX := by
        rw [hxeq, hblk_encodeX]; exact Submodule.add_mem _ (hEX_mem _) (hSXNX (s i).property)
      have hne : blk (permLin.symm x) i ≠ 0 := fun h0 => hr (congrFun h0 r)
      exact hdistNX _ hmem hne
    have hU_lt : ((blockSupp (permLin.symm x)).card : ℝ) < γ * (n : ℝ) :=
      hcut_step x aX αX τX (Nat.le_ceil _) hτX0 hcutX hT_lt hU_min
    have huc : ∀ c, u c ∈ rowSpace Hxb := by
      intro c
      by_contra hnot
      have hw : db ≤ binWeight (u c) := hdx_b (u c) (fun p => congrFun (hu c) p) hnot
      have hsub : binWeight (u c) ≤ (blockSupp (permLin.symm x)).card := by
        apply Finset.card_le_card; intro i hi
        have hnz : u c i ≠ 0 := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hall; push Not at hall
        have h0 : blk (permLin.symm x) i = 0 := funext hall
        rw [hxeq, hblk_encodeX] at h0
        have hpair := (hdecompX 0 (Submodule.zero_mem _)).unique
          (y₁ := ⟨fun c' => u c' i, s i⟩) (y₂ := ⟨0, 0⟩) h0.symm (by simp)
        exact hnz (congrFun (congrArg Prod.fst hpair) c)
      have hle : δb * (n : ℝ) ≤ ((blockSupp (permLin.symm x)).card : ℝ) :=
        hdb_ge.trans (by exact_mod_cast (hw.trans hsub))
      have hγn : γ * (n : ℝ) ≤ δb * (n : ℝ) := mul_le_mul_of_nonneg_right hγδ (Nat.cast_nonneg n)
      linarith
    exact (hrowX_perm x).mpr ((hrowX_iff _).mpr ⟨u, s, hxeq, huc⟩)
  -- 5. Short-stabilizer count bounds via `card_short_blockSupp_le`
  have hSZ_bound :
      ((Finset.univ.filter fun u : Fin (n * m) → ZMod 2 =>
          u ∈ rowSpace Hz ∧ (blockSupp u).card < Nat.floor (τZ * (n : ℝ)) + 1).card : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * ((n * m : ℕ) : ℝ)) := by
    let S := Finset.univ.filter fun u : Fin (n * m) → ZMod 2 =>
      u ∈ rowSpace Hz ∧ (blockSupp u).card < Nat.floor (τZ * (n : ℝ)) + 1
    let S' := S.image permLin.symm
    have hcard_eq : S'.card = S.card :=
      Finset.card_image_of_injective S permLin.symm.injective
    rw [← hcard_eq]
    refine card_short_blockSupp_le hγ0 hγhalf.le S' fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have ⟨hxrow, hT_lt⟩ := (Finset.mem_filter.mp hx).2
    have hker : Hx *ᵥ x = 0 := by
      rw [mem_rowSpace_iff_vecMul] at hxrow
      obtain ⟨α, rfl⟩ := hxrow
      funext rX
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.zero_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun rZ _ => ?_
      have h0 := hcomm rX rZ
      have : ∑ t, Hx rX t * (α rZ * Hz rZ t) = α rZ * ∑ t, Hx rX t * Hz rZ t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      rw [this, h0, mul_zero]
    have hkerC : HxCat *ᵥ permLin.symm x = 0 := (hkerX_perm x).mp hker
    obtain ⟨v, s, hxeq, _⟩ := (hkerX_iff (permLin.symm x)).mp hkerC
    have hU_min : ∀ i ∈ blockSupp (permLin.symm x),
        aZ + 1 ≤ (Finset.univ.filter fun e : Fin Δ =>
          ∃ j : Fin b, blk (permLin.symm x) i (finProdFinEquiv (e, j)) ≠ 0).card := by
      intro i hi
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).2
      have hmem : blk (permLin.symm x) i ∈ NZ := by
        rw [hxeq, hblk_encodeZ]; exact Submodule.add_mem _ (hEZ_mem _) (hSZNZ (s i).property)
      exact hdistNZ _ hmem (fun h0 => hr (congrFun h0 r))
    have hU_lt := hcut_step x aZ αZ τZ (Nat.le_ceil _) hτZ0 hcutZ hT_lt hU_min
    exact Nat.lt_succ_iff.mpr (Nat.le_floor hU_lt.le)
  have hSX_bound :
      ((Finset.univ.filter fun u : Fin (n * m) → ZMod 2 =>
          u ∈ rowSpace Hx ∧ (blockSupp u).card < Nat.floor (τX * (n : ℝ)) + 1).card : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * ((n * m : ℕ) : ℝ)) := by
    let S := Finset.univ.filter fun u : Fin (n * m) → ZMod 2 =>
      u ∈ rowSpace Hx ∧ (blockSupp u).card < Nat.floor (τX * (n : ℝ)) + 1
    let S' := S.image permLin.symm
    have hcard_eq : S'.card = S.card :=
      Finset.card_image_of_injective S permLin.symm.injective
    rw [← hcard_eq]
    refine card_short_blockSupp_le hγ0 hγhalf.le S' fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have ⟨hxrow, hT_lt⟩ := (Finset.mem_filter.mp hx).2
    have hker : Hz *ᵥ x = 0 := by
      rw [mem_rowSpace_iff_vecMul] at hxrow
      obtain ⟨α, rfl⟩ := hxrow
      funext rZ
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.zero_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun rX _ => ?_
      have h0 := hcomm rX rZ
      have : ∑ t, Hz rZ t * (α rX * Hx rX t) = α rX * ∑ t, Hx rX t * Hz rZ t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      rw [this, h0, mul_zero]
    have hkerC : HzCat *ᵥ permLin.symm x = 0 := (hkerZ_perm x).mp hker
    obtain ⟨u, s, hxeq, _⟩ := (hkerZ_iff (permLin.symm x)).mp hkerC
    have hU_min : ∀ i ∈ blockSupp (permLin.symm x),
        aX + 1 ≤ (Finset.univ.filter fun e : Fin Δ =>
          ∃ j : Fin b, blk (permLin.symm x) i (finProdFinEquiv (e, j)) ≠ 0).card := by
      intro i hi
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).2
      have hmem : blk (permLin.symm x) i ∈ NX := by
        rw [hxeq, hblk_encodeX]; exact Submodule.add_mem _ (hEX_mem _) (hSXNX (s i).property)
      exact hdistNX _ hmem (fun h0 => hr (congrFun h0 r))
    have hU_lt := hcut_step x aX αX τX (Nat.le_ceil _) hτX0 hcutX hT_lt hU_min
    exact Nat.lt_succ_iff.mpr (Nat.le_floor hU_lt.le)
  -- 6. Tightened block-weight bounds `m * Δ * (wb + 1)`
  have hσ_blk : ∀ (j : Fin n) (r : Fin m),
      (finProdFinEquiv.symm (σ.symm (finProdFinEquiv (j, r)))).1 =
        (π (finProdFinEquiv.symm r).1).symm j := fun j r => by
    dsimp only [σ, midPerm]
    simp [Equiv.symm_trans_apply, Equiv.prodCongr_apply]
  have hσ_fwd : ∀ (i : Fin n) (r : Fin m),
      (finProdFinEquiv.symm (σ (finProdFinEquiv (i, r)))).1 =
        π (finProdFinEquiv.symm r).1 i := fun i r => by
    dsimp only [σ, midPerm]
    simp [Equiv.trans_apply, Equiv.prodCongr_apply]
  have haZ_le : aZ ≤ Δ := by omega
  have haX_le : aX ≤ Δ := by omega
  have hk0_le : k0 ≤ Δ := by omega
  have hxr_blk : ∀ row : Fin mX,
      (Finset.univ.filter fun j : Fin n => ∃ r : Fin m, Hx row (finProdFinEquiv (j, r)) ≠ 0).card * m ≤
        m * Δ * (wb + 1) := by
    intro row
    have hcard_le : (Finset.univ.filter fun j : Fin n => ∃ r : Fin m, Hx row (finProdFinEquiv (j, r)) ≠ 0).card ≤
        Δ * (wb + 1) := by
      cases hx : idxX row with
      | inl pair =>
        rcases pair with ⟨i0, _s⟩
        refine (Finset.card_le_card_of_injOn (t := Finset.univ.image fun e : Fin Δ => π e i0)
          id (fun j hj => ?_) (fun _ _ _ _ h => h)).trans ?_
        · obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hj).2
          have hfst := hσ_blk j r
          have hnz : HxCat row (σ.symm (finProdFinEquiv (j, r))) ≠ 0 := hr
          have hi_eq : (finProdFinEquiv.symm (σ.symm (finProdFinEquiv (j, r)))).1 = i0 := by
            by_contra hne
            dsimp only [HxCat] at hnz; rw [hx] at hnz
            exact hnz (ite_eq_right hne)
          refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(finProdFinEquiv.symm r).1, Finset.mem_univ _, ?_⟩)
          have := congrArg (π (finProdFinEquiv.symm r).1) (hfst.symm.trans hi_eq)
          simpa using this.symm
        · exact Finset.card_image_le.trans (by
            calc (Finset.univ : Finset (Fin Δ)).card = Δ := by simp
              _ ≤ Δ * (wb + 1) := Nat.le_mul_of_pos_right Δ (Nat.succ_pos wb))
      | inr pair =>
        rcases pair with ⟨_c, p⟩
        let Lset := Finset.univ.filter fun i : Fin n => Hxb p i ≠ 0
        have hLcard : Lset.card ≤ wb := hxr_b p
        refine (Finset.card_le_card_of_injOn
          (t := Lset.biUnion fun i => Finset.univ.image fun e : Fin Δ => π e i)
          id (fun j hj => ?_) (fun _ _ _ _ h => h)).trans ?_
        · obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hj).2
          have hfst := hσ_blk j r
          set i := (finProdFinEquiv.symm (σ.symm (finProdFinEquiv (j, r)))).1
          have hnz : Hxb p i ≠ 0 := by
            change HxCat row (σ.symm (finProdFinEquiv (j, r))) ≠ 0 at hr
            dsimp only [HxCat] at hr; rw [hx] at hr
            exact left_ne_zero_of_mul hr
          refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩,
            Finset.mem_image.mpr ⟨(finProdFinEquiv.symm r).1, Finset.mem_univ _, ?_⟩⟩)
          have := congrArg (π (finProdFinEquiv.symm r).1) hfst.symm
          simpa using this.symm
        · calc (Lset.biUnion fun i => Finset.univ.image fun e : Fin Δ => π e i).card
              ≤ ∑ i ∈ Lset, (Finset.univ.image fun e : Fin Δ => π e i).card := Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ Lset, Δ := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
            _ = Lset.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ wb * Δ := Nat.mul_le_mul_right Δ hLcard
            _ ≤ (wb + 1) * Δ := Nat.mul_le_mul_right Δ (Nat.le_succ wb)
            _ = Δ * (wb + 1) := mul_comm _ _
    calc _ ≤ Δ * (wb + 1) * m := Nat.mul_le_mul_right m hcard_le
      _ = m * Δ * (wb + 1) := by ring
  have hzr_blk : ∀ row : Fin mZ,
      (Finset.univ.filter fun j : Fin n => ∃ r : Fin m, Hz row (finProdFinEquiv (j, r)) ≠ 0).card * m ≤
        m * Δ * (wb + 1) := by
    intro row
    have hcard_le : (Finset.univ.filter fun j : Fin n => ∃ r : Fin m, Hz row (finProdFinEquiv (j, r)) ≠ 0).card ≤
        Δ * (wb + 1) := by
      cases hz : idxZ row with
      | inl pair =>
        rcases pair with ⟨i0, _s⟩
        refine (Finset.card_le_card_of_injOn (t := Finset.univ.image fun e : Fin Δ => π e i0)
          id (fun j hj => ?_) (fun _ _ _ _ h => h)).trans ?_
        · obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hj).2
          have hfst := hσ_blk j r
          have hi_eq : (finProdFinEquiv.symm (σ.symm (finProdFinEquiv (j, r)))).1 = i0 := by
            by_contra hne
            change HzCat row (σ.symm (finProdFinEquiv (j, r))) ≠ 0 at hr
            dsimp only [HzCat] at hr; rw [hz] at hr
            exact hr (ite_eq_right hne)
          refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(finProdFinEquiv.symm r).1, Finset.mem_univ _, ?_⟩)
          have := congrArg (π (finProdFinEquiv.symm r).1) (hfst.symm.trans hi_eq)
          simpa using this.symm
        · exact Finset.card_image_le.trans (by
            calc (Finset.univ : Finset (Fin Δ)).card = Δ := by simp
              _ ≤ Δ * (wb + 1) := Nat.le_mul_of_pos_right Δ (Nat.succ_pos wb))
      | inr pair =>
        rcases pair with ⟨_c, q⟩
        let Lset := Finset.univ.filter fun i : Fin n => Hzb q i ≠ 0
        have hLcard : Lset.card ≤ wb := hzr_b q
        refine (Finset.card_le_card_of_injOn
          (t := Lset.biUnion fun i => Finset.univ.image fun e : Fin Δ => π e i)
          id (fun j hj => ?_) (fun _ _ _ _ h => h)).trans ?_
        · obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hj).2
          have hfst := hσ_blk j r
          set i := (finProdFinEquiv.symm (σ.symm (finProdFinEquiv (j, r)))).1
          have hnz : Hzb q i ≠ 0 := by
            change HzCat row (σ.symm (finProdFinEquiv (j, r))) ≠ 0 at hr
            dsimp only [HzCat] at hr; rw [hz] at hr
            exact left_ne_zero_of_mul hr
          refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩,
            Finset.mem_image.mpr ⟨(finProdFinEquiv.symm r).1, Finset.mem_univ _, ?_⟩⟩)
          have := congrArg (π (finProdFinEquiv.symm r).1) hfst.symm
          simpa using this.symm
        · calc (Lset.biUnion fun i => Finset.univ.image fun e : Fin Δ => π e i).card
              ≤ ∑ i ∈ Lset, (Finset.univ.image fun e : Fin Δ => π e i).card := Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ Lset, Δ := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
            _ = Lset.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ wb * Δ := Nat.mul_le_mul_right Δ hLcard
            _ ≤ (wb + 1) * Δ := Nat.mul_le_mul_right Δ (Nat.le_succ wb)
            _ = Δ * (wb + 1) := mul_comm _ _
    calc _ ≤ Δ * (wb + 1) * m := Nat.mul_le_mul_right m hcard_le
      _ = m * Δ * (wb + 1) := by ring
  have hxc_blk : ∀ j : Fin n,
      (Finset.univ.filter fun row : Fin mX => ∃ r : Fin m, Hx row (finProdFinEquiv (j, r)) ≠ 0).card ≤
        m * Δ * (wb + 1) := by
    intro j
    let Lnbr := Finset.univ.image fun e : Fin Δ => (π e).symm j
    have hLcard : Lnbr.card ≤ Δ := Finset.card_image_le.trans (by simp)
    let Sloc := Lnbr.biUnion fun i => Finset.univ.image fun s : Fin (b * aZ) => idxX.symm (Sum.inl (i, s))
    let Slift := Lnbr.biUnion fun i =>
      (Finset.univ.filter fun p : Fin mXb => Hxb p i ≠ 0).biUnion fun p =>
        Finset.univ.image fun c : Fin (b * k0) => idxX.symm (Sum.inr (c, p))
    have hsub : (Finset.univ.filter fun row : Fin mX => ∃ r : Fin m, Hx row (finProdFinEquiv (j, r)) ≠ 0) ⊆
        Sloc ∪ Slift := by
      intro row hrow
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hrow).2
      have hfst := hσ_blk j r
      set i := (finProdFinEquiv.symm (σ.symm (finProdFinEquiv (j, r)))).1
      have hi_mem : i ∈ Lnbr := Finset.mem_image.mpr ⟨(finProdFinEquiv.symm r).1, Finset.mem_univ _, hfst.symm⟩
      cases hx : idxX row with
      | inl pair =>
        rcases pair with ⟨i0, s⟩
        have hi_eq : i = i0 := by
          by_contra hne
          change HxCat row (σ.symm (finProdFinEquiv (j, r))) ≠ 0 at hr
          dsimp only [HxCat] at hr; rw [hx] at hr
          exact hr (ite_eq_right hne)
        subst hi_eq
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi_mem,
          Finset.mem_image.mpr ⟨s, Finset.mem_univ _, idxX.symm_apply_eq.mpr hx.symm⟩⟩)
      | inr pair =>
        rcases pair with ⟨c, p⟩
        have hnz : Hxb p i ≠ 0 := by
          change HxCat row (σ.symm (finProdFinEquiv (j, r))) ≠ 0 at hr
          dsimp only [HxCat] at hr; rw [hx] at hr
          exact left_ne_zero_of_mul hr
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi_mem,
          Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩,
            Finset.mem_image.mpr ⟨c, Finset.mem_univ _, idxX.symm_apply_eq.mpr hx.symm⟩⟩⟩)
    have hloc_le : Sloc.card ≤ Δ * m := by
      calc Sloc.card ≤ ∑ i ∈ Lnbr, (Finset.univ.image fun s : Fin (b * aZ) => idxX.symm (Sum.inl (i, s))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Lnbr, (b * aZ) := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
        _ = Lnbr.card * (b * aZ) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Δ * m := Nat.mul_le_mul hLcard (by simp only [m]; nlinarith)
    have hlift_le : Slift.card ≤ Δ * (m * wb) := by
      calc Slift.card ≤ ∑ i ∈ Lnbr, ((Finset.univ.filter fun p : Fin mXb => Hxb p i ≠ 0).biUnion fun p =>
              Finset.univ.image fun c : Fin (b * k0) => idxX.symm (Sum.inr (c, p))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ i ∈ Lnbr, (Finset.univ.filter fun p : Fin mXb => Hxb p i ≠ 0).card * (b * k0) :=
            Finset.sum_le_sum fun i _ => Finset.card_biUnion_le.trans (by
              calc _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin mXb => Hxb p i ≠ 0), (b * k0) :=
                    Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
                _ = _ := by rw [Finset.sum_const, smul_eq_mul])
        _ ≤ ∑ _i ∈ Lnbr, wb * m := Finset.sum_le_sum fun i _ =>
            Nat.mul_le_mul (hxc_b i) (by simp only [m]; nlinarith)
        _ = Lnbr.card * (wb * m) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Δ * (m * wb) := Nat.mul_le_mul hLcard (by rw [mul_comm])
    calc _ ≤ (Sloc ∪ Slift).card := Finset.card_le_card hsub
      _ ≤ Sloc.card + Slift.card := Finset.card_union_le _ _
      _ ≤ Δ * m + Δ * (m * wb) := Nat.add_le_add hloc_le hlift_le
      _ = m * Δ * (wb + 1) := by ring
  have hzc_blk : ∀ j : Fin n,
      (Finset.univ.filter fun row : Fin mZ => ∃ r : Fin m, Hz row (finProdFinEquiv (j, r)) ≠ 0).card ≤
        m * Δ * (wb + 1) := by
    intro j
    let Lnbr := Finset.univ.image fun e : Fin Δ => (π e).symm j
    have hLcard : Lnbr.card ≤ Δ := Finset.card_image_le.trans (by simp)
    let Sloc := Lnbr.biUnion fun i => Finset.univ.image fun s : Fin (b * aX) => idxZ.symm (Sum.inl (i, s))
    let Slift := Lnbr.biUnion fun i =>
      (Finset.univ.filter fun q : Fin mZb => Hzb q i ≠ 0).biUnion fun q =>
        Finset.univ.image fun c : Fin (b * k0) => idxZ.symm (Sum.inr (c, q))
    have hsub : (Finset.univ.filter fun row : Fin mZ => ∃ r : Fin m, Hz row (finProdFinEquiv (j, r)) ≠ 0) ⊆
        Sloc ∪ Slift := by
      intro row hrow
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hrow).2
      have hfst := hσ_blk j r
      set i := (finProdFinEquiv.symm (σ.symm (finProdFinEquiv (j, r)))).1
      have hi_mem : i ∈ Lnbr := Finset.mem_image.mpr ⟨(finProdFinEquiv.symm r).1, Finset.mem_univ _, hfst.symm⟩
      cases hz : idxZ row with
      | inl pair =>
        rcases pair with ⟨i0, s⟩
        have hi_eq : i = i0 := by
          by_contra hne
          change HzCat row (σ.symm (finProdFinEquiv (j, r))) ≠ 0 at hr
          dsimp only [HzCat] at hr; rw [hz] at hr
          exact hr (ite_eq_right hne)
        subst hi_eq
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi_mem,
          Finset.mem_image.mpr ⟨s, Finset.mem_univ _, idxZ.symm_apply_eq.mpr hz.symm⟩⟩)
      | inr pair =>
        rcases pair with ⟨c, q⟩
        have hnz : Hzb q i ≠ 0 := by
          change HzCat row (σ.symm (finProdFinEquiv (j, r))) ≠ 0 at hr
          dsimp only [HzCat] at hr; rw [hz] at hr
          exact left_ne_zero_of_mul hr
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi_mem,
          Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩,
            Finset.mem_image.mpr ⟨c, Finset.mem_univ _, idxZ.symm_apply_eq.mpr hz.symm⟩⟩⟩)
    have hloc_le : Sloc.card ≤ Δ * m := by
      calc Sloc.card ≤ ∑ i ∈ Lnbr, (Finset.univ.image fun s : Fin (b * aX) => idxZ.symm (Sum.inl (i, s))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Lnbr, (b * aX) := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
        _ = Lnbr.card * (b * aX) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Δ * m := Nat.mul_le_mul hLcard (by simp only [m]; nlinarith)
    have hlift_le : Slift.card ≤ Δ * (m * wb) := by
      calc Slift.card ≤ ∑ i ∈ Lnbr, ((Finset.univ.filter fun q : Fin mZb => Hzb q i ≠ 0).biUnion fun q =>
              Finset.univ.image fun c : Fin (b * k0) => idxZ.symm (Sum.inr (c, q))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ i ∈ Lnbr, (Finset.univ.filter fun q : Fin mZb => Hzb q i ≠ 0).card * (b * k0) :=
            Finset.sum_le_sum fun i _ => Finset.card_biUnion_le.trans (by
              calc _ ≤ ∑ _q ∈ Finset.univ.filter (fun q : Fin mZb => Hzb q i ≠ 0), (b * k0) :=
                    Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
                _ = _ := by rw [Finset.sum_const, smul_eq_mul])
        _ ≤ ∑ _i ∈ Lnbr, wb * m := Finset.sum_le_sum fun i _ =>
            Nat.mul_le_mul (hzc_b i) (by simp only [m]; nlinarith)
        _ = Lnbr.card * (wb * m) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Δ * (m * wb) := Nat.mul_le_mul hLcard (by rw [mul_comm])
    calc _ ≤ (Sloc ∪ Slift).card := Finset.card_le_card hsub
      _ ≤ Sloc.card + Slift.card := Finset.card_union_le _ _
      _ ≤ Δ * m + Δ * (m * wb) := Nat.add_le_add hloc_le hlift_le
      _ = m * Δ * (wb + 1) := by ring
  exact ⟨n, mX, mZ, k, Hx, Hz, hnN, hn1, hcomm, hxr_blk, hzr_blk, hxc_blk, hzc_blk,
    hk_dim, hk_rate, hshortZ, hshortX, hSZ_bound, hSX_bound⟩

set_option maxHeartbeats 800000 in
/-- **Theorem `thm:asymmetric-gv` (Asymmetric CSS GV Tradeoff for Strict `w`-LDPC Codes).** -/
theorem thm_asymmetric_gv (hLZ : HasHighRateBaseFamily)
    {δX δZ ε : ℝ}
    (hδX0 : 0 < δX) (hδXhalf : δX < 1 / 2)
    (hδZ0 : 0 < δZ) (hδZhalf : δZ < 1 / 2)
    (hRstar : 0 < 1 - binaryEntropy δX - binaryEntropy δZ)
    (hε : 0 < ε) :
    ∃ w : ℕ, ∀ N0 : ℕ, ∃ (N k dX dZ : ℕ),
      N0 ≤ N ∧ 1 ≤ N ∧
      (1 - binaryEntropy δX - binaryEntropy δZ - ε) * (N : ℝ) ≤ (k : ℝ) ∧
      δX * (N : ℝ) ≤ (dX : ℝ) ∧
      δZ * (N : ℝ) ≤ (dZ : ℝ) ∧
      ExistsQLDPCCSSCodeAsym N k dX dZ w := by
  classical
  set hX := binaryEntropy δX
  set hZ := binaryEntropy δZ
  set Rstar := 1 - hX - hZ
  -- WLOG shrink `ε` to be `< Rstar`
  set ε' := min ε (Rstar / 2)
  have hε'pos : 0 < ε' := lt_min hε (by linarith)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'lt : ε' < Rstar := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- Choose `αX > hX`, `αZ > hZ`, `αX + αZ < 1`, `(αX - hX) + (αZ - hZ) < ε'/3`
  set s := ε' / 8
  set αX := hX + s
  set αZ := hZ + s
  have hαX_gt : hX < αX := by dsimp only [αX, s]; linarith
  have hαZ_gt : hZ < αZ := by dsimp only [αZ, s]; linarith
  have hαX_pos : 0 < αX := by dsimp only [αX]; linarith [binaryEntropy_nonneg hδX0.le (by linarith)]
  have hαZ_pos : 0 < αZ := by dsimp only [αZ]; linarith [binaryEntropy_nonneg hδZ0.le (by linarith)]
  have hsum_lt1 : αX + αZ < 1 := by dsimp only [αX, αZ, s, Rstar] at *; linarith
  have hαX1 : αX < 1 := by linarith
  have hαZ1 : αZ < 1 := by linarith
  set η := s / 2
  have hη : 0 < η := by dsimp only [η, s]; linarith
  set ξ := ε' / 4
  set κ := ε' / 4
  have hξ : 0 < ξ := by dsimp only [ξ]; linarith
  have hκ : 0 < κ := by dsimp only [κ]; linarith
  -- Choose `θ, τX, τZ, Δ`
  set θ := min (min αX αZ) (η / 4) / 2
  have hθ_pos : 0 < θ := by positivity
  set τX := αX - θ
  set τZ := αZ - θ
  have hτX0 : 0 ≤ τX := by
    have : θ ≤ αX := by
      have h1 : min (min αX αZ) (η / 4) ≤ min αX αZ := min_le_left _ _
      have h2 : min αX αZ ≤ αX := min_le_left _ _
      dsimp only [θ]; linarith
    dsimp only [τX]; linarith
  have hτZ0 : 0 ≤ τZ := by
    have : θ ≤ αZ := by
      have h1 : min (min αX αZ) (η / 4) ≤ min αX αZ := min_le_left _ _
      have h2 : min αX αZ ≤ αZ := min_le_right _ _
      dsimp only [θ]; linarith
    dsimp only [τZ]; linarith
  have hθ_le_eta : θ ≤ η / 4 := by
    have h1 : min (min αX αZ) (η / 4) ≤ η / 4 := min_le_right _ _
    dsimp only [θ]; linarith
  have hτXα : τX < αX := by dsimp only [τX]; linarith
  have hτZα : τZ < αZ := by dsimp only [τZ]; linarith
  -- First query `hLZ` to get `wb, δb`, then choose `γ < min(δb, 1/2, η/4)`!
  obtain ⟨wb, δb, hδb0, hδb_half, hbase⟩ := hLZ ξ hξ
  set γ := min (min δb (1 / 2)) (η / 4) / 2
  have hγ0 : 0 < γ := by positivity
  have hγ_le_δb : γ ≤ δb := by
    have h1 := min_le_left (min δb (1 / 2)) (η / 4)
    have h2 := min_le_left δb (1 / 2)
    have h3 : 0 < min (min δb (1 / 2)) (η / 4) := lt_min (lt_min hδb0 (by norm_num)) (by linarith)
    dsimp only [γ]; linarith
  have hγ_half : γ < 1 / 2 := by
    have h1 := min_le_left (min δb (1 / 2)) (η / 4)
    have h2 := min_le_right δb (1 / 2)
    have h3 : 0 < min (min δb (1 / 2)) (η / 4) := lt_min (lt_min hδb0 (by norm_num)) (by linarith)
    dsimp only [γ]; linarith
  have hγ_le_eta : γ ≤ η / 4 := by
    have h1 := min_le_right (min δb (1 / 2)) (η / 4)
    have h3 : 0 < min (min δb (1 / 2)) (η / 4) := lt_min (lt_min hδb0 (by norm_num)) (by linarith)
    have hdef : γ = min (min δb (1 / 2)) (η / 4) / 2 := rfl
    linarith
  -- Choose `Δ ≥ 2` satisfying cut bound and `2 / Δ < κ`
  obtain ⟨Δ, hΔ_gt⟩ := exists_nat_gt (max (max 2 (2 / κ))
    (6 * Real.log 2 / (γ * (min (αX - τX) (αZ - τZ)) ^ 2)))
  have hΔ2 : 2 ≤ Δ := by
    have : (2 : ℝ) ≤ (Δ : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hΔ_gt.le)
    exact_mod_cast this
  have hΔcut : 6 * Real.log 2 / (γ * (min (αX - τX) (αZ - τZ)) ^ 2) < (Δ : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hΔ_gt
  have h2κ : 2 / κ < (Δ : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hΔ_gt
  set aX := Nat.ceil (αX * (Δ : ℝ))
  set aZ := Nat.ceil (αZ * (Δ : ℝ))
  have haX1 : 1 ≤ aX := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have : αX * (Δ : ℝ) ≤ 0 := by simpa [aX, h0] using Nat.le_ceil (αX * (Δ : ℝ))
    have hΔp : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith)
  have haZ1 : 1 ≤ aZ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have : αZ * (Δ : ℝ) ≤ 0 := by simpa [aZ, h0] using Nat.le_ceil (αZ * (Δ : ℝ))
    have hΔp : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith)
  have ha_sum_lt : ((aX + aZ : ℕ) : ℝ) < (αX + αZ + κ) * (Δ : ℝ) := by
    have hx := Nat.ceil_lt_add_one (show 0 ≤ αX * (Δ : ℝ) by positivity)
    have hz := Nat.ceil_lt_add_one (show 0 ≤ αZ * (Δ : ℝ) by positivity)
    have h2 : (2 : ℝ) < (Δ : ℝ) * κ := (div_lt_iff₀ hκ).mp h2κ
    push_cast; linarith
  have hsum_k_lt1 : αX + αZ + κ < 1 := by
    have h1 : αX = hX + ε' / 8 := rfl
    have h2 : αZ = hZ + ε' / 8 := rfl
    have h3 : κ = ε' / 4 := rfl
    have h4 : ε' ≤ Rstar / 2 := min_le_right _ _
    have h5 : Rstar = 1 - hX - hZ := rfl
    linarith
  have hk0_pos : 1 ≤ Δ - aX - aZ := by
    have hlt : ((aX + aZ : ℕ) : ℝ) < (Δ : ℝ) := by
      have : (αX + αZ + κ) * (Δ : ℝ) < 1 * (Δ : ℝ) :=
        mul_lt_mul_of_pos_right hsum_k_lt1 (Nat.cast_pos.mpr (by omega))
      linarith
    have hnat : aX + aZ < Δ := by exact_mod_cast hlt
    omega
  set k0 := Δ - aX - aZ
  -- Choose `b ≥ 1` with `Δ ≤ 2^b`, `m = Δ * b ≥ 2`, and `(h2(γ) - log2(1 - 2^(-m))) / m < η / 4`
  obtain ⟨b, hb1, hq, hm2, hm_eta⟩ :=
    exists_large_b_for_eta (show 1 ≤ Δ by omega) hη hγ0.le (by linarith : γ ≤ 1)
  set m := Δ * b
  have hm_eq_bd : b * Δ = m := mul_comm b Δ
  rw [hm_eq_bd] at hm2 hm_eta
  have houter := build_ael_outer_css wb hδb0 hδb_half hbase
    hτX0 hτXα hαX1 hτZ0 hτZα hαZ1 hγ0 hγ_half hγ_le_δb
    hΔ2 hΔcut haX1 haZ1 hk0_pos hb1 hq
  refine ⟨m * Δ * (wb + 1), fun N0 => ?_⟩
  obtain ⟨nReq, hnReq⟩ := exists_nat_gt (max (max (N0 : ℝ) 1) (4 / η))
  have hnReq_N0 : N0 ≤ nReq := by
    have : (N0 : ℝ) ≤ (nReq : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hnReq.le)
    exact_mod_cast this
  have hnReq_eta : 4 / η < (nReq : ℝ) := lt_of_le_of_lt (le_max_right _ _) hnReq
  obtain ⟨n, mX, mZ, k, Hx, Hz, hn_ge, hn1, hcomm, hxr_blk, hzr_blk, hxc_blk, hzc_blk,
    hk_dim, hk_rate, hshortZ, hshortX, hSZ_bd, hSX_bd⟩ := houter nReq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hn_eta : 4 / η < (n : ℝ) := lt_of_lt_of_le hnReq_eta (by exact_mod_cast hn_ge)
  have hN_ge_N0 : N0 ≤ n * m :=
    (hnReq_N0.trans hn_ge).trans (Nat.le_mul_of_pos_right n (by omega))
  have hN1 : 1 ≤ n * m := Nat.mul_pos hn1 (by omega)
  -- Rate bound: `k ≥ (Rstar - ε) * (n * m)`
  have hk_ok : (Rstar - ε) * ((n * m : ℕ) : ℝ) ≤ (k : ℝ) := by
    have hk0_rat : 1 - αX - αZ - κ ≤ (k0 : ℝ) / (Δ : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < Δ))]
      have hk0_cast : (k0 : ℝ) = (Δ : ℝ) - ((aX + aZ : ℕ) : ℝ) := by
        have hnat : aX + aZ ≤ Δ := by omega
        have : k0 = Δ - (aX + aZ) := by simp [k0]; omega
        rw [this, Nat.cast_sub hnat]
      linarith
    have hcoeff : Rstar - ε ≤ (1 - ξ) * ((k0 : ℝ) / (Δ : ℝ)) := by
      have h1_nn : 0 ≤ 1 - αX - αZ - κ := by linarith [hsum_k_lt1]
      have h1_le1 : 1 - αX - αZ - κ ≤ 1 := by linarith [hαX_pos, hαZ_pos, hκ]
      have h1 : 1 - αX - αZ - κ - ξ ≤ (1 - ξ) * (1 - αX - αZ - κ) := by
        have : ξ * (1 - αX - αZ - κ) ≤ ξ * 1 := mul_le_mul_of_nonneg_left h1_le1 hξ.le
        linarith
      have hξ1 : 0 ≤ 1 - ξ := by
        have : ξ = ε' / 4 := rfl
        have : ε' ≤ Rstar / 2 := min_le_right _ _
        have : Rstar ≤ 1 := by
          have := binaryEntropy_nonneg hδX0.le (by linarith)
          have := binaryEntropy_nonneg hδZ0.le (by linarith)
          dsimp only [Rstar]; linarith
        linarith
      have h2 : (1 - ξ) * (1 - αX - αZ - κ) ≤ (1 - ξ) * ((k0 : ℝ) / (Δ : ℝ)) :=
        mul_le_mul_of_nonneg_left hk0_rat hξ1
      have hdef : 1 - αX - αZ - κ - ξ = Rstar - 3 * ε' / 4 := by
        dsimp only [αX, αZ, s, κ, ξ, Rstar]; ring
      linarith
    exact (mul_le_mul_of_nonneg_right hcoeff hN_pos.le).trans hk_rate
  -- Step 5: reciprocal-scalar mixing via `exists_css_asym_of_block_distance`
  let K := GaloisField 2 m
  letI : Fintype K := Fintype.ofFinite K
  let basis : Module.Basis (Fin m) (ZMod 2) K := binaryExtensionBasis (by omega : 0 < m)
  have hcardK : Fintype.card K = 2 ^ m := card_of_binary_basis basis
  set dX := Nat.ceil (δX * ((n * m : ℕ) : ℝ))
  set dZ := Nat.ceil (δZ * ((n * m : ℕ) : ℝ))
  set DX := Nat.floor (τX * (n : ℝ)) + 1
  set DZ := Nat.floor (τZ * (n : ℝ)) + 1
  set S := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * ((n * m : ℕ) : ℝ)))
  have hSZ_nat : (shortBlockWords basis (rowSpace Hz) DZ).card ≤ S := by
    have hcard : (shortBlockWords basis (rowSpace Hz) DZ).card ≤
        (Finset.univ.filter fun u : Fin (n * m) → ZMod 2 => u ∈ rowSpace Hz ∧ (blockSupp u).card < DZ).card :=
      Finset.card_le_card_of_injOn (fun x => (blockCoordinates basis).symm x)
        (fun x hx => by
          have ⟨hu, hd⟩ := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · exact hu
          · rwa [← blockSupport_blockCoordinates_eq_blockSupp basis,
              LinearEquiv.apply_symm_apply])
        (fun x _ y _ h => (blockCoordinates basis).symm.injective h)
    exact hcard.trans (Nat.le_floor hSZ_bd)
  have hSX_nat : (shortBlockWords basis.traceDual (rowSpace Hx) DX).card ≤ S := by
    have hcard : (shortBlockWords basis.traceDual (rowSpace Hx) DX).card ≤
        (Finset.univ.filter fun u : Fin (n * m) → ZMod 2 => u ∈ rowSpace Hx ∧ (blockSupp u).card < DX).card :=
      Finset.card_le_card_of_injOn (fun x => (blockCoordinates basis.traceDual).symm x)
        (fun x hx => by
          have ⟨hu, hd⟩ := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · exact hu
          · rwa [← blockSupport_blockCoordinates_eq_blockSupp basis.traceDual,
              LinearEquiv.apply_symm_apply])
        (fun x _ y _ h => (blockCoordinates basis.traceDual).symm.injective h)
    exact hcard.trans (Nat.le_floor hSX_bd)
  -- Single-sector mixing bound helper
  have hsector : ∀ (δs αs τs : ℝ) (ds Ds : ℕ),
      0 < δs → δs < 1 / 2 →
      αs < 1 →
      η ≤ αs - binaryEntropy δs - η →
      τs = αs - θ →
      0 ≤ τs →
      ds = Nat.ceil (δs * ((n * m : ℕ) : ℝ)) →
      Ds = Nat.floor (τs * (n : ℝ)) + 1 →
      ((lightBinaryWords (n * m) ds).card : ℝ) * ((S * Fintype.card K ^ (n + 1 - Ds) : ℕ) : ℝ) <
        (1 / 2 : ℝ) * ((Fintype.card K - 1 : ℕ) : ℝ) ^ n := by
    intro δs αs τs ds Ds hδ0 hδh hα1 hgap hτeq hτ0 hds hDs
    have hds_le : ((ds - 1 : ℕ) : ℝ) ≤ δs * ((n * m : ℕ) : ℝ) := by
      rw [hds]
      have hpos : 0 < Nat.ceil (δs * ((n * m : ℕ) : ℝ)) :=
        Nat.ceil_pos.mpr (mul_pos hδ0 hN_pos)
      have hsub : ((Nat.ceil (δs * ((n * m : ℕ) : ℝ)) - 1 : ℕ) : ℝ) =
          (Nat.ceil (δs * ((n * m : ℕ) : ℝ)) : ℝ) - 1 := Nat.cast_sub hpos
      rw [hsub]
      linarith [Nat.ceil_lt_add_one (mul_nonneg hδ0.le hN_pos.le)]
    have hL := card_lightBinaryWords_le_two_pow hδ0 hδh.le hds_le
    have hS_le : (S : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * ((n * m : ℕ) : ℝ)) :=
      Nat.floor_le (by positivity)
    have hq_exp : ((Fintype.card K ^ (n + 1 - Ds) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (((n * m : ℕ) : ℝ) * (1 - τs) + (m : ℝ)) := by
      rw [hcardK, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast (2 : ℝ)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hDs_eq : n + 1 - Ds = n - Nat.floor (τs * (n : ℝ)) := by rw [hDs]; omega
      have hfl_le : Nat.floor (τs * (n : ℝ)) ≤ n := by
        have hτ1 : τs ≤ 1 := by linarith
        have hle : τs * (n : ℝ) ≤ (n : ℝ) := by
          simpa using mul_le_mul_of_nonneg_right hτ1 hn_pos.le
        exact Nat.floor_le_of_le hle
      rw [hDs_eq]; push_cast
      rw [Nat.cast_sub hfl_le]
      have hfl_gt : τs * (n : ℝ) - 1 < (Nat.floor (τs * (n : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (τs * (n : ℝ))]
      have hmul : (m : ℝ) * ((n : ℝ) - (Nat.floor (τs * (n : ℝ)) : ℝ)) ≤
          (m : ℝ) * ((n : ℝ) - (τs * (n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
      linarith
    have hden_eq : ((Fintype.card K - 1 : ℕ) : ℝ) ^ n =
        (2 : ℝ) ^ (((n * m : ℕ) : ℝ) * (1 + Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2 / (m : ℝ))) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hsub_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(m : ℤ)) := by
        have h1 : (2 : ℝ) ^ (-(m : ℤ)) < 1 := by
          rw [zpow_neg, zpow_natCast]
          exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
        linarith
      have hcast : ((Fintype.card K - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m * (1 - (2 : ℝ) ^ (-(m : ℤ))) := by
        rw [hcardK, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        rw [zpow_neg, zpow_natCast, mul_sub, mul_one, mul_inv_cancel₀ (by positivity)]
      rw [hcast, mul_pow, ← pow_mul, ← Real.rpow_natCast (2 : ℝ),
        show (1 - (2 : ℝ) ^ (-(m : ℤ))) ^ n =
          (2 : ℝ) ^ ((n : ℝ) * (Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2)) by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            have : Real.log 2 * ((n : ℝ) * (Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2)) =
                (n : ℝ) * Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) := by field_simp [hlog2.ne']
            rw [this, Real.exp_nat_mul, Real.exp_log hsub_pos],
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; field_simp [hm_pos.ne']
    have hexp_lt :
        (((n * m : ℕ) : ℝ) * binaryEntropy δs) +
        ((n : ℝ) * binaryEntropy γ + γ * ((n * m : ℕ) : ℝ)) +
        (((n * m : ℕ) : ℝ) * (1 - τs) + (m : ℝ)) ≤
        (((n * m : ℕ) : ℝ) * (1 + Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2 / (m : ℝ))) -
          ((n * m : ℕ) : ℝ) * η := by
      have h1n : (1 : ℝ) / (n : ℝ) < η / 4 := by
        rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hη] at hn_eta; linarith
      have hm_div : (binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2) / (m : ℝ) < η / 4 := by
        have heq_rpow : (2 : ℝ) ^ (-(m : ℤ)) = (2 : ℝ) ^ (-((b : ℤ) * (Δ : ℤ))) := by
          congr 1
          have : m = b * Δ := mul_comm Δ b
          rw [this, Nat.cast_mul]
        rw [heq_rpow]; exact hm_eta
      have hrew : ((n * m : ℕ) : ℝ) * (binaryEntropy γ / (m : ℝ)) = (n : ℝ) * binaryEntropy γ := by
        rw [Nat.cast_mul]; field_simp [hm_pos.ne']
      have hrew2 : ((n * m : ℕ) : ℝ) * ((Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2) / (m : ℝ)) =
          (n : ℝ) * (Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2) := by
        rw [Nat.cast_mul]; field_simp [hm_pos.ne']
      have hrew3 : ((n * m : ℕ) : ℝ) * (1 / (n : ℝ)) = (m : ℝ) := by
        rw [Nat.cast_mul]; field_simp [hn_pos.ne']
      have hsum_le : θ + γ + (binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2) / (m : ℝ) +
          1 / (n : ℝ) ≤ η := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le hN_pos.le
      rw [hτeq]
      have hLHS : (((n * m : ℕ) : ℝ) * binaryEntropy δs) +
          ((n : ℝ) * binaryEntropy γ + γ * ((n * m : ℕ) : ℝ)) +
          (((n * m : ℕ) : ℝ) * (1 - (αs - θ)) + (m : ℝ)) =
          ((n * m : ℕ) : ℝ) * (binaryEntropy δs + 1 - αs + θ + γ + binaryEntropy γ / (m : ℝ) + 1 / (n : ℝ)) := by
        rw [← hrew, ← hrew3]; ring
      have hRHS : (((n * m : ℕ) : ℝ) * (1 + Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2 / (m : ℝ))) -
          ((n * m : ℕ) : ℝ) * η =
          ((n * m : ℕ) : ℝ) * (1 + (Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2) / (m : ℝ) - η) := by
        ring
      rw [hLHS, hRHS]
      have hsub_eq : (binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2) / (m : ℝ) =
          binaryEntropy γ / (m : ℝ) - (Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2) / (m : ℝ) := by ring
      have hinner : binaryEntropy δs + 1 - αs + θ + γ + binaryEntropy γ / (m : ℝ) + 1 / (n : ℝ) ≤
          1 + (Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2) / (m : ℝ) - η := by
        linarith
      exact mul_le_mul_of_nonneg_left hinner hN_pos.le
    have hpow_lt : (2 : ℝ) ^ (-((n * m : ℕ) : ℝ) * η) < 1 / 2 := by
      have hN_eta : (1 : ℝ) < ((n * m : ℕ) : ℝ) * η := by
        have h4 : (4 : ℝ) < (n : ℝ) * η := (div_lt_iff₀ hη).mp hn_eta
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        push_cast; nlinarith
      calc (2 : ℝ) ^ (-((n * m : ℕ) : ℝ) * η)
          < (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    rw [hden_eq]
    calc ((lightBinaryWords (n * m) ds).card : ℝ) * ((S * Fintype.card K ^ (n + 1 - Ds) : ℕ) : ℝ)
        = ((lightBinaryWords (n * m) ds).card : ℝ) * (S : ℝ) * ((Fintype.card K ^ (n + 1 - Ds) : ℕ) : ℝ) := by
            push_cast; ring
      _ ≤ (2 : ℝ) ^ (((n * m : ℕ) : ℝ) * binaryEntropy δs) *
            (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * ((n * m : ℕ) : ℝ)) *
            (2 : ℝ) ^ (((n * m : ℕ) : ℝ) * (1 - τs) + (m : ℝ)) :=
            mul_le_mul (mul_le_mul hL hS_le (by positivity) (by positivity))
              hq_exp (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((((n * m : ℕ) : ℝ) * binaryEntropy δs) +
            ((n : ℝ) * binaryEntropy γ + γ * ((n * m : ℕ) : ℝ)) +
            (((n * m : ℕ) : ℝ) * (1 - τs) + (m : ℝ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 : ℝ) ^ ((((n * m : ℕ) : ℝ) * (1 + Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2 / (m : ℝ))) -
            ((n * m : ℕ) : ℝ) * η) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_lt
      _ = (2 : ℝ) ^ (-((n * m : ℕ) : ℝ) * η) *
            (2 : ℝ) ^ (((n * m : ℕ) : ℝ) * (1 + Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2 / (m : ℝ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      _ < (1 / 2 : ℝ) *
            (2 : ℝ) ^ (((n * m : ℕ) : ℝ) * (1 + Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2 / (m : ℝ))) :=
            mul_lt_mul_of_pos_right hpow_lt (by positivity)
  have hcount :
      (lightBinaryWords (n * m) dZ).card * (S * Fintype.card K ^ (n + 1 - DZ)) +
      (lightBinaryWords (n * m) dX).card * (S * Fintype.card K ^ (n + 1 - DX)) <
        (Fintype.card K - 1) ^ n := by
    have hZ := hsector δZ αZ τZ dZ DZ hδZ0 hδZhalf hαZ1 (by dsimp only [αZ, s, η]; linarith) rfl hτZ0 rfl rfl
    have hX := hsector δX αX τX dX DX hδX0 hδXhalf hαX1 (by dsimp only [αX, s, η]; linarith) rfl hτX0 rfl rfl
    have hltR : (((lightBinaryWords (n * m) dZ).card * (S * Fintype.card K ^ (n + 1 - DZ)) +
        (lightBinaryWords (n * m) dX).card * (S * Fintype.card K ^ (n + 1 - DX)) : ℕ) : ℝ) <
        (((Fintype.card K - 1) ^ n : ℕ) : ℝ) := by
      push_cast at hZ hX ⊢; linarith [hZ, hX]
    exact Nat.cast_lt.mp hltR
  have hcode := exists_css_asym_of_block_distance basis Hx Hz hcomm
    hxr_blk hzr_blk hxc_blk hzc_blk hk_dim
    (Nat.succ_pos _) (Nat.succ_pos _)
    (fun u hu hs => hshortZ u hu (by rwa [← blockSupport_blockCoordinates_eq_blockSupp basis u]))
    (fun u hu hs => hshortX u hu (by rwa [← blockSupport_blockCoordinates_eq_blockSupp basis.traceDual u]))
    hSZ_nat hSX_nat hcount
  exact ⟨n * m, k, dX, dZ, hN_ge_N0, hN1, hk_ok, Nat.le_ceil _, Nat.le_ceil _, hcode⟩

/-- **Corollary `cor:symmetric-gv` (Symmetric CSS Gilbert–Varshamov Attainment).** -/
theorem cor_symmetric_gv (hLZ : HasHighRateBaseFamily)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hRstar : 0 < 1 - 2 * binaryEntropy δ) (hε : 0 < ε) :
    ∃ w : ℕ, ∀ N0 : ℕ, ∃ (N k d : ℕ),
      N0 ≤ N ∧ 1 ≤ N ∧
      (1 - 2 * binaryEntropy δ - ε) * (N : ℝ) ≤ (k : ℝ) ∧
      δ * (N : ℝ) ≤ (d : ℝ) ∧
      ExistsQLDPCCSSCode N k d w := by
  obtain ⟨w, hw⟩ := thm_asymmetric_gv hLZ hδ0 hδhalf hδ0 hδhalf (by linarith) hε
  refine ⟨w, fun N0 => ?_⟩
  obtain ⟨N, k, dX, dZ, hN0, hN1, hk, hdX, hdZ, hcode⟩ := hw N0
  refine ⟨N, k, min dX dZ, hN0, hN1, by linarith, by rw [Nat.cast_min]; exact le_min hdX hdZ, ?_⟩
  obtain ⟨mX, mZ, Hx, Hz, hcomm, hxr, hxc, hzr, hzc, hdim, hdZ_ok, hdX_ok⟩ := hcode
  exact ⟨mX, mZ, Hx, Hz, hcomm, hxr, hxc, hzr, hzc, hdim,
    fun v hv hnot => (min_le_right dX dZ).trans (hdZ_ok v hv hnot),
    fun v hv hnot => (min_le_left dX dZ).trans (hdX_ok v hv hnot)⟩

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.AsymmetricGv
