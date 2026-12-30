import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.AsymmetricGv
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.PauliOrbit
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.PauliTypicality
import InfoTheory.Solutions.QuantumLdpcRateDistanceSupport.Shortening
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Joint Pauli Hashing for Strict `w`-LDPC Binary CSS Codes (`thm:pauli-hashing`)

Formalizes Theorem `thm:pauli-hashing`:
For any joint Pauli distribution `P : (ZMod 2 × ZMod 2) → ℝ` with `P a ≥ 0`, `∑ a, P a = 1`,
and any target rate `0 < R < 1 - H(X, Z)`, assuming `HasHighRateBaseFamily`, there exist
a constant check weight `w : ℕ`, an error exponent `E0 > 0`, and an unbounded sequence of
blocklengths `N` admitting strict `w`-LDPC binary CSS codes of length `N` and rate `≥ R`
together with a joint typicality syndrome decoder whose logical decoding error probability
over `N` i.i.d. uses of `P` is at most `2 ^ (-E0 * N)`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.PauliHashing

open InfoTheory InfoTheory.Problems.QuantumLdpcRateDistance
open InfoTheory.Solutions.QuantumLdpcRateDistanceSupport
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.PauliOrbit
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.PauliTypicality
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.AsymmetricGv

/-- Joint typicality syndrome decoder specification for a binary CSS code `(Hx, Hz)` on `N` qubits:
given a typical set `T : Finset (Fin N → Sym)` and measured syndromes `(sX, sZ)`, a decoding rule
`dec : (Fin N → Sym) → (Fin N → Sym)` produces a logical error on input `ω ∈ T` only if there exists
a competitor `ω' ∈ T` with matching CSS syndromes whose difference `(eX, eZ)` is a non-stabilizer
normalizer (`Hx *ᵥ eZ = 0`, `Hz *ᵥ eX = 0`, and `eX ∉ rowSpace Hx ∨ eZ ∉ rowSpace Hz`). -/
def JointTypLogicalError {mX mZ N : ℕ}
    (Hx : Matrix (Fin mX) (Fin N) (ZMod 2))
    (Hz : Matrix (Fin mZ) (Fin N) (ZMod 2))
    (T : Finset (Fin N → Sym))
    (ω : Fin N → Sym) : Prop :=
  ω ∉ T ∨ ∃ ω' ∈ T,
    let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
    let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
    Hx *ᵥ eZ = 0 ∧ Hz *ᵥ eX = 0 ∧ (eX ∉ rowSpace Hx ∨ eZ ∉ rowSpace Hz)

/-- Flat-to-block equivalence `Fin (n * m) → ZMod 2 ≃ₗ[ZMod 2] (Fin n → Vec2 m)`. -/
def toBlocks {n m : ℕ} : (Fin (n * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin n → Vec2 m) where
  toFun u j r := u (finProdFinEquiv (j, r))
  invFun v t := let ⟨j, r⟩ := finProdFinEquiv.symm t; v j r
  left_inv u := funext fun t => congrArg u (finProdFinEquiv.apply_symm_apply t)
  right_inv v := funext fun j => funext fun r => by dsimp only; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The block support of `u` agrees with `blockSupport (toBlocks u)`. -/
private theorem blockSupp_eq_blockSupport_toBlocks {n m : ℕ} (u : Fin (n * m) → ZMod 2) :
    blockSupp u = blockSupport (toBlocks u) := by
  ext j
  simp only [blockSupp, blockSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr⟩ h0; exact hr (congrFun h0 r)
  · intro hne
    by_contra hall; push Not at hall
    exact hne (funext hall)

/-- Apply a block-diagonal matrix `diag(M_0, ..., M_{n-1})` to a vector `u : Fin (n * m) → ZMod 2`. -/
def blockDiagApply {n m : ℕ} (M : Fin n → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Fin (n * m) → ZMod 2) : Fin (n * m) → ZMod 2 :=
  (toBlocks (n := n) (m := m)).symm fun j => M j *ᵥ toBlocks u j

/-- Apply a block-diagonal matrix on the right to the columns of `H : Matrix (Fin r) (Fin (n * m)) (ZMod 2)`. -/
def mixCols {r n m : ℕ} (H : Matrix (Fin r) (Fin (n * m)) (ZMod 2))
    (M : Fin n → Matrix (Fin m) (Fin m) (ZMod 2)) : Matrix (Fin r) (Fin (n * m)) (ZMod 2) :=
  fun i t =>
    let ⟨j, s⟩ := finProdFinEquiv.symm t
    ∑ k : Fin m, H i (finProdFinEquiv (j, k)) * M j k s

private theorem mixCols_mulVec {r n m : ℕ}
    (H : Matrix (Fin r) (Fin (n * m)) (ZMod 2))
    (M : Fin n → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Fin (n * m) → ZMod 2) :
    mixCols H M *ᵥ u = H *ᵥ blockDiagApply M u := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ∑ s : Fin m, mixCols H M i (finProdFinEquiv (j, s)) * u (finProdFinEquiv (j, s))
      = ∑ s : Fin m, (∑ k : Fin m, H i (finProdFinEquiv (j, k)) * M j k s) * u (finProdFinEquiv (j, s)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [mixCols]; rw [Equiv.symm_apply_apply]
    _ = ∑ k : Fin m, H i (finProdFinEquiv (j, k)) * ∑ s : Fin m, M j k s * u (finProdFinEquiv (j, s)) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ k : Fin m, H i (finProdFinEquiv (j, k)) * blockDiagApply M u (finProdFinEquiv (j, k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          dsimp only [blockDiagApply, toBlocks]
          simp only [LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            Equiv.symm_apply_apply, Matrix.mulVec, dotProduct]

private theorem toBlocks_blockDiagApply {n m : ℕ}
    (M : Fin n → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Fin (n * m) → ZMod 2) (j : Fin n) :
    toBlocks (blockDiagApply M u) j = M j *ᵥ toBlocks u j := by
  funext r
  dsimp only [blockDiagApply, toBlocks]
  simp only [LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply]

private theorem vecMul_mixCols {r n m : ℕ}
    (H : Matrix (Fin r) (Fin (n * m)) (ZMod 2))
    (M : Fin n → Matrix (Fin m) (Fin m) (ZMod 2))
    (α : Fin r → ZMod 2) :
    α ᵥ* mixCols H M = blockDiagApply (fun j => (M j)ᵀ) (α ᵥ* H) := by
  funext t
  obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective t
  simp only [Matrix.vecMul, dotProduct, mixCols, blockDiagApply, toBlocks, Equiv.symm_apply_apply,
    LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem blockDiagApply_comp {n m : ℕ}
    (M N : Fin n → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Fin (n * m) → ZMod 2) :
    blockDiagApply M (blockDiagApply N u) = blockDiagApply (fun j => M j * N j) u := by
  funext t
  obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective t
  dsimp only [blockDiagApply, toBlocks]
  simp only [LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply]
  have h1 : (fun r => (N j *ᵥ fun r' => u (finProdFinEquiv (j, r'))) r) =
      N j *ᵥ (fun r' => u (finProdFinEquiv (j, r'))) := rfl
  rw [h1, Matrix.mulVec_mulVec]

private theorem blockDiagApply_one {n m : ℕ} (u : Fin (n * m) → ZMod 2) :
    blockDiagApply (fun _ => (1 : Matrix (Fin m) (Fin m) (ZMod 2))) u = u := by
  funext t
  obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective t
  dsimp only [blockDiagApply, toBlocks]
  simp only [LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply, Matrix.one_mulVec]

private theorem mixCols_css_orth {mX mZ n m : ℕ}
    (Hx : Matrix (Fin mX) (Fin (n * m)) (ZMod 2))
    (Hz : Matrix (Fin mZ) (Fin (n * m)) (ZMod 2))
    (hcomm : ∀ i j, ∑ t, Hx i t * Hz j t = 0)
    (A : Fin n → GL2 m) :
    let Hx' := mixCols Hx (fun j => (A j).val)
    let Hz' := mixCols Hz (fun j => (A j).invᵀ)
    ∀ i j, ∑ t, Hx' i t * Hz' j t = 0 := by
  intro Hx' Hz' i j
  have h1 : (Hx' *ᵥ Hz' j) i = (Hx *ᵥ (blockDiagApply (fun k => (A k).val) (Hz' j))) i :=
    congrFun (mixCols_mulVec Hx _ (Hz' j)) i
  have h2 : Hz' j = blockDiagApply (fun k => (A k).inv) (Hz j) := by
    have := vecMul_mixCols Hz (fun k => (A k).invᵀ) (Pi.single j 1)
    have hrow : ∀ (M : Matrix (Fin mZ) (Fin (n * m)) (ZMod 2)),
        (Pi.single j (1 : ZMod 2)) ᵥ* M = M j := fun M => funext fun t => by
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    simpa only [Hz', hrow, Matrix.transpose_transpose] using this
  have h3 : (Hx *ᵥ blockDiagApply (fun k => (A k).val) (Hz' j)) i = ∑ t, Hx i t * Hz j t := by
    rw [h2, blockDiagApply_comp]
    have hmul : (fun k => (A k).val * (A k).inv) = fun _ => (1 : Matrix (Fin m) (Fin m) (ZMod 2)) :=
      funext fun k => (A k).val_inv
    rw [hmul, blockDiagApply_one]; rfl
  exact h1.trans (h3.trans (hcomm i j))

private theorem mixCols_rowSpace_iff {r n m : ℕ}
    (H : Matrix (Fin r) (Fin (n * m)) (ZMod 2))
    (A : Fin n → GL2 m) (u : Fin (n * m) → ZMod 2) :
    u ∈ rowSpace (mixCols H (fun j => (A j).val)) ↔
      blockDiagApply (fun j => (A j).invᵀ) u ∈ rowSpace H := by
  rw [mem_rowSpace_iff_vecMul, mem_rowSpace_iff_vecMul]
  constructor
  · rintro ⟨α, rfl⟩
    refine ⟨α, ?_⟩
    rw [vecMul_mixCols, blockDiagApply_comp]
    have hmul : (fun j => (A j).invᵀ * (A j).valᵀ) = fun _ => (1 : Matrix (Fin m) (Fin m) (ZMod 2)) :=
      funext fun j => by rw [← Matrix.transpose_mul, (A j).val_inv, Matrix.transpose_one]
    rw [hmul, blockDiagApply_one]
  · rintro ⟨α, hα⟩
    refine ⟨α, ?_⟩
    rw [vecMul_mixCols]
    have h := congrArg (blockDiagApply (fun j => (A j).valᵀ)) hα
    rw [blockDiagApply_comp] at h
    have hmul : (fun j => (A j).valᵀ * (A j).invᵀ) = fun _ => (1 : Matrix (Fin m) (Fin m) (ZMod 2)) :=
      funext fun j => by rw [← Matrix.transpose_mul, (A j).inv_val, Matrix.transpose_one]
    rw [hmul, blockDiagApply_one] at h
    exact h

private theorem mixCols_finrank_rowSpace {r n m : ℕ}
    (H : Matrix (Fin r) (Fin (n * m)) (ZMod 2))
    (A : Fin n → GL2 m) :
    Module.finrank (ZMod 2) (rowSpace (mixCols H (fun j => (A j).val))) =
      Module.finrank (ZMod 2) (rowSpace H) := by
  let eBlock : (Fin (n * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n * m) → ZMod 2) :=
    { toFun := blockDiagApply (fun j => (A j).invᵀ)
      invFun := blockDiagApply (fun j => (A j).valᵀ)
      left_inv := fun u => by
        rw [blockDiagApply_comp]
        have : (fun j => (A j).valᵀ * (A j).invᵀ) = fun _ => (1 : Matrix (Fin m) (Fin m) (ZMod 2)) :=
          funext fun j => by rw [← Matrix.transpose_mul, (A j).inv_val, Matrix.transpose_one]
        rw [this, blockDiagApply_one]
      right_inv := fun u => by
        rw [blockDiagApply_comp]
        have : (fun j => (A j).invᵀ * (A j).valᵀ) = fun _ => (1 : Matrix (Fin m) (Fin m) (ZMod 2)) :=
          funext fun j => by rw [← Matrix.transpose_mul, (A j).val_inv, Matrix.transpose_one]
        rw [this, blockDiagApply_one]
      map_add' := fun u v => funext fun t => by
        obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective t
        dsimp only [blockDiagApply, toBlocks]
        simp only [LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Equiv.symm_apply_apply, Pi.add_apply]
        have h1 : (fun r => u (finProdFinEquiv (j, r)) + v (finProdFinEquiv (j, r))) =
            (fun r => u (finProdFinEquiv (j, r))) + (fun r => v (finProdFinEquiv (j, r))) := rfl
        rw [h1, Matrix.mulVec_add]; rfl
      map_smul' := fun c u => funext fun t => by
        obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective t
        dsimp only [blockDiagApply, toBlocks]
        simp only [LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Equiv.symm_apply_apply, Pi.smul_apply, RingHom.id_apply]
        have h1 : (fun r => c • u (finProdFinEquiv (j, r))) =
            c • (fun r => u (finProdFinEquiv (j, r))) := rfl
        rw [h1, Matrix.mulVec_smul]; rfl }
  let eSub : ↥(rowSpace (mixCols H (fun j => (A j).val))) ≃ₗ[ZMod 2] ↥(rowSpace H) :=
    { toFun := fun u => ⟨eBlock u.val, (mixCols_rowSpace_iff H A u.val).mp u.property⟩
      invFun := fun v => ⟨eBlock.symm v.val, (mixCols_rowSpace_iff H A (eBlock.symm v.val)).mpr (by
        change eBlock (eBlock.symm v.val) ∈ rowSpace H
        rw [eBlock.apply_symm_apply]; exact v.property)⟩
      left_inv := fun u => Subtype.ext (eBlock.symm_apply_apply u.val)
      right_inv := fun v => Subtype.ext (eBlock.apply_symm_apply v.val)
      map_add' := fun _ _ => Subtype.ext (eBlock.map_add _ _)
      map_smul' := fun _ _ => Subtype.ext (eBlock.map_smul _ _) }
  exact eSub.finrank_eq

private theorem mixCols_block_weights {r n m w : ℕ}
    (H : Matrix (Fin r) (Fin (n * m)) (ZMod 2))
    (M : Fin n → Matrix (Fin m) (Fin m) (ZMod 2))
    (hrow_blk : ∀ i : Fin r, (Finset.univ.filter fun j : Fin n => ∃ s : Fin m, H i (finProdFinEquiv (j, s)) ≠ 0).card * m ≤ w)
    (hcol_blk : ∀ j : Fin n, (Finset.univ.filter fun i : Fin r => ∃ s : Fin m, H i (finProdFinEquiv (j, s)) ≠ 0).card ≤ w) :
    (∀ i : Fin r, binWeight (fun t => mixCols H M i t) ≤ w) ∧
    (∀ t : Fin (n * m), binWeight (fun i => mixCols H M i t) ≤ w) := by
  constructor
  · intro i
    let B := Finset.univ.filter fun j : Fin n => ∃ s : Fin m, H i (finProdFinEquiv (j, s)) ≠ 0
    have hsub : (Finset.univ.filter fun t : Fin (n * m) => mixCols H M i t ≠ 0) ⊆
        B.biUnion fun j => Finset.univ.image fun s : Fin m => finProdFinEquiv (j, s) := by
      intro t ht
      have hnz := (Finset.mem_filter.mp ht).2
      obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective t
      have hj : j ∈ B := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hall; push Not at hall
        apply hnz; dsimp only [mixCols]; rw [Equiv.symm_apply_apply]
        exact Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩
    calc binWeight (fun t => mixCols H M i t)
        ≤ (B.biUnion fun j => Finset.univ.image fun s : Fin m => finProdFinEquiv (j, s)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ j ∈ B, (Finset.univ.image fun s : Fin m => finProdFinEquiv (j, s)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ B, m := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
      _ = B.card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ w := hrow_blk i
  · intro t
    obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective t
    let C := Finset.univ.filter fun i : Fin r => ∃ k : Fin m, H i (finProdFinEquiv (j, k)) ≠ 0
    have hsub : (Finset.univ.filter fun i : Fin r => mixCols H M i (finProdFinEquiv (j, s)) ≠ 0) ⊆ C := by
      intro i hi
      have hnz := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hall; push Not at hall
      apply hnz; dsimp only [mixCols]; rw [Equiv.symm_apply_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
    exact (Finset.card_le_card hsub).trans (hcol_blk j)

/-- Helper: enlarge `b` in `exists_large_b_for_eta` so that `m = Δ * b ≥ 2` and `(log2 3)/m < η`. -/
private theorem exists_large_b_for_hashing {Δ : ℕ} (hΔ : 1 ≤ Δ) {η γ : ℝ}
    (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ b : ℕ, 1 ≤ b ∧ Δ ≤ 2 ^ b ∧ 2 ≤ b * Δ ∧
      (binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(b * Δ : ℤ))) / Real.log 2) / ((b * Δ : ℕ) : ℝ) < η / 4 ∧
      Real.log 3 / Real.log 2 / ((b * Δ : ℕ) : ℝ) < η := by
  obtain ⟨b0, hb01, hb0q, hb0m, hb0eta⟩ := exists_large_b_for_eta hΔ hη hγ0 hγ1
  obtain ⟨b1, hb1⟩ := exists_nat_gt (Real.log 3 / Real.log 2 / η)
  let b := max b0 b1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hb0_le : b0 ≤ b := le_max_left _ _
  have hb1_le : b1 ≤ b := le_max_right _ _
  have hΔp : 1 ≤ Δ := hΔ
  have hq : Δ ≤ 2 ^ b := hb0q.trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hb0_le)
  have hm_ge : b0 * Δ ≤ b * Δ := Nat.mul_le_mul_right Δ hb0_le
  have hm_pos0 : (0 : ℝ) < ((b0 * Δ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((b * Δ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_le : 1 - (2 : ℝ) ^ (-(b0 * Δ : ℤ)) ≤ 1 - (2 : ℝ) ^ (-(b * Δ : ℤ)) := by
    have : (2 : ℝ) ^ (-(b * Δ : ℤ)) ≤ (2 : ℝ) ^ (-(b0 * Δ : ℤ)) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hm_ge)
    linarith
  have hsub0_pos : 0 < 1 - (2 : ℝ) ^ (-(b0 * Δ : ℤ)) := by
    have : (2 : ℝ) ^ (-(b0 * Δ : ℤ)) < 1 := by
      rw [← Nat.cast_mul, zpow_neg, zpow_natCast]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
    linarith
  have hlog_mono : Real.log (1 - (2 : ℝ) ^ (-(b0 * Δ : ℤ))) ≤
      Real.log (1 - (2 : ℝ) ^ (-(b * Δ : ℤ))) :=
    Real.log_le_log hsub0_pos hsub_le
  have hnum_nn : 0 ≤ binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(b * Δ : ℤ))) / Real.log 2 := by
    have hlog_np : Real.log (1 - (2 : ℝ) ^ (-(b * Δ : ℤ))) ≤ 0 := by
      apply Real.log_nonpos (lt_of_lt_of_le hsub0_pos hsub_le).le
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(b * Δ : ℤ)) := by positivity
      linarith
    have := binaryEntropy_nonneg hγ0 hγ1
    have := div_nonpos_of_nonpos_of_nonneg hlog_np hlog2.le
    linarith
  have hfrac_le :
      (binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(b * Δ : ℤ))) / Real.log 2) / ((b * Δ : ℕ) : ℝ) ≤
      (binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(b0 * Δ : ℤ))) / Real.log 2) / ((b0 * Δ : ℕ) : ℝ) := by
    have hnum_le : binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(b * Δ : ℤ))) / Real.log 2 ≤
        binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(b0 * Δ : ℤ))) / Real.log 2 := by
      have := div_le_div_of_nonneg_right hlog_mono hlog2.le
      linarith
    exact (div_le_div_of_nonneg_right hnum_le hm_pos.le).trans
      (div_le_div_of_nonneg_left (hnum_nn.trans hnum_le) hm_pos0 (by exact_mod_cast hm_ge))
  have hlog3_lt : Real.log 3 / Real.log 2 / ((b * Δ : ℕ) : ℝ) < η := by
    have hb_ge : (b1 : ℝ) ≤ ((b * Δ : ℕ) : ℝ) := by
      exact_mod_cast (hb1_le.trans (Nat.le_mul_of_pos_right b hΔ))
    rw [div_lt_iff₀ hm_pos]
    rw [div_lt_iff₀ hη] at hb1
    nlinarith
  exact ⟨b, hb01.trans hb0_le, hq, hb0m.trans hm_ge, hfrac_le.trans_lt hb0eta, hlog3_lt⟩

/-- Single-vector `GL_m(𝔽₂)` orbit hit bound: for fixed `u : Fin n → Vec2 m` of block support `J`,
the fraction of `A : Fin n → GL2 m` with `(fun j => (A j).inv *ᵥ u j) ∈ T` is at most
`|T| / (2^m - 1)^|J|`. -/
private theorem card_gl_inv_hit_le {n m : ℕ} (hm : 1 ≤ m)
    (u : Fin n → Vec2 m) (T : Finset (Fin n → Vec2 m))
    (hT_supp : ∀ v ∈ T, blockSupport v = blockSupport u) :
    (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ u j) ∈ T).card *
      (2 ^ m - 1) ^ (blockSupport u).card ≤
    T.card * Fintype.card (GL2 m) ^ n := by
  classical
  have hsingle : ∀ (v : Fin n → Vec2 m), blockSupport v = blockSupport u →
      (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ u j) = v).card *
        (2 ^ m - 1) ^ (blockSupport u).card =
      Fintype.card (GL2 m) ^ n := by
    intro v hv
    have hprod : (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ u j) = v).card =
        ∏ j : Fin n, (Finset.univ.filter fun a : GL2 m => a.inv *ᵥ u j = v j).card := by
      have h1 : (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ u j) = v) =
          Fintype.piFinset fun j => Finset.univ.filter fun a : GL2 m => a.inv *ᵥ u j = v j := by
        ext A; simp [Fintype.mem_piFinset, funext_iff]
      rw [h1, Fintype.card_piFinset]
    rw [hprod]
    have hpow : (2 ^ m - 1) ^ (blockSupport u).card =
        ∏ j : Fin n, if u j ≠ 0 then 2 ^ m - 1 else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1; apply Finset.card_bij (fun j _ => j)
      · intro j hj; simpa [blockSupport] using hj
      · intro _ _ _ _ h; exact h
      · intro j hj; exact ⟨j, by simpa [blockSupport] using hj, rfl⟩
    have hGn : Fintype.card (GL2 m) ^ n = ∏ _j : Fin n, Fintype.card (GL2 m) := by simp
    rw [hpow, hGn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hiff : v j ≠ 0 ↔ u j ≠ 0 := by
      have hmem := Finset.ext_iff.mp hv j
      simpa [blockSupport] using hmem
    by_cases hj : u j ≠ 0
    · have hvj : v j ≠ 0 := hiff.mpr hj
      rw [ite_eq_left hj]; exact card_gl_hit_vec_mul_eq hm hj hvj
    · push Not at hj
      have hvj : v j = 0 := not_not.mp fun hvn => hiff.mp hvn hj
      rw [ite_eq_right (not_not.mpr hj), mul_one, hj, hvj]
      simp [Matrix.mulVec_zero]
  have hsum : (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ u j) ∈ T).card =
      ∑ v ∈ T, (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ u j) = v).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ u j) ∈ T)
      (f := fun A : Fin n → GL2 m => fun j => (A j).inv *ᵥ u j)
      (t := T) (fun A hA => (Finset.mem_filter.mp hA).2)]
    refine Finset.sum_congr rfl fun v hv => ?_
    congr 1; ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ hv, h⟩⟩
  rw [hsum, Finset.sum_mul]
  calc ∑ v ∈ T, (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ u j) = v).card *
          (2 ^ m - 1) ^ (blockSupport u).card
      = ∑ _v ∈ T, Fintype.card (GL2 m) ^ n :=
          Finset.sum_congr rfl fun v hv => hsingle v (hT_supp v hv)
    _ = T.card * Fintype.card (GL2 m) ^ n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ T.card * Fintype.card (GL2 m) ^ n := le_rfl

/-- Transpose version of `card_gl_inv_hit_le`. -/
private theorem card_gl_tr_hit_le {n m : ℕ} (hm : 1 ≤ m)
    (u : Fin n → Vec2 m) (T : Finset (Fin n → Vec2 m))
    (hT_supp : ∀ v ∈ T, blockSupport v = blockSupport u) :
    (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ u j) ∈ T).card *
      (2 ^ m - 1) ^ (blockSupport u).card ≤
    T.card * Fintype.card (GL2 m) ^ n := by
  classical
  have hsingle : ∀ (v : Fin n → Vec2 m), blockSupport v = blockSupport u →
      (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ u j) = v).card *
        (2 ^ m - 1) ^ (blockSupport u).card =
      Fintype.card (GL2 m) ^ n := by
    intro v hv
    have hprod : (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ u j) = v).card =
        ∏ j : Fin n, (Finset.univ.filter fun a : GL2 m => a.valᵀ *ᵥ u j = v j).card := by
      have h1 : (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ u j) = v) =
          Fintype.piFinset fun j => Finset.univ.filter fun a : GL2 m => a.valᵀ *ᵥ u j = v j := by
        ext A; simp [Fintype.mem_piFinset, funext_iff]
      rw [h1, Fintype.card_piFinset]
    rw [hprod]
    have hpow : (2 ^ m - 1) ^ (blockSupport u).card =
        ∏ j : Fin n, if u j ≠ 0 then 2 ^ m - 1 else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1; apply Finset.card_bij (fun j _ => j)
      · intro j hj; simpa [blockSupport] using hj
      · intro _ _ _ _ h; exact h
      · intro j hj; exact ⟨j, by simpa [blockSupport] using hj, rfl⟩
    have hGn : Fintype.card (GL2 m) ^ n = ∏ _j : Fin n, Fintype.card (GL2 m) := by simp
    rw [hpow, hGn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hiff : v j ≠ 0 ↔ u j ≠ 0 := by
      have hmem := Finset.ext_iff.mp hv j
      simpa [blockSupport] using hmem
    by_cases hj : u j ≠ 0
    · have hvj : v j ≠ 0 := hiff.mpr hj
      rw [ite_eq_left hj]; exact card_gl_hit_vec_tr_mul_eq hm hj hvj
    · push Not at hj
      have hvj : v j = 0 := not_not.mp fun hvn => hiff.mp hvn hj
      rw [ite_eq_right (not_not.mpr hj), mul_one, hj, hvj]
      simp [Matrix.mulVec_zero]
  have hsum : (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ u j) ∈ T).card =
      ∑ v ∈ T, (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ u j) = v).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ u j) ∈ T)
      (f := fun A : Fin n → GL2 m => fun j => (A j).valᵀ *ᵥ u j)
      (t := T) (fun A hA => (Finset.mem_filter.mp hA).2)]
    refine Finset.sum_congr rfl fun v hv => ?_
    congr 1; ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ hv, h⟩⟩
  rw [hsum, Finset.sum_mul]
  calc ∑ v ∈ T, (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ u j) = v).card *
          (2 ^ m - 1) ^ (blockSupport u).card
      = ∑ _v ∈ T, Fintype.card (GL2 m) ^ n :=
          Finset.sum_congr rfl fun v hv => hsingle v (hT_supp v hv)
    _ = T.card * Fintype.card (GL2 m) ^ n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ T.card * Fintype.card (GL2 m) ^ n := le_rfl

private def margX (P : Sym → ℝ) (x : ZMod 2) : ℝ := P (x, 0) + P (x, 1)
private def margZ (P : Sym → ℝ) (z : ZMod 2) : ℝ := P (0, z) + P (1, z)

private theorem ent2_cond_ineqs (P : Sym → ℝ) (hP0 : ∀ a, 0 ≤ P a) (hPsum : ∑ a : Sym, P a = 1) :
    0 ≤ ent2 P - ent2 (margZ P) ∧
    0 ≤ ent2 P - ent2 (margX P) ∧
    (ent2 P - ent2 (margZ P)) + (ent2 P - ent2 (margX P)) ≤ ent2 P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum2 : ∀ f : ZMod 2 → ℝ, ∑ x : ZMod 2, f x = f 0 + f 1 := fun f => by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have hZ_le : ent2 (margZ P) ≤ ent2 P := by
    have hterm : ∀ z : ZMod 2, negPLogP (margZ P z) ≤
        negPLogP (P (0, z)) + negPLogP (P (1, z)) := fun z => by
      unfold negPLogP margZ InfoTheory.log2
      have h0 := hP0 (0, z); have h1 := hP0 (1, z)
      by_cases h0z : P (0, z) ≤ 0
      · have he0 : P (0, z) = 0 := le_antisymm h0z h0
        simp [he0]
      · by_cases h1z : P (1, z) ≤ 0
        · have he1 : P (1, z) = 0 := le_antisymm h1z h1
          simp [he1]
        · have h0p : 0 < P (0, z) := lt_of_not_ge h0z
          have h1p : 0 < P (1, z) := lt_of_not_ge h1z
          have hsp : 0 < P (0, z) + P (1, z) := add_pos h0p h1p
          have hl0 : Real.log (P (0, z)) ≤ Real.log (P (0, z) + P (1, z)) :=
            Real.log_le_log h0p (by linarith)
          have hl1 : Real.log (P (1, z)) ≤ Real.log (P (0, z) + P (1, z)) :=
            Real.log_le_log h1p (by linarith)
          simp only [not_le.mpr h0p, not_le.mpr h1p, not_le.mpr hsp, ite_false]
          have : -(P (0, z) + P (1, z)) * (Real.log (P (0, z) + P (1, z)) / Real.log 2) =
              -P (0, z) * (Real.log (P (0, z) + P (1, z)) / Real.log 2) +
              -P (1, z) * (Real.log (P (0, z) + P (1, z)) / Real.log 2) := by ring
          rw [this]
          have ha := mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hl0 hlog2.le) (by linarith : -P (0, z) ≤ 0)
          have hb := mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hl1 hlog2.le) (by linarith : -P (1, z) ≤ 0)
          linarith
    unfold ent2
    have hsumP : ∑ a : Sym, negPLogP (P a) =
        (negPLogP (P (0, 0)) + negPLogP (P (1, 0))) + (negPLogP (P (0, 1)) + negPLogP (P (1, 1))) := by
      rw [Fintype.sum_prod_type, hsum2]; simp_rw [hsum2]; ring
    have hsumZ : ∑ z : ZMod 2, negPLogP (margZ P z) =
        negPLogP (margZ P 0) + negPLogP (margZ P 1) := hsum2 _
    rw [hsumP, hsumZ]; linarith [hterm 0, hterm 1]
  have hX_le : ent2 (margX P) ≤ ent2 P := by
    have hterm : ∀ x : ZMod 2, negPLogP (margX P x) ≤
        negPLogP (P (x, 0)) + negPLogP (P (x, 1)) := fun x => by
      unfold negPLogP margX InfoTheory.log2
      have h0 := hP0 (x, 0); have h1 := hP0 (x, 1)
      by_cases h0z : P (x, 0) ≤ 0
      · have he0 : P (x, 0) = 0 := le_antisymm h0z h0
        simp [he0]
      · by_cases h1z : P (x, 1) ≤ 0
        · have he1 : P (x, 1) = 0 := le_antisymm h1z h1
          simp [he1]
        · have h0p : 0 < P (x, 0) := lt_of_not_ge h0z
          have h1p : 0 < P (x, 1) := lt_of_not_ge h1z
          have hsp : 0 < P (x, 0) + P (x, 1) := add_pos h0p h1p
          have hl0 : Real.log (P (x, 0)) ≤ Real.log (P (x, 0) + P (x, 1)) :=
            Real.log_le_log h0p (by linarith)
          have hl1 : Real.log (P (x, 1)) ≤ Real.log (P (x, 0) + P (x, 1)) :=
            Real.log_le_log h1p (by linarith)
          simp only [not_le.mpr h0p, not_le.mpr h1p, not_le.mpr hsp, ite_false]
          have : -(P (x, 0) + P (x, 1)) * (Real.log (P (x, 0) + P (x, 1)) / Real.log 2) =
              -P (x, 0) * (Real.log (P (x, 0) + P (x, 1)) / Real.log 2) +
              -P (x, 1) * (Real.log (P (x, 0) + P (x, 1)) / Real.log 2) := by ring
          rw [this]
          have ha := mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hl0 hlog2.le) (by linarith : -P (x, 0) ≤ 0)
          have hb := mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hl1 hlog2.le) (by linarith : -P (x, 1) ≤ 0)
          linarith
    unfold ent2
    have hsumP : ∑ a : Sym, negPLogP (P a) =
        (negPLogP (P (0, 0)) + negPLogP (P (0, 1))) + (negPLogP (P (1, 0)) + negPLogP (P (1, 1))) := by
      rw [Fintype.sum_prod_type, hsum2]; simp_rw [hsum2]
    have hsumX : ∑ x : ZMod 2, negPLogP (margX P x) =
        negPLogP (margX P 0) + negPLogP (margX P 1) := hsum2 _
    rw [hsumP, hsumX]; linarith [hterm 0, hterm 1]
  have hsubadd : ent2 P ≤ ent2 (margX P) + ent2 (margZ P) := by
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by fin_cases z; exact Or.inl rfl; exact Or.inr rfl
    have hle_diff : ∀ a : Sym,
        P a * (Real.log (margX P a.1 * margZ P a.2) - Real.log (P a)) ≤
          margX P a.1 * margZ P a.2 - P a := fun a => by
      by_cases h0 : P a = 0
      · simp only [h0, zero_mul, sub_zero]
        exact mul_nonneg (add_nonneg (hP0 _) (hP0 _)) (add_nonneg (hP0 _) (hP0 _))
      · have hpa : 0 < P a := lt_of_le_of_ne (hP0 a) (Ne.symm h0)
        have hxa : 0 < margX P a.1 := by
          rcases a with ⟨x, z⟩
          have h0' := hP0 (x, 0); have h1' := hP0 (x, 1)
          rcases hz2 z with rfl | rfl <;> dsimp only [margX] <;> linarith
        have hza : 0 < margZ P a.2 := by
          rcases a with ⟨x, z⟩
          have h0' := hP0 (0, z); have h1' := hP0 (1, z)
          rcases hz2 x with rfl | rfl <;> dsimp only [margZ] <;> linarith
        have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hxa hza) hpa)
        rw [Real.log_div (mul_pos hxa hza).ne' hpa.ne'] at hlog
        have := mul_le_mul_of_nonneg_left hlog hpa.le
        have hrhs : P a * (margX P a.1 * margZ P a.2 / P a - 1) =
            margX P a.1 * margZ P a.2 - P a := by field_simp [hpa.ne']
        linarith
    have hsum_le : ∑ a : Sym, P a * (Real.log (margX P a.1 * margZ P a.2) - Real.log (P a)) ≤ 0 := by
      calc _ ≤ ∑ a : Sym, (margX P a.1 * margZ P a.2 - P a) := Finset.sum_le_sum fun a _ => hle_diff a
        _ = (∑ x : ZMod 2, margX P x) * (∑ z : ZMod 2, margZ P z) - ∑ a : Sym, P a := by
              rw [Finset.sum_sub_distrib, Fintype.sum_prod_type, Finset.sum_mul]
              congr 1; refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only; exact (Finset.mul_sum _ _ _).symm
        _ = 1 * 1 - 1 := by
              have hX : ∑ x : ZMod 2, margX P x = 1 := by
                rw [← hPsum, Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun x _ => (hsum2 fun z => P (x, z)).symm
              have hZ : ∑ z : ZMod 2, margZ P z = 1 := by
                rw [← hPsum, Fintype.sum_prod_type, Finset.sum_comm]
                refine Finset.sum_congr rfl fun z _ => (hsum2 fun x => P (x, z)).symm
              rw [hX, hZ, hPsum]
        _ = 0 := by norm_num
    have hsplit : ∑ a : Sym, P a * (Real.log (margX P a.1 * margZ P a.2) - Real.log (P a)) =
        (ent2 P - ent2 (margX P) - ent2 (margZ P)) * Real.log 2 := by
      have hP_term : ∀ a : Sym, -P a * Real.log (P a) = negPLogP (P a) * Real.log 2 := fun a => by
        unfold negPLogP InfoTheory.log2
        by_cases h : P a ≤ 0
        · have : P a = 0 := le_antisymm h (hP0 a); simp [this]
        · simp only [h, ite_false]; field_simp [hlog2.ne']
      have hX_term : ∑ a : Sym, P a * Real.log (margX P a.1) = -ent2 (margX P) * Real.log 2 := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ x : ZMod 2, ∑ z : ZMod 2, P (x, z) * Real.log (margX P x) =
            -negPLogP (margX P x) * Real.log 2 := fun x => by
          rw [← Finset.sum_mul, hsum2]
          change margX P x * Real.log (margX P x) = _
          unfold negPLogP InfoTheory.log2
          have hx0 : 0 ≤ margX P x := add_nonneg (hP0 _) (hP0 _)
          by_cases h : margX P x ≤ 0
          · have : margX P x = 0 := le_antisymm h hx0; simp [this]
          · simp only [h, ite_false]; field_simp [hlog2.ne']
        simp_rw [h1]; rw [← Finset.sum_mul, Finset.sum_neg_distrib]; rfl
      have hZ_term : ∑ a : Sym, P a * Real.log (margZ P a.2) = -ent2 (margZ P) * Real.log 2 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have h1 : ∀ z : ZMod 2, ∑ x : ZMod 2, P (x, z) * Real.log (margZ P z) =
            -negPLogP (margZ P z) * Real.log 2 := fun z => by
          rw [← Finset.sum_mul, hsum2]
          change margZ P z * Real.log (margZ P z) = _
          unfold negPLogP InfoTheory.log2
          have hz0 : 0 ≤ margZ P z := add_nonneg (hP0 _) (hP0 _)
          by_cases h : margZ P z ≤ 0
          · have : margZ P z = 0 := le_antisymm h hz0; simp [this]
          · simp only [h, ite_false]; field_simp [hlog2.ne']
        simp_rw [h1]; rw [← Finset.sum_mul, Finset.sum_neg_distrib]; rfl
      have hlog_prod : ∀ a : Sym, P a * Real.log (margX P a.1 * margZ P a.2) =
          P a * Real.log (margX P a.1) + P a * Real.log (margZ P a.2) := fun a => by
        by_cases h0 : P a = 0
        · simp [h0]
        · have hpa : 0 < P a := lt_of_le_of_ne (hP0 a) (Ne.symm h0)
          have hxa : 0 < margX P a.1 := by
            rcases a with ⟨x, z⟩
            have h0' := hP0 (x, 0); have h1' := hP0 (x, 1)
            rcases hz2 z with rfl | rfl <;> dsimp only [margX] <;> linarith
          have hza : 0 < margZ P a.2 := by
            rcases a with ⟨x, z⟩
            have h0' := hP0 (0, z); have h1' := hP0 (1, z)
            rcases hz2 x with rfl | rfl <;> dsimp only [margZ] <;> linarith
          rw [Real.log_mul hxa.ne' hza.ne', mul_add]
      calc ∑ a : Sym, P a * (Real.log (margX P a.1 * margZ P a.2) - Real.log (P a))
          = (∑ a : Sym, P a * Real.log (margX P a.1)) +
            (∑ a : Sym, P a * Real.log (margZ P a.2)) +
            (∑ a : Sym, -P a * Real.log (P a)) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              have := hlog_prod a; linarith
        _ = (-ent2 (margX P) * Real.log 2) + (-ent2 (margZ P) * Real.log 2) +
            (ent2 P * Real.log 2) := by
              rw [hX_term, hZ_term]
              congr 1; simp_rw [hP_term]; rw [← Finset.sum_mul]; rfl
        _ = (ent2 P - ent2 (margX P) - ent2 (margZ P)) * Real.log 2 := by ring
    rw [hsplit] at hsum_le
    nlinarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Standalone paired-collision probability bound for `GL_m(𝔽₂)^n` mixing. -/
private theorem paired_collision_prob_le {mX mZ n m : ℕ} (hm2 : 2 ≤ m)
    (Hx : Matrix (Fin mX) (Fin (n * m)) (ZMod 2))
    (Hz : Matrix (Fin mZ) (Fin (n * m)) (ZMod 2))
    (eX eZ : Fin (n * m) → ZMod 2) :
    let x := toBlocks eX
    let z := toBlocks eZ
    let JX := blockSupport x
    let JZ := blockSupport z
    let TX := Finset.univ.filter fun v : Fin n → Vec2 m => Hz *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JX
    let TZ := Finset.univ.filter fun v : Fin n → Vec2 m => Hx *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JZ
    ((Finset.univ.filter fun A : Fin n → GL2 m =>
        mixCols Hz (fun j => (A j).invᵀ) *ᵥ eX = 0 ∧
        mixCols Hx (fun j => (A j).val) *ᵥ eZ = 0).card : ℝ) /
      ((Fintype.card (GL2 m) ^ n : ℕ) : ℝ) ≤
    (3 : ℝ) ^ n *
      ((TX.card : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ^ JX.card) *
      ((TZ.card : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ^ JZ.card) := by
  classical
  dsimp only
  let x := toBlocks eX
  let z := toBlocks eZ
  let JX := blockSupport x
  let JZ := blockSupport z
  let TX := Finset.univ.filter fun v : Fin n → Vec2 m => Hz *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JX
  let TZ := Finset.univ.filter fun v : Fin n → Vec2 m => Hx *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JZ
  let Gtot := Fintype.card (GL2 m) ^ n
  have hGpos : (0 : ℝ) < (Gtot : ℝ) := by
    have hGLpos : 0 < Fintype.card (GL2 m) := Fintype.card_pos_iff.mpr ⟨1⟩
    exact_mod_cast Nat.pow_pos hGLpos
  let trEquiv : (Fin n → GL2 m) ≃ (Fin n → GL2 m) :=
    { toFun := fun A j =>
        ⟨(A j).valᵀ, (A j).invᵀ,
          by rw [← Matrix.transpose_mul, (A j).inv_val, Matrix.transpose_one],
          by rw [← Matrix.transpose_mul, (A j).val_inv, Matrix.transpose_one]⟩
      invFun := fun B j =>
        ⟨(B j).valᵀ, (B j).invᵀ,
          by rw [← Matrix.transpose_mul, (B j).inv_val, Matrix.transpose_one],
          by rw [← Matrix.transpose_mul, (B j).val_inv, Matrix.transpose_one]⟩
      left_inv := fun A => funext fun j => Units.ext (Matrix.transpose_transpose _)
      right_inv := fun B => funext fun j => Units.ext (Matrix.transpose_transpose _) }
  have hcard_eq : (Finset.univ.filter fun A : Fin n → GL2 m =>
      mixCols Hz (fun j => (A j).invᵀ) *ᵥ eX = 0 ∧
      mixCols Hx (fun j => (A j).val) *ᵥ eZ = 0).card ≤
      (Finset.univ.filter fun B : Fin n → GL2 m =>
        (fun j => (B j).inv *ᵥ x j) ∈ TX ∧ (fun j => (B j).valᵀ *ᵥ z j) ∈ TZ).card := by
    refine Finset.card_le_card_of_injOn trEquiv (fun A hA => ?_) (fun _ _ _ _ h => trEquiv.injective h)
    obtain ⟨hkerX, hkerZ⟩ := (Finset.mem_filter.mp hA).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
    · have h1 : Hz *ᵥ blockDiagApply (fun j => (A j).invᵀ) eX = 0 := by rwa [← mixCols_mulVec]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
      ext j; simp only [JX, blockSupport, Finset.mem_filter, Finset.mem_univ, true_and]
      have hinv : (trEquiv A j).inv = (A j).invᵀ := rfl
      rw [hinv]
      constructor
      · intro h0 h1; apply h0; rw [h1, Matrix.mulVec_zero]
      · intro h1 h0; apply h1
        have := congrArg ((A j).valᵀ *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, (A j).inv_val, Matrix.transpose_one,
          Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
    · have h1 : Hx *ᵥ blockDiagApply (fun j => (A j).val) eZ = 0 := by rwa [← mixCols_mulVec]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
      ext j; simp only [JZ, blockSupport, Finset.mem_filter, Finset.mem_univ, true_and]
      have hval : (trEquiv A j).valᵀ = (A j).val := Matrix.transpose_transpose _
      rw [hval]
      constructor
      · intro h0 h1; apply h0; rw [h1, Matrix.mulVec_zero]
      · intro h1 h0; apply h1
        have := congrArg ((A j).inv *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, (A j).inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
  have hcoup := gl_orbit_coupling_bound hm2 x z TX TZ
  have hhitX := card_gl_inv_hit_le (by omega) x TX (fun v hv => (Finset.mem_filter.mp hv).2.2)
  have hhitZ := card_gl_tr_hit_le (by omega) z TZ (fun v hv => (Finset.mem_filter.mp hv).2.2)
  have hpos_X : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) ^ JX.card := by
    have : 1 ≤ 2 ^ m - 1 := by have := Nat.le_self_pow (by omega : m ≠ 0) 2; omega
    exact_mod_cast Nat.pow_pos this
  have hpos_Z : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) ^ JZ.card := by
    have : 1 ≤ 2 ^ m - 1 := by have := Nat.le_self_pow (by omega : m ≠ 0) 2; omega
    exact_mod_cast Nat.pow_pos this
  have hX_prob : ((Finset.univ.filter fun B : Fin n → GL2 m => (fun j => (B j).inv *ᵥ x j) ∈ TX).card : ℝ) / (Gtot : ℝ) ≤
      (TX.card : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ^ JX.card := by
    rw [div_le_div_iff₀ hGpos hpos_X]; exact_mod_cast hhitX
  have hZ_prob : ((Finset.univ.filter fun B : Fin n → GL2 m => (fun j => (B j).valᵀ *ᵥ z j) ∈ TZ).card : ℝ) / (Gtot : ℝ) ≤
      (TZ.card : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ^ JZ.card := by
    rw [div_le_div_iff₀ hGpos hpos_Z]; exact_mod_cast hhitZ
  have hratio_le : ((Finset.univ.filter fun B : Fin n → GL2 m =>
        (fun j => (B j).inv *ᵥ x j) ∈ TX ∧ (fun j => (B j).valᵀ *ᵥ z j) ∈ TZ).card : ℝ) / (Gtot : ℝ) ≤
      (3 : ℝ) ^ n *
        (((Finset.univ.filter fun B : Fin n → GL2 m => (fun j => (B j).inv *ᵥ x j) ∈ TX).card : ℝ) / (Gtot : ℝ)) *
        (((Finset.univ.filter fun B : Fin n → GL2 m => (fun j => (B j).valᵀ *ᵥ z j) ∈ TZ).card : ℝ) / (Gtot : ℝ)) := by
    have hcoupR : ((Finset.univ.filter fun B : Fin n → GL2 m =>
          (fun j => (B j).inv *ᵥ x j) ∈ TX ∧ (fun j => (B j).valᵀ *ᵥ z j) ∈ TZ).card : ℝ) * (Gtot : ℝ) ≤
        (3 : ℝ) ^ n *
          ((Finset.univ.filter fun B : Fin n → GL2 m => (fun j => (B j).inv *ᵥ x j) ∈ TX).card : ℝ) *
          ((Finset.univ.filter fun B : Fin n → GL2 m => (fun j => (B j).valᵀ *ᵥ z j) ∈ TZ).card : ℝ) := by
      exact_mod_cast hcoup
    have hrew : (3 : ℝ) ^ n *
        (((Finset.univ.filter fun B : Fin n → GL2 m => (fun j => (B j).inv *ᵥ x j) ∈ TX).card : ℝ) / (Gtot : ℝ)) *
        (((Finset.univ.filter fun B : Fin n → GL2 m => (fun j => (B j).valᵀ *ᵥ z j) ∈ TZ).card : ℝ) / (Gtot : ℝ)) =
        ((3 : ℝ) ^ n *
          ((Finset.univ.filter fun B : Fin n → GL2 m => (fun j => (B j).inv *ᵥ x j) ∈ TX).card : ℝ) *
          ((Finset.univ.filter fun B : Fin n → GL2 m => (fun j => (B j).valᵀ *ᵥ z j) ∈ TZ).card : ℝ)) /
          ((Gtot : ℝ) * (Gtot : ℝ)) := by field_simp [hGpos.ne']
    rw [hrew, div_le_div_iff₀ hGpos (mul_pos hGpos hGpos)]
    have := mul_le_mul_of_nonneg_right hcoupR hGpos.le
    linarith
  calc ((Finset.univ.filter fun A : Fin n → GL2 m =>
          mixCols Hz (fun j => (A j).invᵀ) *ᵥ eX = 0 ∧
          mixCols Hx (fun j => (A j).val) *ᵥ eZ = 0).card : ℝ) / (Gtot : ℝ)
      ≤ ((Finset.univ.filter fun B : Fin n → GL2 m =>
          (fun j => (B j).inv *ᵥ x j) ∈ TX ∧ (fun j => (B j).valᵀ *ᵥ z j) ∈ TZ).card : ℝ) / (Gtot : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_eq) hGpos.le
    _ ≤ (3 : ℝ) ^ n *
          (((Finset.univ.filter fun B : Fin n → GL2 m => (fun j => (B j).inv *ᵥ x j) ∈ TX).card : ℝ) / (Gtot : ℝ)) *
          (((Finset.univ.filter fun B : Fin n → GL2 m => (fun j => (B j).valᵀ *ᵥ z j) ∈ TZ).card : ℝ) / (Gtot : ℝ)) :=
          hratio_le
    _ ≤ (3 : ℝ) ^ n *
          ((TX.card : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ^ JX.card) *
          ((TZ.card : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ^ JZ.card) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hX_prob (by positivity)) hZ_prob (by positivity) (by positivity)

set_option maxHeartbeats 3200000 in
open scoped Classical in
/-- **Theorem `thm:pauli-hashing` (Joint Pauli Hashing for Strict `w`-LDPC Binary CSS Codes).**
The decoder looks for the coset of a jointly typical error with the measured syndrome, where
"typical" refers to the strongly typical set `T_N(ν)` of Appendix A with a fixed tolerance `ν`. -/
theorem thm_pauli_hashing (hLZ : HasHighRateBaseFamily)
    (P : Sym → ℝ) (hP0 : ∀ a, 0 ≤ P a) (hPsum : ∑ a : Sym, P a = 1)
    {R : ℝ} (hR0 : 0 < R) (hRlt : R < 1 - ent2 P) :
    ∃ (w : ℕ) (E0 ν : ℝ), 0 < E0 ∧ 0 < ν ∧
      ∀ N0 : ℕ, ∃ (N mX mZ k : ℕ)
        (Hx : Matrix (Fin mX) (Fin N) (ZMod 2))
        (Hz : Matrix (Fin mZ) (Fin N) (ZMod 2)),
        N0 ≤ N ∧ 1 ≤ N ∧
        (∀ i j, ∑ t, Hx i t * Hz j t = 0) ∧
        (∀ i, binWeight (fun t => Hx i t) ≤ w) ∧
        (∀ t, binWeight (fun i => Hx i t) ≤ w) ∧
        (∀ j, binWeight (fun t => Hz j t) ≤ w) ∧
        (∀ t, binWeight (fun j => Hz j t) ≤ w) ∧
        k + Module.finrank (ZMod 2) (rowSpace Hx) + Module.finrank (ZMod 2) (rowSpace Hz) ≤ N ∧
        R * (N : ℝ) ≤ (k : ℝ) ∧
        (∑ ω ∈ Finset.univ.filter (JointTypLogicalError Hx Hz (stronglyTypical P ν)), prodProb P ω) ≤
          (2 : ℝ) ^ (-E0 * (N : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set HXZ := ent2 P
  set HXgZ := HXZ - ent2 (margZ P)
  set HZgX := HXZ - ent2 (margX P)
  obtain ⟨hHXgZ_nn, hHZgX_nn, hcond_sum_le⟩ := ent2_cond_ineqs P hP0 hPsum
  -- Choose `αX, αZ` satisfying (eq:hashing-alphas)
  set S_tgt := (HXZ + (1 - R)) / 2
  set ΔH := S_tgt - HXgZ - HZgX
  have hΔH : 0 < ΔH := by dsimp only [ΔH, S_tgt]; linarith
  set αX := HXgZ + ΔH / 2
  set αZ := HZgX + ΔH / 2
  have hαX_gt : HXgZ < αX := by dsimp only [αX]; linarith
  have hαZ_gt : HZgX < αZ := by dsimp only [αZ]; linarith
  have hαX_pos : 0 < αX := by linarith
  have hαZ_pos : 0 < αZ := by linarith
  have hsum_gt : HXZ < αX + αZ := by dsimp only [αX, αZ, ΔH, S_tgt]; linarith
  have hsum_lt : αX + αZ < 1 - R := by dsimp only [αX, αZ, ΔH, S_tgt]; linarith
  have hαX1 : αX < 1 := by linarith
  have hαZ1 : αZ < 1 := by linarith
  set ζ := min (min (αX - HXgZ) (αZ - HZgX)) (αX + αZ - HXZ)
  have hζ : 0 < ζ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  set gap := (1 - R) - (αX + αZ)
  have hgap : 0 < gap := by linarith
  set ξ := gap / 4
  set κ := gap / 4
  have hξ : 0 < ξ := by dsimp only [ξ]; linarith
  have hκ : 0 < κ := by dsimp only [κ]; linarith
  have hrate_coeff : R ≤ (1 - ξ) * (1 - αX - αZ - κ) := by
    have h1 : 0 ≤ 1 - αX - αZ - κ := by dsimp only [κ, gap]; linarith
    have h2 : 1 - αX - αZ - κ ≤ 1 := by linarith
    have h3 : ξ * (1 - αX - αZ - κ) ≤ ξ * 1 := mul_le_mul_of_nonneg_left h2 hξ.le
    dsimp only [ξ, κ, gap] at *; linarith
  set η := ζ / 12
  have hη : 0 < η := by dsimp only [η]; linarith
  set u := ζ / 12
  have hu : 0 < u := by dsimp only [u]; linarith
  set θ := min (min αX αZ) (η / 4) / 2
  have hθ_pos : 0 < θ := by positivity
  set τX := αX - θ
  set τZ := αZ - θ
  have hτX0 : 0 ≤ τX := by
    have : θ ≤ αX := by
      have h1 := min_le_left (min αX αZ) (η / 4)
      have h2 := min_le_left αX αZ
      dsimp only [θ]; linarith
    dsimp only [τX]; linarith
  have hτZ0 : 0 ≤ τZ := by
    have : θ ≤ αZ := by
      have h1 := min_le_left (min αX αZ) (η / 4)
      have h2 := min_le_right αX αZ
      dsimp only [θ]; linarith
    dsimp only [τZ]; linarith
  have hθ_le_eta : θ ≤ η / 4 := by
    have h1 := min_le_right (min αX αZ) (η / 4); dsimp only [θ]; linarith
  have hτXα : τX < αX := by dsimp only [τX]; linarith
  have hτZα : τZ < αZ := by dsimp only [τZ]; linarith
  -- Query `hLZ` for `(wb, δb)` and pick `γ ≤ min(δb, 1/2, η/4)`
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
    dsimp only [γ]; linarith
  -- Choose `Δ ≥ 2` and `b ≥ 1` with `m = Δ * b ≥ 2`, `(h2(γ) - log2(1 - 2^(-m)))/m < η/4`, `(log2 3)/m < η`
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
  have hk0_pos : 1 ≤ Δ - aX - aZ := by
    have hsum_k : αX + αZ + κ < 1 := by dsimp only [κ, gap]; linarith
    have hlt : ((aX + aZ : ℕ) : ℝ) < (Δ : ℝ) := by
      have : (αX + αZ + κ) * (Δ : ℝ) < 1 * (Δ : ℝ) :=
        mul_lt_mul_of_pos_right hsum_k (Nat.cast_pos.mpr (by omega))
      linarith
    have hnat : aX + aZ < Δ := by exact_mod_cast hlt
    omega
  set k0 := Δ - aX - aZ
  obtain ⟨b, hb1, hq, hm2, hm_eta, hm_log3⟩ :=
    exists_large_b_for_hashing (show 1 ≤ Δ by omega) hη hγ0.le (by linarith : γ ≤ 1)
  set m := Δ * b
  have hm_eq_bd : b * Δ = m := mul_comm b Δ
  rw [hm_eq_bd] at hm2 hm_eta hm_log3
  have houter := build_ael_outer_css wb hδb0 hδb_half hbase
    hτX0 hτXα hαX1 hτZ0 hτZα hαZ1 hγ0 hγ_half hγ_le_δb
    hΔ2 hΔcut haX1 haZ1 hk0_pos hb1 hq
  -- Get strongly typical set threshold `(c0, Ntyp)`
  obtain ⟨ν, c0, Ntyp, hν, hc0, _hNtyp1, htyp⟩ := exists_strongly_typical_set P hP0 hPsum hu
  set E0 := min (ζ / 6) c0 / 2
  have hE0 : 0 < E0 := by positivity
  have hE0_lt_zeta : E0 < ζ / 6 := by
    have h1 := min_le_left (ζ / 6) c0; dsimp only [E0]; linarith
  have hE0_lt_c0 : E0 < c0 := by
    have h1 := min_le_right (ζ / 6) c0; dsimp only [E0]; linarith
  refine ⟨m * Δ * (wb + 1), E0, ν, hE0, hν, fun N0 => ?_⟩
  -- Pick `nReq` large enough for `N0`, `Ntyp`, `n > 4/η`, and the union-bound constant `12 * 2^(-E0 N) ≤ 1`
  set Nconst := Real.log 12 / Real.log 2 / (min (ζ / 6) c0 - E0)
  obtain ⟨nReq, hnReq⟩ := exists_nat_gt (max (max (max (N0 : ℝ) (Ntyp : ℝ)) (4 / η)) (max Nconst 1))
  have hnReq_N0 : N0 ≤ nReq := by
    have : (N0 : ℝ) ≤ (nReq : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hnReq.le))
    exact_mod_cast this
  have hnReq_typ : Ntyp ≤ nReq := by
    have : (Ntyp : ℝ) ≤ (nReq : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hnReq.le))
    exact_mod_cast this
  have hnReq_eta : 4 / η < (nReq : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hnReq
  have hnReq_const : Nconst < (nReq : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hnReq
  obtain ⟨n, mX, mZ, k, Hx, Hz, hn_ge, hn1, hcomm, hxr_blk, hzr_blk, hxc_blk, hzc_blk,
    hk_dim, hk_rate, hshortZ, hshortX, hSZ_bd, hSX_bd⟩ := houter nReq
  let N := n * m
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hn_eta : 4 / η < (n : ℝ) := lt_of_lt_of_le hnReq_eta (by exact_mod_cast hn_ge)
  have hN_ge_N0 : N0 ≤ N := (hnReq_N0.trans hn_ge).trans (Nat.le_mul_of_pos_right n (by omega))
  have hN_ge_typ : Ntyp ≤ N := (hnReq_typ.trans hn_ge).trans (Nat.le_mul_of_pos_right n (by omega))
  have hN1 : 1 ≤ N := Nat.mul_pos hn1 (by omega)
  -- Typical set `T` on `Fin N → Sym`
  obtain ⟨T, hT_eq, hT_atyp, hT_card, hT_condX, hT_condZ⟩ := htyp N hN_ge_typ
  -- Rate check `R * N ≤ k`
  have hk_ok : R * (N : ℝ) ≤ (k : ℝ) := by
    have hk0_rat : 1 - αX - αZ - κ ≤ (k0 : ℝ) / (Δ : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < Δ))]
      have hnat : aX + aZ ≤ Δ := by omega
      have hk0_cast : (k0 : ℝ) = (Δ : ℝ) - ((aX + aZ : ℕ) : ℝ) := by
        have : k0 = Δ - (aX + aZ) := by simp [k0]; omega
        rw [this, Nat.cast_sub hnat]
      linarith
    have hξ1 : 0 ≤ 1 - ξ := by dsimp only [ξ, gap]; linarith
    have hcoeff : R ≤ (1 - ξ) * ((k0 : ℝ) / (Δ : ℝ)) :=
      hrate_coeff.trans (mul_le_mul_of_nonneg_left hk0_rat hξ1)
    exact (mul_le_mul_of_nonneg_right hcoeff hN_pos.le).trans hk_rate
  -- Single-sector factor bound: `2^(n*h2(γ) + γ*N) * 2^(m*(j + 1 - Ds)_+) / (2^m - 1)^j ≤ 2^(-N*(min(αs, j/n) - η))`
  have hsingle_exp : ∀ (αs τs : ℝ) (Ds j : ℕ),
      0 < αs → αs < 1 → τs = αs - θ → 0 ≤ τs →
      Ds = Nat.floor (τs * (n : ℝ)) + 1 → j ≤ n →
      (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) *
        ((2 ^ m) ^ (j + 1 - Ds) : ℝ) / (((2 ^ m - 1 : ℕ) : ℝ) ^ j) ≤
      (2 : ℝ) ^ (-(N : ℝ) * (min αs ((j : ℝ) / (n : ℝ)) - η)) := by
    intro αs τs Ds j hα0 hα1 hτeq hτ0 hDs hj_le
    have hsub_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(m : ℤ)) := by
      have : (2 : ℝ) ^ (-(m : ℤ)) < 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
      linarith
    have hden_ge : (2 : ℝ) ^ ((m : ℝ) * (j : ℝ) + (n : ℝ) * (Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2)) ≤
        ((2 ^ m - 1 : ℕ) : ℝ) ^ j := by
      have hcast : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m * (1 - (2 : ℝ) ^ (-(m : ℤ))) := by
        rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
          zpow_neg, zpow_natCast, mul_sub, mul_one, mul_inv_cancel₀ (by positivity)]
      rw [hcast, mul_pow, ← pow_mul, ← Real.rpow_natCast (2 : ℝ)]
      have hpow_le : (1 - (2 : ℝ) ^ (-(m : ℤ))) ^ n ≤ (1 - (2 : ℝ) ^ (-(m : ℤ))) ^ j := by
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by positivity
        exact pow_le_pow_of_le_one hsub_pos.le (by linarith) hj_le
      have hpow_eq : (1 - (2 : ℝ) ^ (-(m : ℤ))) ^ n =
          (2 : ℝ) ^ ((n : ℝ) * (Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : Real.log 2 * ((n : ℝ) * (Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2)) =
            (n : ℝ) * Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) := by field_simp [hlog2.ne']
        rw [this, Real.exp_nat_mul, Real.exp_log hsub_pos]
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← hpow_eq, Nat.cast_mul m j]
      exact mul_le_mul_of_nonneg_left hpow_le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
    have hnum_le : ((2 ^ m) ^ (j + 1 - Ds) : ℝ) ≤
        (2 : ℝ) ^ ((m : ℝ) * ((j : ℝ) - min αs ((j : ℝ) / (n : ℝ)) * (n : ℝ) + θ * (n : ℝ) + 1)) := by
      rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hsub_le_r : ((j + 1 - Ds : ℕ) : ℝ) ≤
          (j : ℝ) - min αs ((j : ℝ) / (n : ℝ)) * (n : ℝ) + θ * (n : ℝ) + 1 := by
        by_cases hle : Ds ≤ j + 1
        · rw [Nat.cast_sub hle, hDs, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
          have hfl_gt : (αs - θ) * (n : ℝ) - 1 < (Nat.floor (τs * (n : ℝ)) : ℝ) := by
            rw [← hτeq]; linarith [Nat.lt_floor_add_one (τs * (n : ℝ))]
          have hmin_le : min αs ((j : ℝ) / (n : ℝ)) * (n : ℝ) ≤ αs * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le
          linarith
        · have h0 : j + 1 - Ds = 0 := by omega
          rw [h0, Nat.cast_zero]
          have hmin_le : min αs ((j : ℝ) / (n : ℝ)) * (n : ℝ) ≤ (j : ℝ) := by
            calc min αs ((j : ℝ) / (n : ℝ)) * (n : ℝ)
                ≤ ((j : ℝ) / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le
              _ = (j : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
          nlinarith
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hsub_le_r hm_pos.le
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ((m : ℝ) * (j : ℝ) + (n : ℝ) * (Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2)) := by
      positivity
    calc (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) * ((2 ^ m) ^ (j + 1 - Ds) : ℝ) /
          (((2 ^ m - 1 : ℕ) : ℝ) ^ j)
        ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) *
            (2 : ℝ) ^ ((m : ℝ) * ((j : ℝ) - min αs ((j : ℝ) / (n : ℝ)) * (n : ℝ) + θ * (n : ℝ) + 1)) /
            (2 : ℝ) ^ ((m : ℝ) * (j : ℝ) + (n : ℝ) * (Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hnum_le (by positivity)) hden_pos hden_ge
      _ = (2 : ℝ) ^ (((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) +
            ((m : ℝ) * ((j : ℝ) - min αs ((j : ℝ) / (n : ℝ)) * (n : ℝ) + θ * (n : ℝ) + 1)) -
            ((m : ℝ) * (j : ℝ) + (n : ℝ) * (Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 : ℝ) ^ (-(N : ℝ) * (min αs ((j : ℝ) / (n : ℝ)) - η)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have h1n : 1 / (n : ℝ) < η / 4 := by
              rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hη] at hn_eta; linarith
            have hm_div : (binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2) / (m : ℝ) < η / 4 := by
              have heq_rpow : (2 : ℝ) ^ (-(m : ℤ)) = (2 : ℝ) ^ (-((b : ℤ) * (Δ : ℤ))) := by
                congr 1; have : m = b * Δ := mul_comm Δ b; rw [this, Nat.cast_mul]
              rw [heq_rpow]; exact hm_eta
            have hsum_le : θ + γ + (binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2) / (m : ℝ) +
                1 / (n : ℝ) ≤ η := by linarith
            have hrew_N : (N : ℝ) = (n : ℝ) * (m : ℝ) := by simp [N]
            have hrew_1 : (n : ℝ) * binaryEntropy γ = (N : ℝ) * (binaryEntropy γ / (m : ℝ)) := by
              rw [hrew_N]; field_simp [hm_pos.ne']
            have hrew_2 : (n : ℝ) * (Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2) =
                (N : ℝ) * ((Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2) / (m : ℝ)) := by
              rw [hrew_N]; field_simp [hm_pos.ne']
            have hrew_3 : (m : ℝ) = (N : ℝ) * (1 / (n : ℝ)) := by
              rw [hrew_N]; field_simp [hn_pos.ne']
            have hLHS : ((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) +
                ((m : ℝ) * ((j : ℝ) - min αs ((j : ℝ) / (n : ℝ)) * (n : ℝ) + θ * (n : ℝ) + 1)) -
                ((m : ℝ) * (j : ℝ) + (n : ℝ) * (Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2)) =
                (N : ℝ) * (-min αs ((j : ℝ) / (n : ℝ)) + (θ + γ +
                  (binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2) / (m : ℝ) + 1 / (n : ℝ))) := by
              rw [hrew_1, hrew_2, hrew_N]; field_simp [hn_pos.ne', hm_pos.ne']; ring
            rw [hLHS]
            have := mul_le_mul_of_nonneg_left (show -min αs ((j : ℝ) / (n : ℝ)) +
                (θ + γ + (binaryEntropy γ - Real.log (1 - (2 : ℝ) ^ (-(m : ℤ))) / Real.log 2) / (m : ℝ) + 1 / (n : ℝ)) ≤
                -(min αs ((j : ℝ) / (n : ℝ)) - η) by linarith) hN_pos.le
            linarith
  -- Ensemble-average paired-collision probability bound (eq:paired-collision)
  set DX := Nat.floor (τX * (n : ℝ)) + 1
  set DZ := Nat.floor (τZ * (n : ℝ)) + 1
  set Gtot := Fintype.card (GL2 m) ^ n
  have hGpos : (0 : ℝ) < (Gtot : ℝ) := by
    have hGLpos : 0 < Fintype.card (GL2 m) := Fintype.card_pos_iff.mpr ⟨1⟩
    exact_mod_cast Nat.pow_pos hGLpos
  have h3n_le : (3 : ℝ) ^ n ≤ (2 : ℝ) ^ ((N : ℝ) * η) := by
    have hlog3_eq : (3 : ℝ) = (2 : ℝ) ^ (Real.log 3 / Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : Real.log 2 * (Real.log 3 / Real.log 2) = Real.log 3 := by field_simp [hlog2.ne']
      rw [this, Real.exp_log (by norm_num)]
    rw [hlog3_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h1 : (n : ℝ) * (Real.log 3 / Real.log 2) = (N : ℝ) * (Real.log 3 / Real.log 2 / (m : ℝ)) := by
      simp only [N, Nat.cast_mul]; field_simp [hm_pos.ne']
    have h2 : Real.log 3 / Real.log 2 / (m : ℝ) < η := by
      have : ((b * Δ : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq_bd
      simpa [this] using hm_log3
    rw [mul_comm (Real.log 3 / Real.log 2) (n : ℝ), h1]
    exact mul_le_mul_of_nonneg_left h2.le hN_pos.le
  -- Outer normalizer and stabilizer subgroups in block form `Fin n → Vec2 m`
  let NX_sub : AddSubgroup (Fin n → Vec2 m) :=
    { carrier := { v | Hz *ᵥ toBlocks.symm v = 0 }
      zero_mem' := by change Hz *ᵥ toBlocks.symm 0 = 0; simp [Matrix.mulVec_zero]
      add_mem' := fun {a b} ha hb => by
        change Hz *ᵥ toBlocks.symm (a + b) = 0
        rw [map_add, Matrix.mulVec_add, ha, hb, add_zero]
      neg_mem' := fun {a} ha => by
        change Hz *ᵥ toBlocks.symm (-a) = 0
        rw [map_neg, Matrix.mulVec_neg, ha, neg_zero] }
  let SX_sub : AddSubgroup (Fin n → Vec2 m) :=
    { carrier := { v | toBlocks.symm v ∈ rowSpace Hx }
      zero_mem' := by change toBlocks.symm 0 ∈ rowSpace Hx; rw [map_zero]; exact Submodule.zero_mem _
      add_mem' := fun {a b} ha hb => by
        change toBlocks.symm (a + b) ∈ rowSpace Hx; rw [map_add]; exact Submodule.add_mem _ ha hb
      neg_mem' := fun {a} ha => by
        change toBlocks.symm (-a) ∈ rowSpace Hx; rw [map_neg]; exact Submodule.neg_mem _ ha }
  let NZ_sub : AddSubgroup (Fin n → Vec2 m) :=
    { carrier := { v | Hx *ᵥ toBlocks.symm v = 0 }
      zero_mem' := by change Hx *ᵥ toBlocks.symm 0 = 0; simp [Matrix.mulVec_zero]
      add_mem' := fun {a b} ha hb => by
        change Hx *ᵥ toBlocks.symm (a + b) = 0
        rw [map_add, Matrix.mulVec_add, ha, hb, add_zero]
      neg_mem' := fun {a} ha => by
        change Hx *ᵥ toBlocks.symm (-a) = 0
        rw [map_neg, Matrix.mulVec_neg, ha, neg_zero] }
  let SZ_sub : AddSubgroup (Fin n → Vec2 m) :=
    { carrier := { v | toBlocks.symm v ∈ rowSpace Hz }
      zero_mem' := by change toBlocks.symm 0 ∈ rowSpace Hz; rw [map_zero]; exact Submodule.zero_mem _
      add_mem' := fun {a b} ha hb => by
        change toBlocks.symm (a + b) ∈ rowSpace Hz; rw [map_add]; exact Submodule.add_mem _ ha hb
      neg_mem' := fun {a} ha => by
        change toBlocks.symm (-a) ∈ rowSpace Hz; rw [map_neg]; exact Submodule.neg_mem _ ha }
  have hshortX_sub : ∀ v ∈ NX_sub, (blockSupport v).card < DX → v ∈ SX_sub := fun v hv hs =>
    hshortX (toBlocks.symm v) hv (by rw [blockSupp_eq_blockSupport_toBlocks, LinearEquiv.apply_symm_apply]; exact hs)
  have hshortZ_sub : ∀ v ∈ NZ_sub, (blockSupport v).card < DZ → v ∈ SZ_sub := fun v hv hs =>
    hshortZ (toBlocks.symm v) hv (by rw [blockSupp_eq_blockSupport_toBlocks, LinearEquiv.apply_symm_apply]; exact hs)
  have hSX_card_le : ((Finset.univ.filter fun v : Fin n → Vec2 m => v ∈ SX_sub ∧ (blockSupport v).card < DX).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) := by
    have hcard : (Finset.univ.filter fun v : Fin n → Vec2 m => v ∈ SX_sub ∧ (blockSupport v).card < DX).card ≤
        (Finset.univ.filter fun u : Fin (n * m) → ZMod 2 => u ∈ rowSpace Hx ∧ (blockSupp u).card < DX).card :=
      Finset.card_le_card_of_injOn (fun v => toBlocks.symm v)
        (fun v hv => by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by
            rw [blockSupp_eq_blockSupport_toBlocks, LinearEquiv.apply_symm_apply]; exact h2⟩)
        (fun _ _ _ _ h => toBlocks.symm.injective h)
    exact (Nat.cast_le.mpr hcard).trans hSX_bd
  have hSZ_card_le : ((Finset.univ.filter fun v : Fin n → Vec2 m => v ∈ SZ_sub ∧ (blockSupport v).card < DZ).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) := by
    have hcard : (Finset.univ.filter fun v : Fin n → Vec2 m => v ∈ SZ_sub ∧ (blockSupport v).card < DZ).card ≤
        (Finset.univ.filter fun u : Fin (n * m) → ZMod 2 => u ∈ rowSpace Hz ∧ (blockSupp u).card < DZ).card :=
      Finset.card_le_card_of_injOn (fun v => toBlocks.symm v)
        (fun v hv => by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by
            rw [blockSupp_eq_blockSupport_toBlocks, LinearEquiv.apply_symm_apply]; exact h2⟩)
        (fun _ _ _ _ h => toBlocks.symm.injective h)
    exact (Nat.cast_le.mpr hcard).trans hSZ_bd
  -- Paired collision probability for `eX ∈ N_X' \ S_X'` and `eZ ∈ N_Z'`
  have hpair_X : ∀ (eX eZ : Fin N → ZMod 2),
      ((Finset.univ.filter fun A : Fin n → GL2 m =>
          let Hx' := mixCols Hx (fun j => (A j).val)
          let Hz' := mixCols Hz (fun j => (A j).invᵀ)
          Hz' *ᵥ eX = 0 ∧ eX ∉ rowSpace Hx' ∧ Hx' *ᵥ eZ = 0).card : ℝ) / (Gtot : ℝ) ≤
      (2 : ℝ) ^ (-(N : ℝ) * (αX + min αZ (((blockSupp eZ).card : ℝ) / (n : ℝ)) - 4 * η)) := by
    intro eX eZ
    let x := toBlocks eX
    let z := toBlocks eZ
    let JX := blockSupport x
    let JZ := blockSupport z
    by_cases hJX : JX.card < DX
    · have hempty : (Finset.univ.filter fun A : Fin n → GL2 m =>
          let Hx' := mixCols Hx (fun j => (A j).val)
          let Hz' := mixCols Hz (fun j => (A j).invᵀ)
          Hz' *ᵥ eX = 0 ∧ eX ∉ rowSpace Hx' ∧ Hx' *ᵥ eZ = 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A _ ⟨hker, hnot, _⟩
        have hker' : Hz *ᵥ blockDiagApply (fun j => (A j).invᵀ) eX = 0 := by
          simpa [mixCols_mulVec] using hker
        have hsupp_eq : (blockSupp (blockDiagApply (fun j => (A j).invᵀ) eX)).card = JX.card := by
          rw [blockSupp_eq_blockSupport_toBlocks]
          congr 1; ext j
          simp only [JX, x, blockSupport, Finset.mem_filter, Finset.mem_univ, true_and, toBlocks_blockDiagApply]
          constructor
          · intro h0 h1; apply h0; rw [h1, Matrix.mulVec_zero]
          · intro h1 h0; apply h1
            have := congrArg ((A j).valᵀ *ᵥ ·) h0
            rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, (A j).inv_val, Matrix.transpose_one,
              Matrix.one_mulVec, Matrix.mulVec_zero] at this
            exact this
        have hmem := hshortX _ hker' (hsupp_eq.symm ▸ hJX)
        exact hnot ((mixCols_rowSpace_iff Hx A eX).mpr hmem)
      rw [hempty, Nat.cast_zero, zero_div]; positivity
    · push Not at hJX
      have hsub_A : (Finset.univ.filter fun A : Fin n → GL2 m =>
          let Hx' := mixCols Hx (fun j => (A j).val)
          let Hz' := mixCols Hz (fun j => (A j).invᵀ)
          Hz' *ᵥ eX = 0 ∧ eX ∉ rowSpace Hx' ∧ Hx' *ᵥ eZ = 0).card ≤
          (Finset.univ.filter fun A : Fin n → GL2 m =>
            mixCols Hz (fun j => (A j).invᵀ) *ᵥ eX = 0 ∧
            mixCols Hx (fun j => (A j).val) *ᵥ eZ = 0).card :=
        Finset.card_le_card fun A hA => by
          obtain ⟨h1, _, h3⟩ := (Finset.mem_filter.mp hA).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h3⟩
      have hp := paired_collision_prob_le hm2 Hx Hz eX eZ
      dsimp only at hp
      have hTX_card := exactSupportNormalizers_card_le NX_sub SX_sub JX DX (Nat.succ_pos _) hshortX_sub
      have hTZ_card := exactSupportNormalizers_card_le NZ_sub SZ_sub JZ DZ (Nat.succ_pos _) hshortZ_sub
      have hpos_dX : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) ^ JX.card := by
        have : 1 ≤ 2 ^ m - 1 := by have := Nat.le_self_pow (by omega : m ≠ 0) 2; omega
        exact_mod_cast Nat.pow_pos this
      have hpos_dZ : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) ^ JZ.card := by
        have : 1 ≤ 2 ^ m - 1 := by have := Nat.le_self_pow (by omega : m ≠ 0) 2; omega
        exact_mod_cast Nat.pow_pos this
      have hcardK : Fintype.card (Vec2 m) = 2 ^ m := by simp [Vec2]
      have hprobX : ((Finset.univ.filter fun v : Fin n → Vec2 m =>
            Hz *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JX).card : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ^ JX.card ≤
          (2 : ℝ) ^ (-(N : ℝ) * (αX - 2 * η)) := by
        have h2 : ((Finset.univ.filter fun v : Fin n → Vec2 m =>
              Hz *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JX).card : ℝ) ≤
            (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) * ((2 ^ m) ^ (JX.card + 1 - DX) : ℝ) := by
          have hT' : ((Finset.univ.filter fun v : Fin n → Vec2 m =>
                Hz *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JX).card : ℝ) ≤
              ((2 ^ m) ^ (JX.card + 1 - DX) : ℝ) *
              ((Finset.univ.filter fun v : Fin n → Vec2 m => v ∈ SX_sub ∧ (blockSupport v).card < DX).card : ℝ) := by
            have heq_c : (Finset.univ.filter fun v : Fin n → Vec2 m =>
                Hz *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JX).card =
                (Finset.univ.filter fun v : Fin n → Vec2 m => v ∈ NX_sub ∧ blockSupport v = JX).card :=
              Finset.card_bij (fun v _ => v) (fun v hv => by simpa [NX_sub] using hv)
                (fun _ _ _ _ h => h) (fun v hv => ⟨v, by simpa [NX_sub] using hv, rfl⟩)
            have hnat := hTX_card
            rw [hcardK, ← heq_c] at hnat
            exact_mod_cast hnat
          calc _ ≤ _ := hT'
            _ ≤ ((2 ^ m) ^ (JX.card + 1 - DX) : ℝ) * (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) :=
                mul_le_mul_of_nonneg_left hSX_card_le (by positivity)
            _ = _ := mul_comm _ _
        have h3 := hsingle_exp αX τX DX JX.card hαX_pos hαX1 rfl hτX0 rfl (Finset.card_le_univ JX |>.trans_eq (by simp))
        have hmin_ge : αX - θ ≤ min αX ((JX.card : ℝ) / (n : ℝ)) := by
          apply le_min (by linarith)
          have hfloor : τX * (n : ℝ) < (DX : ℝ) := by
            dsimp only [DX]; push_cast; linarith [Nat.lt_floor_add_one (τX * (n : ℝ))]
          rw [le_div_iff₀ hn_pos]
          have hJX_r : (DX : ℝ) ≤ (JX.card : ℝ) := by exact_mod_cast hJX
          dsimp only [τX] at hfloor; linarith
        have h4 : (2 : ℝ) ^ (-(N : ℝ) * (min αX ((JX.card : ℝ) / (n : ℝ)) - η)) ≤
            (2 : ℝ) ^ (-(N : ℝ) * (αX - 2 * η)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          exact mul_le_mul_of_nonpos_left (by linarith [hθ_le_eta, hmin_ge]) (neg_nonpos.mpr hN_pos.le)
        exact (div_le_div_of_nonneg_right h2 hpos_dX.le).trans (h3.trans h4)
      have hprobZ : ((Finset.univ.filter fun v : Fin n → Vec2 m =>
            Hx *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JZ).card : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ^ JZ.card ≤
          (2 : ℝ) ^ (-(N : ℝ) * (min αZ ((JZ.card : ℝ) / (n : ℝ)) - η)) := by
        have h2 : ((Finset.univ.filter fun v : Fin n → Vec2 m =>
              Hx *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JZ).card : ℝ) ≤
            (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) * ((2 ^ m) ^ (JZ.card + 1 - DZ) : ℝ) := by
          have hT' : ((Finset.univ.filter fun v : Fin n → Vec2 m =>
                Hx *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JZ).card : ℝ) ≤
              ((2 ^ m) ^ (JZ.card + 1 - DZ) : ℝ) *
              ((Finset.univ.filter fun v : Fin n → Vec2 m => v ∈ SZ_sub ∧ (blockSupport v).card < DZ).card : ℝ) := by
            have heq_c : (Finset.univ.filter fun v : Fin n → Vec2 m =>
                Hx *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JZ).card =
                (Finset.univ.filter fun v : Fin n → Vec2 m => v ∈ NZ_sub ∧ blockSupport v = JZ).card :=
              Finset.card_bij (fun v _ => v) (fun v hv => by simpa [NZ_sub] using hv)
                (fun _ _ _ _ h => h) (fun v hv => ⟨v, by simpa [NZ_sub] using hv, rfl⟩)
            have hnat := hTZ_card
            rw [hcardK, ← heq_c] at hnat
            exact_mod_cast hnat
          calc _ ≤ _ := hT'
            _ ≤ ((2 ^ m) ^ (JZ.card + 1 - DZ) : ℝ) * (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) :=
                mul_le_mul_of_nonneg_left hSZ_card_le (by positivity)
            _ = _ := mul_comm _ _
        have h3 := hsingle_exp αZ τZ DZ JZ.card hαZ_pos hαZ1 rfl hτZ0 rfl (Finset.card_le_univ JZ |>.trans_eq (by simp))
        exact (div_le_div_of_nonneg_right h2 hpos_dZ.le).trans h3
      have hJZ_eq : JZ.card = (blockSupp eZ).card := by
        dsimp only [JZ, z]; rw [blockSupp_eq_blockSupport_toBlocks]
      calc _ ≤ ((Finset.univ.filter fun A : Fin n → GL2 m =>
              mixCols Hz (fun j => (A j).invᵀ) *ᵥ eX = 0 ∧
              mixCols Hx (fun j => (A j).val) *ᵥ eZ = 0).card : ℝ) / (Gtot : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub_A) hGpos.le
        _ ≤ (3 : ℝ) ^ n *
              (((Finset.univ.filter fun v : Fin n → Vec2 m =>
                Hz *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JX).card : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ^ JX.card) *
              (((Finset.univ.filter fun v : Fin n → Vec2 m =>
                Hx *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JZ).card : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ^ JZ.card) := hp
        _ ≤ (2 : ℝ) ^ ((N : ℝ) * η) *
              (2 : ℝ) ^ (-(N : ℝ) * (αX - 2 * η)) *
              (2 : ℝ) ^ (-(N : ℝ) * (min αZ ((JZ.card : ℝ) / (n : ℝ)) - η)) :=
              mul_le_mul (mul_le_mul h3n_le hprobX (by positivity) (by positivity))
                hprobZ (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (-(N : ℝ) * (αX + min αZ (((blockSupp eZ).card : ℝ) / (n : ℝ)) - 4 * η)) := by
              rw [hJZ_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                  ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
  -- Symmetric paired collision probability for `eX ∈ N_X'` and `eZ ∈ N_Z' \ S_Z'`
  have hpair_Z : ∀ (eX eZ : Fin N → ZMod 2),
      ((Finset.univ.filter fun A : Fin n → GL2 m =>
          let Hx' := mixCols Hx (fun j => (A j).val)
          let Hz' := mixCols Hz (fun j => (A j).invᵀ)
          Hz' *ᵥ eX = 0 ∧ Hx' *ᵥ eZ = 0 ∧ eZ ∉ rowSpace Hz').card : ℝ) / (Gtot : ℝ) ≤
      (2 : ℝ) ^ (-(N : ℝ) * (min αX (((blockSupp eX).card : ℝ) / (n : ℝ)) + αZ - 4 * η)) := by
    intro eX eZ
    let x := toBlocks eX
    let z := toBlocks eZ
    let JX := blockSupport x
    let JZ := blockSupport z
    by_cases hJZ : JZ.card < DZ
    · have hempty : (Finset.univ.filter fun A : Fin n → GL2 m =>
          let Hx' := mixCols Hx (fun j => (A j).val)
          let Hz' := mixCols Hz (fun j => (A j).invᵀ)
          Hz' *ᵥ eX = 0 ∧ Hx' *ᵥ eZ = 0 ∧ eZ ∉ rowSpace Hz').card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A _ ⟨_, hker, hnot⟩
        have hker' : Hx *ᵥ blockDiagApply (fun j => (A j).val) eZ = 0 := by
          simpa [mixCols_mulVec] using hker
        have hsupp_eq : (blockSupp (blockDiagApply (fun j => (A j).val) eZ)).card = JZ.card := by
          rw [blockSupp_eq_blockSupport_toBlocks]
          congr 1; ext j
          simp only [JZ, z, blockSupport, Finset.mem_filter, Finset.mem_univ, true_and, toBlocks_blockDiagApply]
          constructor
          · intro h0 h1; apply h0; rw [h1, Matrix.mulVec_zero]
          · intro h1 h0; apply h1
            have := congrArg ((A j).inv *ᵥ ·) h0
            rw [Matrix.mulVec_mulVec, (A j).inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at this
            exact this
        have hmem := hshortZ _ hker' (hsupp_eq.symm ▸ hJZ)
        let B : Fin n → GL2 m := fun j =>
          ⟨(A j).invᵀ, (A j).valᵀ,
            by rw [← Matrix.transpose_mul, (A j).val_inv, Matrix.transpose_one],
            by rw [← Matrix.transpose_mul, (A j).inv_val, Matrix.transpose_one]⟩
        have hmem' : blockDiagApply (fun j => (B j).invᵀ) eZ ∈ rowSpace Hz := by
          simpa [B, Matrix.transpose_transpose] using hmem
        exact hnot ((mixCols_rowSpace_iff Hz B eZ).mpr hmem')
      rw [hempty, Nat.cast_zero, zero_div]; positivity
    · push Not at hJZ
      have hsub_A : (Finset.univ.filter fun A : Fin n → GL2 m =>
          let Hx' := mixCols Hx (fun j => (A j).val)
          let Hz' := mixCols Hz (fun j => (A j).invᵀ)
          Hz' *ᵥ eX = 0 ∧ Hx' *ᵥ eZ = 0 ∧ eZ ∉ rowSpace Hz').card ≤
          (Finset.univ.filter fun A : Fin n → GL2 m =>
            mixCols Hz (fun j => (A j).invᵀ) *ᵥ eX = 0 ∧
            mixCols Hx (fun j => (A j).val) *ᵥ eZ = 0).card :=
        Finset.card_le_card fun A hA => by
          obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hA).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
      have hp := paired_collision_prob_le hm2 Hx Hz eX eZ
      dsimp only at hp
      have hTX_card := exactSupportNormalizers_card_le NX_sub SX_sub JX DX (Nat.succ_pos _) hshortX_sub
      have hTZ_card := exactSupportNormalizers_card_le NZ_sub SZ_sub JZ DZ (Nat.succ_pos _) hshortZ_sub
      have hpos_dX : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) ^ JX.card := by
        have : 1 ≤ 2 ^ m - 1 := by have := Nat.le_self_pow (by omega : m ≠ 0) 2; omega
        exact_mod_cast Nat.pow_pos this
      have hpos_dZ : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) ^ JZ.card := by
        have : 1 ≤ 2 ^ m - 1 := by have := Nat.le_self_pow (by omega : m ≠ 0) 2; omega
        exact_mod_cast Nat.pow_pos this
      have hcardK : Fintype.card (Vec2 m) = 2 ^ m := by simp [Vec2]
      have hprobX : ((Finset.univ.filter fun v : Fin n → Vec2 m =>
            Hz *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JX).card : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ^ JX.card ≤
          (2 : ℝ) ^ (-(N : ℝ) * (min αX ((JX.card : ℝ) / (n : ℝ)) - η)) := by
        have h2 : ((Finset.univ.filter fun v : Fin n → Vec2 m =>
              Hz *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JX).card : ℝ) ≤
            (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) * ((2 ^ m) ^ (JX.card + 1 - DX) : ℝ) := by
          have hT' : ((Finset.univ.filter fun v : Fin n → Vec2 m =>
                Hz *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JX).card : ℝ) ≤
              ((2 ^ m) ^ (JX.card + 1 - DX) : ℝ) *
              ((Finset.univ.filter fun v : Fin n → Vec2 m => v ∈ SX_sub ∧ (blockSupport v).card < DX).card : ℝ) := by
            have heq_c : (Finset.univ.filter fun v : Fin n → Vec2 m =>
                Hz *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JX).card =
                (Finset.univ.filter fun v : Fin n → Vec2 m => v ∈ NX_sub ∧ blockSupport v = JX).card :=
              Finset.card_bij (fun v _ => v) (fun v hv => by simpa [NX_sub] using hv)
                (fun _ _ _ _ h => h) (fun v hv => ⟨v, by simpa [NX_sub] using hv, rfl⟩)
            have hnat := hTX_card
            rw [hcardK, ← heq_c] at hnat
            exact_mod_cast hnat
          calc _ ≤ _ := hT'
            _ ≤ ((2 ^ m) ^ (JX.card + 1 - DX) : ℝ) * (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) :=
                mul_le_mul_of_nonneg_left hSX_card_le (by positivity)
            _ = _ := mul_comm _ _
        have h3 := hsingle_exp αX τX DX JX.card hαX_pos hαX1 rfl hτX0 rfl (Finset.card_le_univ JX |>.trans_eq (by simp))
        exact (div_le_div_of_nonneg_right h2 hpos_dX.le).trans h3
      have hprobZ : ((Finset.univ.filter fun v : Fin n → Vec2 m =>
            Hx *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JZ).card : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ^ JZ.card ≤
          (2 : ℝ) ^ (-(N : ℝ) * (αZ - 2 * η)) := by
        have h2 : ((Finset.univ.filter fun v : Fin n → Vec2 m =>
              Hx *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JZ).card : ℝ) ≤
            (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) * ((2 ^ m) ^ (JZ.card + 1 - DZ) : ℝ) := by
          have hT' : ((Finset.univ.filter fun v : Fin n → Vec2 m =>
                Hx *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JZ).card : ℝ) ≤
              ((2 ^ m) ^ (JZ.card + 1 - DZ) : ℝ) *
              ((Finset.univ.filter fun v : Fin n → Vec2 m => v ∈ SZ_sub ∧ (blockSupport v).card < DZ).card : ℝ) := by
            have heq_c : (Finset.univ.filter fun v : Fin n → Vec2 m =>
                Hx *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JZ).card =
                (Finset.univ.filter fun v : Fin n → Vec2 m => v ∈ NZ_sub ∧ blockSupport v = JZ).card :=
              Finset.card_bij (fun v _ => v) (fun v hv => by simpa [NZ_sub] using hv)
                (fun _ _ _ _ h => h) (fun v hv => ⟨v, by simpa [NZ_sub] using hv, rfl⟩)
            have hnat := hTZ_card
            rw [hcardK, ← heq_c] at hnat
            exact_mod_cast hnat
          calc _ ≤ _ := hT'
            _ ≤ ((2 ^ m) ^ (JZ.card + 1 - DZ) : ℝ) * (2 : ℝ) ^ ((n : ℝ) * binaryEntropy γ + γ * (N : ℝ)) :=
                mul_le_mul_of_nonneg_left hSZ_card_le (by positivity)
            _ = _ := mul_comm _ _
        have h3 := hsingle_exp αZ τZ DZ JZ.card hαZ_pos hαZ1 rfl hτZ0 rfl (Finset.card_le_univ JZ |>.trans_eq (by simp))
        have hmin_ge : αZ - θ ≤ min αZ ((JZ.card : ℝ) / (n : ℝ)) := by
          apply le_min (by linarith)
          have hfloor : τZ * (n : ℝ) < (DZ : ℝ) := by
            dsimp only [DZ]; push_cast; linarith [Nat.lt_floor_add_one (τZ * (n : ℝ))]
          rw [le_div_iff₀ hn_pos]
          have hJZ_r : (DZ : ℝ) ≤ (JZ.card : ℝ) := by exact_mod_cast hJZ
          dsimp only [τZ] at hfloor; linarith
        have h4 : (2 : ℝ) ^ (-(N : ℝ) * (min αZ ((JZ.card : ℝ) / (n : ℝ)) - η)) ≤
            (2 : ℝ) ^ (-(N : ℝ) * (αZ - 2 * η)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          exact mul_le_mul_of_nonpos_left (by linarith [hθ_le_eta, hmin_ge]) (neg_nonpos.mpr hN_pos.le)
        exact (div_le_div_of_nonneg_right h2 hpos_dZ.le).trans (h3.trans h4)
      have hJX_eq : JX.card = (blockSupp eX).card := by
        dsimp only [JX, x]; rw [blockSupp_eq_blockSupport_toBlocks]
      calc _ ≤ ((Finset.univ.filter fun A : Fin n → GL2 m =>
              mixCols Hz (fun j => (A j).invᵀ) *ᵥ eX = 0 ∧
              mixCols Hx (fun j => (A j).val) *ᵥ eZ = 0).card : ℝ) / (Gtot : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub_A) hGpos.le
        _ ≤ (3 : ℝ) ^ n *
              (((Finset.univ.filter fun v : Fin n → Vec2 m =>
                Hz *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JX).card : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ^ JX.card) *
              (((Finset.univ.filter fun v : Fin n → Vec2 m =>
                Hx *ᵥ toBlocks.symm v = 0 ∧ blockSupport v = JZ).card : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ^ JZ.card) := hp
        _ ≤ (2 : ℝ) ^ ((N : ℝ) * η) *
              (2 : ℝ) ^ (-(N : ℝ) * (min αX ((JX.card : ℝ) / (n : ℝ)) - η)) *
              (2 : ℝ) ^ (-(N : ℝ) * (αZ - 2 * η)) :=
              mul_le_mul (mul_le_mul h3n_le hprobX (by positivity) (by positivity))
                hprobZ (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (-(N : ℝ) * (min αX (((blockSupp eX).card : ℝ) / (n : ℝ)) + αZ - 4 * η)) := by
              rw [hJX_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                  ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
  -- Helper: count of `v : Fin N → ZMod 2` with `blockSupp (u + v) = J` is at most `(2 ^ m) ^ J.card`
  have hcard_blockSupp_eq : ∀ (u : Fin N → ZMod 2) (J : Finset (Fin n)),
      (Finset.univ.filter fun v : Fin N → ZMod 2 => blockSupp (fun i => u i + v i) = J).card ≤
        (2 ^ m) ^ J.card := by
    intro u J
    let f : (Fin N → ZMod 2) → (J → Vec2 m) := fun v j => toBlocks (fun i => u i + v i) j.1
    have hinj : Set.InjOn f ↑(Finset.univ.filter fun v : Fin N → ZMod 2 => blockSupp (fun i => u i + v i) = J) := by
      intro v1 hv1 v2 hv2 hfeq
      have hJ1 : blockSupp (fun i => u i + v1 i) = J := (Finset.mem_filter.mp hv1).2
      have hJ2 : blockSupp (fun i => u i + v2 i) = J := (Finset.mem_filter.mp hv2).2
      have hdiff_eq : (fun i => u i + v1 i) = (fun i => u i + v2 i) := by
        apply toBlocks.injective
        funext j
        by_cases hj : j ∈ J
        · exact congrFun hfeq ⟨j, hj⟩
        · have h1 : toBlocks (fun i => u i + v1 i) j = 0 := by
            by_contra hne
            have : j ∈ blockSupport (toBlocks (fun i => u i + v1 i)) := by simp [blockSupport, hne]
            rw [← blockSupp_eq_blockSupport_toBlocks, hJ1] at this
            exact hj this
          have h2 : toBlocks (fun i => u i + v2 i) j = 0 := by
            by_contra hne
            have : j ∈ blockSupport (toBlocks (fun i => u i + v2 i)) := by simp [blockSupport, hne]
            rw [← blockSupp_eq_blockSupport_toBlocks, hJ2] at this
            exact hj this
          rw [h1, h2]
      funext i
      have hi := congrFun hdiff_eq i
      exact add_left_cancel hi
    have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    have hcard_rhs : (Finset.univ : Finset (J → Vec2 m)).card = (2 ^ m) ^ J.card := by
      simp [Vec2, Fintype.card_pi, Fintype.card_coe]
    exact hle.trans_eq hcard_rhs
  have h2n_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((N : ℝ) * η) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 3) n).trans h3n_le
  -- Per-`ω` union bound for `badX` and `badZ`
  have hsum_badX : ∀ ω ∈ T,
      ∑ ω' ∈ T,
        ((Finset.univ.filter fun A : Fin n → GL2 m =>
            let Hx' := mixCols Hx (fun j => (A j).val)
            let Hz' := mixCols Hz (fun j => (A j).invᵀ)
            let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
            let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
            Hz' *ᵥ eX = 0 ∧ eX ∉ rowSpace Hx' ∧ Hx' *ᵥ eZ = 0).card : ℝ) / (Gtot : ℝ) ≤
      2 * (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6)) := by
    intro ω _
    let Tlarge := T.filter fun ω' => αZ * (n : ℝ) ≤ ((blockSupp (fun i => (ω i).2 + (ω' i).2)).card : ℝ)
    let Tsmall := T.filter fun ω' => ¬ (αZ * (n : ℝ) ≤ ((blockSupp (fun i => (ω i).2 + (ω' i).2)).card : ℝ))
    have hsplit : ∑ ω' ∈ T,
        ((Finset.univ.filter fun A : Fin n → GL2 m =>
            let Hx' := mixCols Hx (fun j => (A j).val)
            let Hz' := mixCols Hz (fun j => (A j).invᵀ)
            let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
            let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
            Hz' *ᵥ eX = 0 ∧ eX ∉ rowSpace Hx' ∧ Hx' *ᵥ eZ = 0).card : ℝ) / (Gtot : ℝ) =
        (∑ ω' ∈ Tlarge, _) + (∑ ω' ∈ Tsmall, _) :=
      (Finset.sum_filter_add_sum_filter_not T _ _).symm
    rw [hsplit]
    have hlarge : ∑ ω' ∈ Tlarge,
        ((Finset.univ.filter fun A : Fin n → GL2 m =>
            let Hx' := mixCols Hx (fun j => (A j).val)
            let Hz' := mixCols Hz (fun j => (A j).invᵀ)
            let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
            let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
            Hz' *ᵥ eX = 0 ∧ eX ∉ rowSpace Hx' ∧ Hx' *ᵥ eZ = 0).card : ℝ) / (Gtot : ℝ) ≤
        (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6)) := by
      have hterm : ∀ ω' ∈ Tlarge,
          ((Finset.univ.filter fun A : Fin n → GL2 m =>
              let Hx' := mixCols Hx (fun j => (A j).val)
              let Hz' := mixCols Hz (fun j => (A j).invᵀ)
              let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
              let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
              Hz' *ᵥ eX = 0 ∧ eX ∉ rowSpace Hx' ∧ Hx' *ᵥ eZ = 0).card : ℝ) / (Gtot : ℝ) ≤
          (2 : ℝ) ^ (-(N : ℝ) * (αX + αZ - 4 * η)) := fun ω' hω' => by
        have hge : αZ ≤ ((blockSupp (fun i => (ω i).2 + (ω' i).2)).card : ℝ) / (n : ℝ) :=
          (le_div_iff₀ hn_pos).mpr (Finset.mem_filter.mp hω').2
        have hp := hpair_X (fun i => (ω i).1 + (ω' i).1) (fun i => (ω i).2 + (ω' i).2)
        rwa [min_eq_left hge] at hp
      calc _ ≤ ∑ _ω' ∈ Tlarge, (2 : ℝ) ^ (-(N : ℝ) * (αX + αZ - 4 * η)) := Finset.sum_le_sum hterm
        _ = (Tlarge.card : ℝ) * (2 : ℝ) ^ (-(N : ℝ) * (αX + αZ - 4 * η)) := by simp
        _ ≤ (T.card : ℝ) * (2 : ℝ) ^ (-(N : ℝ) * (αX + αZ - 4 * η)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (by positivity)
        _ ≤ (2 : ℝ) ^ ((N : ℝ) * (HXZ + u)) * (2 : ℝ) ^ (-(N : ℝ) * (αX + αZ - 4 * η)) :=
            mul_le_mul_of_nonneg_right hT_card (by positivity)
        _ = (2 : ℝ) ^ (-(N : ℝ) * ((αX + αZ - HXZ) - 4 * η - u)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hζ1 : ζ ≤ αX + αZ - HXZ := min_le_right _ _
            exact mul_le_mul_of_nonpos_left (by dsimp only [η, u]; linarith) (neg_nonpos.mpr hN_pos.le)
    have hsmall : ∑ ω' ∈ Tsmall,
        ((Finset.univ.filter fun A : Fin n → GL2 m =>
            let Hx' := mixCols Hx (fun j => (A j).val)
            let Hz' := mixCols Hz (fun j => (A j).invᵀ)
            let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
            let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
            Hz' *ᵥ eX = 0 ∧ eX ∉ rowSpace Hx' ∧ Hx' *ᵥ eZ = 0).card : ℝ) / (Gtot : ℝ) ≤
        (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6)) := by
      let Jsmall := (Finset.univ : Finset (Finset (Fin n))).filter fun J => (J.card : ℝ) < αZ * (n : ℝ)
      have hgroup : ∑ ω' ∈ Tsmall,
          ((Finset.univ.filter fun A : Fin n → GL2 m =>
              let Hx' := mixCols Hx (fun j => (A j).val)
              let Hz' := mixCols Hz (fun j => (A j).invᵀ)
              let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
              let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
              Hz' *ᵥ eX = 0 ∧ eX ∉ rowSpace Hx' ∧ Hx' *ᵥ eZ = 0).card : ℝ) / (Gtot : ℝ) =
          ∑ J ∈ Jsmall, ∑ ω' ∈ Tsmall.filter (fun ω' => blockSupp (fun i => (ω i).2 + (ω' i).2) = J),
            ((Finset.univ.filter fun A : Fin n → GL2 m =>
                let Hx' := mixCols Hx (fun j => (A j).val)
                let Hz' := mixCols Hz (fun j => (A j).invᵀ)
                let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
                let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
                Hz' *ᵥ eX = 0 ∧ eX ∉ rowSpace Hx' ∧ Hx' *ᵥ eZ = 0).card : ℝ) / (Gtot : ℝ) := by
        rw [Finset.sum_fiberwise_of_maps_to]
        intro ω' hω'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge (Finset.mem_filter.mp hω').2⟩
      rw [hgroup]
      have hJterm : ∀ J ∈ Jsmall,
          ∑ ω' ∈ Tsmall.filter (fun ω' => blockSupp (fun i => (ω i).2 + (ω' i).2) = J),
            ((Finset.univ.filter fun A : Fin n → GL2 m =>
                let Hx' := mixCols Hx (fun j => (A j).val)
                let Hz' := mixCols Hz (fun j => (A j).invᵀ)
                let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
                let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
                Hz' *ᵥ eX = 0 ∧ eX ∉ rowSpace Hx' ∧ Hx' *ᵥ eZ = 0).card : ℝ) / (Gtot : ℝ) ≤
          (2 : ℝ) ^ (-(N : ℝ) * (αX - HXgZ - 4 * η - u)) := fun J hJ => by
        have hJlt : (J.card : ℝ) / (n : ℝ) < αZ := (div_lt_iff₀ hn_pos).mpr (Finset.mem_filter.mp hJ).2
        have hcard_fiber : ((Tsmall.filter fun ω' => blockSupp (fun i => (ω i).2 + (ω' i).2) = J).card : ℝ) ≤
            ((2 ^ m) ^ J.card : ℝ) * (2 : ℝ) ^ ((N : ℝ) * (HXgZ + u)) := by
          let ZJ := Finset.univ.filter fun z0 : Fin N → ZMod 2 => blockSupp (fun i => (ω i).2 + z0 i) = J
          have hfib : (Tsmall.filter fun ω' => blockSupp (fun i => (ω i).2 + (ω' i).2) = J).card =
              ∑ z0 ∈ ZJ, ((Tsmall.filter fun ω' => blockSupp (fun i => (ω i).2 + (ω' i).2) = J).filter
                fun ω' => (fun i => (ω' i).2) = z0).card :=
            Finset.card_eq_sum_card_fiberwise
              (f := fun ω' : Fin N → Sym => fun i => (ω' i).2) (t := ZJ)
              (fun ω' hω' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω').2⟩)
          rw [hfib, Nat.cast_sum]
          calc ∑ z0 ∈ ZJ, (((Tsmall.filter fun ω' => blockSupp (fun i => (ω i).2 + (ω' i).2) = J).filter
                  fun ω' => (fun i => (ω' i).2) = z0).card : ℝ)
              ≤ ∑ _z0 ∈ ZJ, (2 : ℝ) ^ ((N : ℝ) * (HXgZ + u)) := by
                  refine Finset.sum_le_sum fun z0 _ => ?_
                  have hsub : ((Tsmall.filter fun ω' => blockSupp (fun i => (ω i).2 + (ω' i).2) = J).filter
                      fun ω' => (fun i => (ω' i).2) = z0) ⊆ T.filter (fun ω' => (fun i => (ω' i).2) = z0) := by
                    intro ω' hω'
                    have h1 := (Finset.mem_filter.mp hω').1
                    have h2 := (Finset.mem_filter.mp hω').2
                    have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
                    exact Finset.mem_filter.mpr ⟨h3, h2⟩
                  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hT_condX z0)
            _ = (ZJ.card : ℝ) * (2 : ℝ) ^ ((N : ℝ) * (HXgZ + u)) := by simp
            _ ≤ ((2 ^ m) ^ J.card : ℝ) * (2 : ℝ) ^ ((N : ℝ) * (HXgZ + u)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_blockSupp_eq (fun i => (ω i).2) J) (by positivity)
        have hterm : ∀ ω' ∈ Tsmall.filter (fun ω' => blockSupp (fun i => (ω i).2 + (ω' i).2) = J),
            ((Finset.univ.filter fun A : Fin n → GL2 m =>
                let Hx' := mixCols Hx (fun j => (A j).val)
                let Hz' := mixCols Hz (fun j => (A j).invᵀ)
                let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
                let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
                Hz' *ᵥ eX = 0 ∧ eX ∉ rowSpace Hx' ∧ Hx' *ᵥ eZ = 0).card : ℝ) / (Gtot : ℝ) ≤
            (2 : ℝ) ^ (-(N : ℝ) * (αX + (J.card : ℝ) / (n : ℝ) - 4 * η)) := fun ω' hω' => by
          have heq := (Finset.mem_filter.mp hω').2
          have hp := hpair_X (fun i => (ω i).1 + (ω' i).1) (fun i => (ω i).2 + (ω' i).2)
          rw [heq, min_eq_right hJlt.le] at hp; exact hp
        have hpow_eq : ((2 ^ m) ^ J.card : ℝ) = (2 : ℝ) ^ ((N : ℝ) * ((J.card : ℝ) / (n : ℝ))) := by
          rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ), Nat.cast_mul]
          congr 1; simp only [N, Nat.cast_mul]; field_simp [hn_pos.ne']
        calc _ ≤ ∑ _ω' ∈ Tsmall.filter (fun ω' => blockSupp (fun i => (ω i).2 + (ω' i).2) = J),
                (2 : ℝ) ^ (-(N : ℝ) * (αX + (J.card : ℝ) / (n : ℝ) - 4 * η)) := Finset.sum_le_sum hterm
          _ = ((Tsmall.filter (fun ω' => blockSupp (fun i => (ω i).2 + (ω' i).2) = J)).card : ℝ) *
                (2 : ℝ) ^ (-(N : ℝ) * (αX + (J.card : ℝ) / (n : ℝ) - 4 * η)) := by simp
          _ ≤ (((2 ^ m) ^ J.card : ℝ) * (2 : ℝ) ^ ((N : ℝ) * (HXgZ + u))) *
                (2 : ℝ) ^ (-(N : ℝ) * (αX + (J.card : ℝ) / (n : ℝ) - 4 * η)) :=
                mul_le_mul_of_nonneg_right hcard_fiber (by positivity)
          _ = (2 : ℝ) ^ (-(N : ℝ) * (αX - HXgZ - 4 * η - u)) := by
                rw [hpow_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 1; ring
      have hJcard : (Jsmall.card : ℝ) ≤ (2 : ℝ) ^ n := by
        have hle : Jsmall.card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have huniv : (Finset.univ : Finset (Finset (Fin n))).card = 2 ^ n := by simp
        exact_mod_cast hle.trans_eq huniv
      calc _ ≤ ∑ _J ∈ Jsmall, (2 : ℝ) ^ (-(N : ℝ) * (αX - HXgZ - 4 * η - u)) := Finset.sum_le_sum hJterm
        _ = (Jsmall.card : ℝ) * (2 : ℝ) ^ (-(N : ℝ) * (αX - HXgZ - 4 * η - u)) := by simp
        _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (-(N : ℝ) * (αX - HXgZ - 4 * η - u)) :=
            mul_le_mul_of_nonneg_right hJcard (by positivity)
        _ ≤ (2 : ℝ) ^ ((N : ℝ) * η) * (2 : ℝ) ^ (-(N : ℝ) * (αX - HXgZ - 4 * η - u)) :=
            mul_le_mul_of_nonneg_right h2n_le (by positivity)
        _ = (2 : ℝ) ^ (-(N : ℝ) * ((αX - HXgZ) - 5 * η - u)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hζ1 : ζ ≤ αX - HXgZ := (min_le_left _ _).trans (min_le_left _ _)
            exact mul_le_mul_of_nonpos_left (by dsimp only [η, u]; linarith) (neg_nonpos.mpr hN_pos.le)
    linarith
  have hsum_badZ : ∀ ω ∈ T,
      ∑ ω' ∈ T,
        ((Finset.univ.filter fun A : Fin n → GL2 m =>
            let Hx' := mixCols Hx (fun j => (A j).val)
            let Hz' := mixCols Hz (fun j => (A j).invᵀ)
            let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
            let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
            Hz' *ᵥ eX = 0 ∧ Hx' *ᵥ eZ = 0 ∧ eZ ∉ rowSpace Hz').card : ℝ) / (Gtot : ℝ) ≤
      2 * (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6)) := by
    intro ω _
    let Tlarge := T.filter fun ω' => αX * (n : ℝ) ≤ ((blockSupp (fun i => (ω i).1 + (ω' i).1)).card : ℝ)
    let Tsmall := T.filter fun ω' => ¬ (αX * (n : ℝ) ≤ ((blockSupp (fun i => (ω i).1 + (ω' i).1)).card : ℝ))
    have hsplit : ∑ ω' ∈ T,
        ((Finset.univ.filter fun A : Fin n → GL2 m =>
            let Hx' := mixCols Hx (fun j => (A j).val)
            let Hz' := mixCols Hz (fun j => (A j).invᵀ)
            let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
            let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
            Hz' *ᵥ eX = 0 ∧ Hx' *ᵥ eZ = 0 ∧ eZ ∉ rowSpace Hz').card : ℝ) / (Gtot : ℝ) =
        (∑ ω' ∈ Tlarge, _) + (∑ ω' ∈ Tsmall, _) :=
      (Finset.sum_filter_add_sum_filter_not T _ _).symm
    rw [hsplit]
    have hlarge : ∑ ω' ∈ Tlarge,
        ((Finset.univ.filter fun A : Fin n → GL2 m =>
            let Hx' := mixCols Hx (fun j => (A j).val)
            let Hz' := mixCols Hz (fun j => (A j).invᵀ)
            let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
            let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
            Hz' *ᵥ eX = 0 ∧ Hx' *ᵥ eZ = 0 ∧ eZ ∉ rowSpace Hz').card : ℝ) / (Gtot : ℝ) ≤
        (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6)) := by
      have hterm : ∀ ω' ∈ Tlarge,
          ((Finset.univ.filter fun A : Fin n → GL2 m =>
              let Hx' := mixCols Hx (fun j => (A j).val)
              let Hz' := mixCols Hz (fun j => (A j).invᵀ)
              let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
              let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
              Hz' *ᵥ eX = 0 ∧ Hx' *ᵥ eZ = 0 ∧ eZ ∉ rowSpace Hz').card : ℝ) / (Gtot : ℝ) ≤
          (2 : ℝ) ^ (-(N : ℝ) * (αX + αZ - 4 * η)) := fun ω' hω' => by
        have hge : αX ≤ ((blockSupp (fun i => (ω i).1 + (ω' i).1)).card : ℝ) / (n : ℝ) :=
          (le_div_iff₀ hn_pos).mpr (Finset.mem_filter.mp hω').2
        have hp := hpair_Z (fun i => (ω i).1 + (ω' i).1) (fun i => (ω i).2 + (ω' i).2)
        rwa [min_eq_left hge] at hp
      calc _ ≤ ∑ _ω' ∈ Tlarge, (2 : ℝ) ^ (-(N : ℝ) * (αX + αZ - 4 * η)) := Finset.sum_le_sum hterm
        _ = (Tlarge.card : ℝ) * (2 : ℝ) ^ (-(N : ℝ) * (αX + αZ - 4 * η)) := by simp
        _ ≤ (T.card : ℝ) * (2 : ℝ) ^ (-(N : ℝ) * (αX + αZ - 4 * η)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (by positivity)
        _ ≤ (2 : ℝ) ^ ((N : ℝ) * (HXZ + u)) * (2 : ℝ) ^ (-(N : ℝ) * (αX + αZ - 4 * η)) :=
            mul_le_mul_of_nonneg_right hT_card (by positivity)
        _ = (2 : ℝ) ^ (-(N : ℝ) * ((αX + αZ - HXZ) - 4 * η - u)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hζ1 : ζ ≤ αX + αZ - HXZ := min_le_right _ _
            exact mul_le_mul_of_nonpos_left (by dsimp only [η, u]; linarith) (neg_nonpos.mpr hN_pos.le)
    have hsmall : ∑ ω' ∈ Tsmall,
        ((Finset.univ.filter fun A : Fin n → GL2 m =>
            let Hx' := mixCols Hx (fun j => (A j).val)
            let Hz' := mixCols Hz (fun j => (A j).invᵀ)
            let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
            let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
            Hz' *ᵥ eX = 0 ∧ Hx' *ᵥ eZ = 0 ∧ eZ ∉ rowSpace Hz').card : ℝ) / (Gtot : ℝ) ≤
        (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6)) := by
      let Jsmall := (Finset.univ : Finset (Finset (Fin n))).filter fun J => (J.card : ℝ) < αX * (n : ℝ)
      have hgroup : ∑ ω' ∈ Tsmall,
          ((Finset.univ.filter fun A : Fin n → GL2 m =>
              let Hx' := mixCols Hx (fun j => (A j).val)
              let Hz' := mixCols Hz (fun j => (A j).invᵀ)
              let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
              let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
              Hz' *ᵥ eX = 0 ∧ Hx' *ᵥ eZ = 0 ∧ eZ ∉ rowSpace Hz').card : ℝ) / (Gtot : ℝ) =
          ∑ J ∈ Jsmall, ∑ ω' ∈ Tsmall.filter (fun ω' => blockSupp (fun i => (ω i).1 + (ω' i).1) = J),
            ((Finset.univ.filter fun A : Fin n → GL2 m =>
                let Hx' := mixCols Hx (fun j => (A j).val)
                let Hz' := mixCols Hz (fun j => (A j).invᵀ)
                let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
                let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
                Hz' *ᵥ eX = 0 ∧ Hx' *ᵥ eZ = 0 ∧ eZ ∉ rowSpace Hz').card : ℝ) / (Gtot : ℝ) := by
        rw [Finset.sum_fiberwise_of_maps_to]
        intro ω' hω'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge (Finset.mem_filter.mp hω').2⟩
      rw [hgroup]
      have hJterm : ∀ J ∈ Jsmall,
          ∑ ω' ∈ Tsmall.filter (fun ω' => blockSupp (fun i => (ω i).1 + (ω' i).1) = J),
            ((Finset.univ.filter fun A : Fin n → GL2 m =>
                let Hx' := mixCols Hx (fun j => (A j).val)
                let Hz' := mixCols Hz (fun j => (A j).invᵀ)
                let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
                let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
                Hz' *ᵥ eX = 0 ∧ Hx' *ᵥ eZ = 0 ∧ eZ ∉ rowSpace Hz').card : ℝ) / (Gtot : ℝ) ≤
          (2 : ℝ) ^ (-(N : ℝ) * (αZ - HZgX - 4 * η - u)) := fun J hJ => by
        have hJlt : (J.card : ℝ) / (n : ℝ) < αX := (div_lt_iff₀ hn_pos).mpr (Finset.mem_filter.mp hJ).2
        have hcard_fiber : ((Tsmall.filter fun ω' => blockSupp (fun i => (ω i).1 + (ω' i).1) = J).card : ℝ) ≤
            ((2 ^ m) ^ J.card : ℝ) * (2 : ℝ) ^ ((N : ℝ) * (HZgX + u)) := by
          let XJ := Finset.univ.filter fun x0 : Fin N → ZMod 2 => blockSupp (fun i => (ω i).1 + x0 i) = J
          have hfib : (Tsmall.filter fun ω' => blockSupp (fun i => (ω i).1 + (ω' i).1) = J).card =
              ∑ x0 ∈ XJ, ((Tsmall.filter fun ω' => blockSupp (fun i => (ω i).1 + (ω' i).1) = J).filter
                fun ω' => (fun i => (ω' i).1) = x0).card :=
            Finset.card_eq_sum_card_fiberwise
              (f := fun ω' : Fin N → Sym => fun i => (ω' i).1) (t := XJ)
              (fun ω' hω' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω').2⟩)
          rw [hfib, Nat.cast_sum]
          calc ∑ x0 ∈ XJ, (((Tsmall.filter fun ω' => blockSupp (fun i => (ω i).1 + (ω' i).1) = J).filter
                  fun ω' => (fun i => (ω' i).1) = x0).card : ℝ)
              ≤ ∑ _x0 ∈ XJ, (2 : ℝ) ^ ((N : ℝ) * (HZgX + u)) := by
                  refine Finset.sum_le_sum fun x0 _ => ?_
                  have hsub : ((Tsmall.filter fun ω' => blockSupp (fun i => (ω i).1 + (ω' i).1) = J).filter
                      fun ω' => (fun i => (ω' i).1) = x0) ⊆ T.filter (fun ω' => (fun i => (ω' i).1) = x0) := by
                    intro ω' hω'
                    have h1 := (Finset.mem_filter.mp hω').1
                    have h2 := (Finset.mem_filter.mp hω').2
                    have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
                    exact Finset.mem_filter.mpr ⟨h3, h2⟩
                  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hT_condZ x0)
            _ = (XJ.card : ℝ) * (2 : ℝ) ^ ((N : ℝ) * (HZgX + u)) := by simp
            _ ≤ ((2 ^ m) ^ J.card : ℝ) * (2 : ℝ) ^ ((N : ℝ) * (HZgX + u)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_blockSupp_eq (fun i => (ω i).1) J) (by positivity)
        have hterm : ∀ ω' ∈ Tsmall.filter (fun ω' => blockSupp (fun i => (ω i).1 + (ω' i).1) = J),
            ((Finset.univ.filter fun A : Fin n → GL2 m =>
                let Hx' := mixCols Hx (fun j => (A j).val)
                let Hz' := mixCols Hz (fun j => (A j).invᵀ)
                let eX : Fin N → ZMod 2 := fun i => (ω i).1 + (ω' i).1
                let eZ : Fin N → ZMod 2 := fun i => (ω i).2 + (ω' i).2
                Hz' *ᵥ eX = 0 ∧ Hx' *ᵥ eZ = 0 ∧ eZ ∉ rowSpace Hz').card : ℝ) / (Gtot : ℝ) ≤
            (2 : ℝ) ^ (-(N : ℝ) * ((J.card : ℝ) / (n : ℝ) + αZ - 4 * η)) := fun ω' hω' => by
          have heq := (Finset.mem_filter.mp hω').2
          have hp := hpair_Z (fun i => (ω i).1 + (ω' i).1) (fun i => (ω i).2 + (ω' i).2)
          rw [heq, min_eq_right hJlt.le] at hp; exact hp
        have hpow_eq : ((2 ^ m) ^ J.card : ℝ) = (2 : ℝ) ^ ((N : ℝ) * ((J.card : ℝ) / (n : ℝ))) := by
          rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ), Nat.cast_mul]
          congr 1; simp only [N, Nat.cast_mul]; field_simp [hn_pos.ne']
        calc _ ≤ ∑ _ω' ∈ Tsmall.filter (fun ω' => blockSupp (fun i => (ω i).1 + (ω' i).1) = J),
                (2 : ℝ) ^ (-(N : ℝ) * ((J.card : ℝ) / (n : ℝ) + αZ - 4 * η)) := Finset.sum_le_sum hterm
          _ = ((Tsmall.filter (fun ω' => blockSupp (fun i => (ω i).1 + (ω' i).1) = J)).card : ℝ) *
                (2 : ℝ) ^ (-(N : ℝ) * ((J.card : ℝ) / (n : ℝ) + αZ - 4 * η)) := by simp
          _ ≤ (((2 ^ m) ^ J.card : ℝ) * (2 : ℝ) ^ ((N : ℝ) * (HZgX + u))) *
                (2 : ℝ) ^ (-(N : ℝ) * ((J.card : ℝ) / (n : ℝ) + αZ - 4 * η)) :=
                mul_le_mul_of_nonneg_right hcard_fiber (by positivity)
          _ = (2 : ℝ) ^ (-(N : ℝ) * (αZ - HZgX - 4 * η - u)) := by
                rw [hpow_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 1; ring
      have hJcard : (Jsmall.card : ℝ) ≤ (2 : ℝ) ^ n := by
        have hle : Jsmall.card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have huniv : (Finset.univ : Finset (Finset (Fin n))).card = 2 ^ n := by simp
        exact_mod_cast hle.trans_eq huniv
      calc _ ≤ ∑ _J ∈ Jsmall, (2 : ℝ) ^ (-(N : ℝ) * (αZ - HZgX - 4 * η - u)) := Finset.sum_le_sum hJterm
        _ = (Jsmall.card : ℝ) * (2 : ℝ) ^ (-(N : ℝ) * (αZ - HZgX - 4 * η - u)) := by simp
        _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (-(N : ℝ) * (αZ - HZgX - 4 * η - u)) :=
            mul_le_mul_of_nonneg_right hJcard (by positivity)
        _ ≤ (2 : ℝ) ^ ((N : ℝ) * η) * (2 : ℝ) ^ (-(N : ℝ) * (αZ - HZgX - 4 * η - u)) :=
            mul_le_mul_of_nonneg_right h2n_le (by positivity)
        _ = (2 : ℝ) ^ (-(N : ℝ) * ((αZ - HZgX) - 5 * η - u)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hζ1 : ζ ≤ αZ - HZgX := (min_le_left _ _).trans (min_le_right _ _)
            exact mul_le_mul_of_nonpos_left (by dsimp only [η, u]; linarith) (neg_nonpos.mpr hN_pos.le)
    linarith
  -- Ensemble average error bound and existence of a single good mixing tuple `A`
  let errOf : (Fin n → GL2 m) → ℝ := fun A =>
    ∑ ω ∈ Finset.univ.filter (JointTypLogicalError
        (mixCols Hx (fun j => (A j).val)) (mixCols Hz (fun j => (A j).invᵀ)) T),
      prodProb P ω
  have hprodProb_nn : ∀ ω : Fin N → Sym, 0 ≤ prodProb P ω := fun ω =>
    Finset.prod_nonneg fun i _ => hP0 (ω i)
  have hprodProb_sum : ∑ ω : Fin N → Sym, prodProb P ω = 1 := by
    unfold prodProb
    rw [← Fintype.prod_sum]
    simp [hPsum]
  have herr_le_each : ∀ A : Fin n → GL2 m,
      errOf A ≤ (∑ ω ∈ Finset.univ.filter (· ∉ T), prodProb P ω) +
        ∑ ω ∈ T, prodProb P ω *
          ((∑ ω' ∈ T, if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
              (fun i => (ω i).1 + (ω' i).1) ∉ rowSpace (mixCols Hx (fun j => (A j).val)) ∧
              (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 then (1 : ℝ) else 0) +
           (∑ ω' ∈ T, if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
              (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 ∧
              (fun i => (ω i).2 + (ω' i).2) ∉ rowSpace (mixCols Hz (fun j => (A j).invᵀ)) then (1 : ℝ) else 0)) := by
    intro A
    let E := Finset.univ.filter (JointTypLogicalError
      (mixCols Hx (fun j => (A j).val)) (mixCols Hz (fun j => (A j).invᵀ)) T)
    have hsplit : errOf A = (∑ ω ∈ E.filter (· ∉ T), prodProb P ω) + (∑ ω ∈ E.filter (· ∈ T), prodProb P ω) := by
      dsimp only [errOf, E]; rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    apply add_le_add
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩)
        (fun ω _ _ => hprodProb_nn ω)
    · calc ∑ ω ∈ E.filter (· ∈ T), prodProb P ω
          ≤ ∑ ω ∈ E.filter (· ∈ T), prodProb P ω *
              ((∑ ω' ∈ T, if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                  (fun i => (ω i).1 + (ω' i).1) ∉ rowSpace (mixCols Hx (fun j => (A j).val)) ∧
                  (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 then (1 : ℝ) else 0) +
               (∑ ω' ∈ T, if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                  (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 ∧
                  (fun i => (ω i).2 + (ω' i).2) ∉ rowSpace (mixCols Hz (fun j => (A j).invᵀ)) then (1 : ℝ) else 0)) := by
              refine Finset.sum_le_sum fun ω hω => ?_
              have hmemT : ω ∈ T := (Finset.mem_filter.mp hω).2
              have hJLE := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2
              have h1 : (1 : ℝ) ≤
                  (∑ ω' ∈ T, if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                    (fun i => (ω i).1 + (ω' i).1) ∉ rowSpace (mixCols Hx (fun j => (A j).val)) ∧
                    (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 then (1 : ℝ) else 0) +
                  (∑ ω' ∈ T, if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                    (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 ∧
                    (fun i => (ω i).2 + (ω' i).2) ∉ rowSpace (mixCols Hz (fun j => (A j).invᵀ)) then (1 : ℝ) else 0) := by
                rcases hJLE with hnotT | ⟨ω', hω'T, hZ0, hX0, hnotX | hnotZ⟩
                · exact absurd hmemT hnotT
                · have hge1 : (1 : ℝ) ≤ ∑ ω'' ∈ T,
                      if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω'' i).1) = 0 ∧
                        (fun i => (ω i).1 + (ω'' i).1) ∉ rowSpace (mixCols Hx (fun j => (A j).val)) ∧
                        (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω'' i).2) = 0 then (1 : ℝ) else 0 := by
                    have hle := Finset.single_le_sum
                      (f := fun ω'' => if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω'' i).1) = 0 ∧
                        (fun i => (ω i).1 + (ω'' i).1) ∉ rowSpace (mixCols Hx (fun j => (A j).val)) ∧
                        (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω'' i).2) = 0 then (1 : ℝ) else 0)
                      (fun _ _ => by split_ifs <;> norm_num) hω'T
                    rw [if_pos ⟨hX0, hnotX, hZ0⟩] at hle; exact hle
                  have hnn : 0 ≤ ∑ ω'' ∈ T, if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω'' i).1) = 0 ∧
                      (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω'' i).2) = 0 ∧
                      (fun i => (ω i).2 + (ω'' i).2) ∉ rowSpace (mixCols Hz (fun j => (A j).invᵀ)) then (1 : ℝ) else 0 :=
                    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
                  linarith
                · have hge1 : (1 : ℝ) ≤ ∑ ω'' ∈ T,
                      if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω'' i).1) = 0 ∧
                        (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω'' i).2) = 0 ∧
                        (fun i => (ω i).2 + (ω'' i).2) ∉ rowSpace (mixCols Hz (fun j => (A j).invᵀ)) then (1 : ℝ) else 0 := by
                    have hle := Finset.single_le_sum
                      (f := fun ω'' => if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω'' i).1) = 0 ∧
                        (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω'' i).2) = 0 ∧
                        (fun i => (ω i).2 + (ω'' i).2) ∉ rowSpace (mixCols Hz (fun j => (A j).invᵀ)) then (1 : ℝ) else 0)
                      (fun _ _ => by split_ifs <;> norm_num) hω'T
                    rw [if_pos ⟨hX0, hZ0, hnotZ⟩] at hle; exact hle
                  have hnn : 0 ≤ ∑ ω'' ∈ T, if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω'' i).1) = 0 ∧
                      (fun i => (ω i).1 + (ω'' i).1) ∉ rowSpace (mixCols Hx (fun j => (A j).val)) ∧
                      (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω'' i).2) = 0 then (1 : ℝ) else 0 :=
                    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
                  linarith
              simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (hprodProb_nn ω)
        _ ≤ ∑ ω ∈ T, prodProb P ω *
              ((∑ ω' ∈ T, if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                  (fun i => (ω i).1 + (ω' i).1) ∉ rowSpace (mixCols Hx (fun j => (A j).val)) ∧
                  (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 then (1 : ℝ) else 0) +
               (∑ ω' ∈ T, if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                  (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 ∧
                  (fun i => (ω i).2 + (ω' i).2) ∉ rowSpace (mixCols Hz (fun j => (A j).invᵀ)) then (1 : ℝ) else 0)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (fun ω hω => (Finset.mem_filter.mp hω).2)
                (fun ω _ _ => mul_nonneg (hprodProb_nn ω) (add_nonneg
                  (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                  (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)))
  have havg_le : (∑ A : Fin n → GL2 m, errOf A) / (Gtot : ℝ) ≤ (2 : ℝ) ^ (-E0 * (N : ℝ)) := by
    have hcard_G : ((Finset.univ : Finset (Fin n → GL2 m)).card : ℝ) = (Gtot : ℝ) := by
      simp [Gtot]
    have hsum_all : (∑ A : Fin n → GL2 m, errOf A) / (Gtot : ℝ) ≤
        (∑ ω ∈ Finset.univ.filter (· ∉ T), prodProb P ω) +
        ∑ ω ∈ T, prodProb P ω *
          ((∑ ω' ∈ T,
              ((Finset.univ.filter fun A : Fin n → GL2 m =>
                  (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                  (fun i => (ω i).1 + (ω' i).1) ∉ rowSpace (mixCols Hx (fun j => (A j).val)) ∧
                  (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0).card : ℝ) / (Gtot : ℝ)) +
           (∑ ω' ∈ T,
              ((Finset.univ.filter fun A : Fin n → GL2 m =>
                  (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                  (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 ∧
                  (fun i => (ω i).2 + (ω' i).2) ∉ rowSpace (mixCols Hz (fun j => (A j).invᵀ))).card : ℝ) / (Gtot : ℝ))) := by
      have h1 : ∑ A : Fin n → GL2 m, errOf A ≤
          (Gtot : ℝ) * (∑ ω ∈ Finset.univ.filter (· ∉ T), prodProb P ω) +
          ∑ ω ∈ T, prodProb P ω *
            ((∑ ω' ∈ T,
                ((Finset.univ.filter fun A : Fin n → GL2 m =>
                    (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                    (fun i => (ω i).1 + (ω' i).1) ∉ rowSpace (mixCols Hx (fun j => (A j).val)) ∧
                    (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0).card : ℝ)) +
             (∑ ω' ∈ T,
                ((Finset.univ.filter fun A : Fin n → GL2 m =>
                    (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                    (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 ∧
                    (fun i => (ω i).2 + (ω' i).2) ∉ rowSpace (mixCols Hz (fun j => (A j).invᵀ))).card : ℝ))) := by
        calc ∑ A : Fin n → GL2 m, errOf A
            ≤ ∑ A : Fin n → GL2 m, ((∑ ω ∈ Finset.univ.filter (· ∉ T), prodProb P ω) +
                ∑ ω ∈ T, prodProb P ω *
                  ((∑ ω' ∈ T, if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                      (fun i => (ω i).1 + (ω' i).1) ∉ rowSpace (mixCols Hx (fun j => (A j).val)) ∧
                      (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 then (1 : ℝ) else 0) +
                   (∑ ω' ∈ T, if (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                      (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 ∧
                      (fun i => (ω i).2 + (ω' i).2) ∉ rowSpace (mixCols Hz (fun j => (A j).invᵀ)) then (1 : ℝ) else 0))) :=
                Finset.sum_le_sum fun A _ => herr_le_each A
          _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_G]
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun ω _ => ?_
                rw [← Finset.mul_sum]; congr 1
                rw [Finset.sum_add_distrib]
                congr 1 <;> (rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω' _ => ?_; simp [Finset.sum_boole])
      rw [div_le_iff₀ hGpos]
      have hrhs : ((∑ ω ∈ Finset.univ.filter (· ∉ T), prodProb P ω) +
          ∑ ω ∈ T, prodProb P ω *
            ((∑ ω' ∈ T,
                ((Finset.univ.filter fun A : Fin n → GL2 m =>
                    (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                    (fun i => (ω i).1 + (ω' i).1) ∉ rowSpace (mixCols Hx (fun j => (A j).val)) ∧
                    (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0).card : ℝ) / (Gtot : ℝ)) +
             (∑ ω' ∈ T,
                ((Finset.univ.filter fun A : Fin n → GL2 m =>
                    (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                    (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 ∧
                    (fun i => (ω i).2 + (ω' i).2) ∉ rowSpace (mixCols Hz (fun j => (A j).invᵀ))).card : ℝ) / (Gtot : ℝ)))) * (Gtot : ℝ) =
          (Gtot : ℝ) * (∑ ω ∈ Finset.univ.filter (· ∉ T), prodProb P ω) +
          ∑ ω ∈ T, prodProb P ω *
            ((∑ ω' ∈ T,
                ((Finset.univ.filter fun A : Fin n → GL2 m =>
                    (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                    (fun i => (ω i).1 + (ω' i).1) ∉ rowSpace (mixCols Hx (fun j => (A j).val)) ∧
                    (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0).card : ℝ)) +
             (∑ ω' ∈ T,
                ((Finset.univ.filter fun A : Fin n → GL2 m =>
                    (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                    (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 ∧
                    (fun i => (ω i).2 + (ω' i).2) ∉ rowSpace (mixCols Hz (fun j => (A j).invᵀ))).card : ℝ))) := by
        rw [add_mul, mul_comm _ (Gtot : ℝ)]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [mul_assoc]; congr 1
        rw [add_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1 <;> (refine Finset.sum_congr rfl fun ω' _ => div_mul_cancel₀ _ hGpos.ne')
      linarith
    have htyp_bd : ∑ ω ∈ T, prodProb P ω *
        ((∑ ω' ∈ T,
            ((Finset.univ.filter fun A : Fin n → GL2 m =>
                (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                (fun i => (ω i).1 + (ω' i).1) ∉ rowSpace (mixCols Hx (fun j => (A j).val)) ∧
                (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0).card : ℝ) / (Gtot : ℝ)) +
         (∑ ω' ∈ T,
            ((Finset.univ.filter fun A : Fin n → GL2 m =>
                (mixCols Hz (fun j => (A j).invᵀ)) *ᵥ (fun i => (ω i).1 + (ω' i).1) = 0 ∧
                (mixCols Hx (fun j => (A j).val)) *ᵥ (fun i => (ω i).2 + (ω' i).2) = 0 ∧
                (fun i => (ω i).2 + (ω' i).2) ∉ rowSpace (mixCols Hz (fun j => (A j).invᵀ))).card : ℝ) / (Gtot : ℝ))) ≤
        4 * (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6)) := by
      calc _ ≤ ∑ ω ∈ T, prodProb P ω * (4 * (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6))) := by
              refine Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ?_ (hprodProb_nn ω)
              have hX := hsum_badX ω hω; have hZ := hsum_badZ ω hω; linarith
        _ = (∑ ω ∈ T, prodProb P ω) * (4 * (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6))) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (4 * (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              calc ∑ ω ∈ T, prodProb P ω ≤ ∑ ω : Fin N → Sym, prodProb P ω :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun ω _ _ => hprodProb_nn ω)
                _ = 1 := hprodProb_sum
        _ = 4 * (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6)) := one_mul _
    have hatyp_bd : ∑ ω ∈ Finset.univ.filter (· ∉ T), prodProb P ω ≤ 8 * (2 : ℝ) ^ (-(N : ℝ) * c0) := by
      have heq_f : Finset.univ.filter (· ∉ T) = Tᶜ := by ext ω; simp
      rw [heq_f]
      calc ∑ ω ∈ Tᶜ, prodProb P ω ≤ (2 : ℝ) ^ (-c0 * (N : ℝ)) := hT_atyp
        _ = 1 * (2 : ℝ) ^ (-(N : ℝ) * c0) := by rw [one_mul]; congr 1; ring
        _ ≤ 8 * (2 : ℝ) ^ (-(N : ℝ) * c0) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h12_le : 12 * (2 : ℝ) ^ (-(N : ℝ) * min (ζ / 6) c0) ≤ (2 : ℝ) ^ (-E0 * (N : ℝ)) := by
      have hdiff_pos : 0 < min (ζ / 6) c0 - E0 := by
        have hmin : 0 < min (ζ / 6) c0 := lt_min (by linarith) hc0
        dsimp only [E0]; linarith
      have hN_gt : Nconst < (N : ℝ) := by
        have h1 : (nReq : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
        have h2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n (by omega : 0 < m)
        linarith
      have hlog12 : Real.log 12 < (N : ℝ) * (min (ζ / 6) c0 - E0) * Real.log 2 := by
        have h1 : Real.log 12 / Real.log 2 < (N : ℝ) * (min (ζ / 6) c0 - E0) := by
          dsimp only [Nconst] at hN_gt; exact (div_lt_iff₀ hdiff_pos).mp hN_gt
        have h2 := (div_lt_iff₀ hlog2).mp h1
        linarith
      have h12_exp : (12 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (min (ζ / 6) c0 - E0)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc (12 : ℝ) = Real.exp (Real.log 12) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp (Real.log 2 * ((N : ℝ) * (min (ζ / 6) c0 - E0))) :=
                Real.exp_le_exp.mpr (by linarith)
      calc 12 * (2 : ℝ) ^ (-(N : ℝ) * min (ζ / 6) c0)
          ≤ (2 : ℝ) ^ ((N : ℝ) * (min (ζ / 6) c0 - E0)) * (2 : ℝ) ^ (-(N : ℝ) * min (ζ / 6) c0) :=
              mul_le_mul_of_nonneg_right h12_exp (by positivity)
        _ = (2 : ℝ) ^ (-E0 * (N : ℝ)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have h4_le : 4 * (2 : ℝ) ^ (-(N : ℝ) * (ζ / 6)) ≤ 4 * (2 : ℝ) ^ (-(N : ℝ) * min (ζ / 6) c0) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonpos_left (min_le_left (ζ / 6) c0) (neg_nonpos.mpr hN_pos.le))) (by norm_num)
    have h8_le : 8 * (2 : ℝ) ^ (-(N : ℝ) * c0) ≤ 8 * (2 : ℝ) ^ (-(N : ℝ) * min (ζ / 6) c0) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonpos_left (min_le_right (ζ / 6) c0) (neg_nonpos.mpr hN_pos.le))) (by norm_num)
    linarith [hsum_all, hatyp_bd, htyp_bd, h4_le, h8_le, h12_le]
  -- Extract a single `A : Fin n → GL2 m` achieving `errOf A ≤ 2^(-E0 * N)`
  have hexists_A : ∃ A : Fin n → GL2 m, errOf A ≤ (2 : ℝ) ^ (-E0 * (N : ℝ)) := by
    by_contra hall; push Not at hall
    have hsum_gt : (Gtot : ℝ) * (2 : ℝ) ^ (-E0 * (N : ℝ)) < ∑ A : Fin n → GL2 m, errOf A := by
      have hne : (Finset.univ : Finset (Fin n → GL2 m)).Nonempty := ⟨fun _ => 1, Finset.mem_univ _⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hne (fun A _ => hall A)
      have hcard_G : ((Finset.univ : Finset (Fin n → GL2 m)).card : ℝ) = (Gtot : ℝ) := by simp [Gtot]
      rw [← hcard_G]; simpa using hlt
    have : (2 : ℝ) ^ (-E0 * (N : ℝ)) < (∑ A : Fin n → GL2 m, errOf A) / (Gtot : ℝ) :=
      (lt_div_iff₀ hGpos).mpr (by linarith)
    linarith
  obtain ⟨A, hA_err⟩ := hexists_A
  let Hx' := mixCols Hx (fun j => (A j).val)
  let Hz' := mixCols Hz (fun j => (A j).invᵀ)
  have hrowX_wt : ∀ i, binWeight (Hx' i) ≤ m * Δ * (wb + 1) := fun i =>
    (mixCols_block_weights Hx (fun j => (A j).val) hxr_blk hxc_blk).1 i
  have hrowZ_wt : ∀ i, binWeight (Hz' i) ≤ m * Δ * (wb + 1) := fun i =>
    (mixCols_block_weights Hz (fun j => (A j).invᵀ) hzr_blk hzc_blk).1 i
  have hcolX_wt : ∀ t, binWeight (fun i => Hx' i t) ≤ m * Δ * (wb + 1) := fun t =>
    (mixCols_block_weights Hx (fun j => (A j).val) hxr_blk hxc_blk).2 t
  have hcolZ_wt : ∀ t, binWeight (fun i => Hz' i t) ≤ m * Δ * (wb + 1) := fun t =>
    (mixCols_block_weights Hz (fun j => (A j).invᵀ) hzr_blk hzc_blk).2 t
  have hdim_X : Module.finrank (ZMod 2) (rowSpace Hx') = Module.finrank (ZMod 2) (rowSpace Hx) :=
    mixCols_finrank_rowSpace Hx A
  have hdim_Z : Module.finrank (ZMod 2) (rowSpace Hz') = Module.finrank (ZMod 2) (rowSpace Hz) := by
    let B : Fin n → GL2 m := fun j =>
      ⟨(A j).invᵀ, (A j).valᵀ,
        by rw [← Matrix.transpose_mul, (A j).val_inv, Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, (A j).inv_val, Matrix.transpose_one]⟩
    exact mixCols_finrank_rowSpace Hz B
  have hk_dim' : k + Module.finrank (ZMod 2) (rowSpace Hx') + Module.finrank (ZMod 2) (rowSpace Hz') ≤ N := by
    rw [hdim_X, hdim_Z]; exact hk_dim
  exact ⟨N, mX, mZ, k, Hx', Hz', hN_ge_N0, hN1,
    mixCols_css_orth Hx Hz hcomm A, hrowX_wt, hcolX_wt, hrowZ_wt, hcolZ_wt, hk_dim',
    hk_ok, by subst hT_eq; exact hA_err⟩

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.PauliHashing
