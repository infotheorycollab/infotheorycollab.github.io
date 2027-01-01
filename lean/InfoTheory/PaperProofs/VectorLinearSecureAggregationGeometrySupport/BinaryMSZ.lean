import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Topology.Algebra.Group.Basic
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Model
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Foundations
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FoundationsLinear
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Collapse
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryMSZPoly
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryMSZCert

/-!
# Theorem 2(a) (`RM*(1, d)` Collapse) and Theorem 2(c) (Hamming `[7, 4, 3]` Shannon Converse & Ingleton Polymatroid)

Proves:
- `rmStar1_rank_sum_ge`: For any `d ≥ 1`, `L ≥ 1`, and `A : Fin d → Matrix (Fin L) (Fin L) (ZMod 2)`,
  `∑_{b ≠ 0} rank(I_L + ∑_j b_j A_j) ≥ (2^{d-1} - 1) * L`.
- `thm_binary_msz_a_rm_star` (Theorem 2(a), Eq. (7)): For every `d ≥ 3`, the binary punctured
  first-order Reed--Muller instance `RM*(1, d)` with `G = 1_{2^d - 1}` satisfies
  `∑_{b ≠ 0} R_b ≥ 2^{d-1} - 1` for all `R ∈ R_lin`, and
  `R_{Z,lin}^* = R_{Z,bin}^* = (2^{d-1} - 1) / (2^d - 1)`.
- `thm_binary_msz_c_shannon_section` (Theorem 2(c), Eq. (8)): For Hamming `[7, 4, 3]` with
  `G = 1_7`, every deterministic section satisfies `2 H_2(S_{b0}) + ∑_{b ≠ b0} H_2(S_b) ≥ 3 L`,
  whence `∑_{b ≠ 0} H_2(S_b) / L ≥ 21/8`.
- `thm_binary_msz_c_ingleton` (Theorem 2(c)): The `GL_3(𝔽₂)`-invariant rational function `h` on
  all 67 subspaces of `𝔽₂⁴` satisfies every monotonicity, submodularity (Shannon), and Ingleton
  inequality across all `67^4` quadruples, with `∑_{b ≠ 0} h(⟨S_b⟩) = 21/8 < 3`.
-/

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry

open scoped BigOperators
open Matrix MvPolynomial

/-! ### Part 1: Theorem 2(a) — `RM*(1, d)` Vector-Linear Collapse -/

/-- For any `d ≥ 1`, `L ≥ 1`, and `A : Fin d → Matrix (Fin L) (Fin L) (ZMod 2)`,
`∑_{b ∈ 𝔽₂^d \ {0}} rank(I_L + ∑_j b_j A_j) ≥ (2^{d-1} - 1) * L`. -/
theorem rmStar1_rank_sum_ge {d L : ℕ} (hd : 1 ≤ d)
    (A : Fin d → Matrix (Fin L) (Fin L) (ZMod 2)) :
    (2 ^ (d - 1) - 1) * L ≤
      ∑ b ∈ (Finset.univ : Finset (Fin d → ZMod 2)).erase 0,
        ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, b j • A j).rank := by
  classical
  let M : Matrix (Fin L) (Fin L) (MvPolynomial (Fin d) (ZMod 2)) :=
    (1 : Matrix (Fin L) (Fin L) (ZMod 2)).map (MvPolynomial.C (σ := Fin d)) +
      ∑ j : Fin d, (MvPolynomial.X j : MvPolynomial (Fin d) (ZMod 2)) •
        (A j).map (MvPolynomial.C (σ := Fin d))
  have hMeval : ∀ b : Fin d → ZMod 2,
      M.map (MvPolynomial.eval b) =
        (1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, b j • A j := by
    intro b
    ext i k
    simp [M, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, map_add, map_sum, map_mul]
  have hdet0 : MvPolynomial.eval 0 M.det = 1 := by
    have hmap : MvPolynomial.eval (0 : Fin d → ZMod 2) M.det =
        (M.map (MvPolynomial.eval (0 : Fin d → ZMod 2))).det :=
      RingHom.map_det (MvPolynomial.eval (0 : Fin d → ZMod 2)) M
    rw [hmap, hMeval 0]
    simp
  have hdet_ne : M.det ≠ 0 := by
    intro h0; rw [h0, map_zero] at hdet0; exact zero_ne_one hdet0
  have hdeg_entry : ∀ i k : Fin L, (M i k).totalDegree ≤ 1 := by
    intro i k
    simp only [M, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_finset_sum_le _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro j _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hdeg_det : M.det.totalDegree ≤ L := by
    rw [Matrix.det_apply]
    refine (totalDegree_finset_sum_le _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro σ _
    have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin L, M (σ i) i).totalDegree ≤
        (∏ i : Fin L, M (σ i) i).totalDegree := by
      rw [Units.smul_def, zsmul_eq_mul]
      have hcast : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin d) (ZMod 2)) =
          MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ZMod 2) := by rw [map_intCast]
      rw [hcast]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])
    refine hsmul.trans ((totalDegree_finset_prod_le _ _).trans ?_)
    calc ∑ i : Fin L, (M (σ i) i).totalDegree
        ≤ ∑ _i : Fin L, 1 := Finset.sum_le_sum fun i _ => hdeg_entry (σ i) i
      _ = L := by simp
  have hmsz := binary_msz (K := ZMod 2) hd M.det hdet_ne hdeg_det
  have hcast_id : ∀ (p : Fin d → ZMod 2), (fun i => castF2 (ZMod 2) (p i)) = p := by
    intro p; ext i; simp [castF2]
  simp_rw [hcast_id] at hmsz
  have hnull_sum : ∑ b ∈ (Finset.univ : Finset (Fin d → ZMod 2)).erase 0,
      (L - ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, b j • A j).rank) ≤
      2 ^ (d - 1) * L := by
    calc ∑ b ∈ (Finset.univ : Finset (Fin d → ZMod 2)).erase 0,
          (L - ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, b j • A j).rank)
        ≤ ∑ b ∈ (Finset.univ : Finset (Fin d → ZMod 2)).erase 0, mvPolyMult M.det b := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [← hMeval b]
          exact det_matrix_mult_ge_nullity M b hdet_ne
      _ ≤ ∑ b : Fin d → ZMod 2, mvPolyMult M.det b :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ ≤ 2 ^ (d - 1) * L := hmsz
  have hcard : ((Finset.univ : Finset (Fin d → ZMod 2)).erase 0).card = 2 ^ d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Fintype.card_pi, ZMod.card]
  have hrk_le : ∀ b : Fin d → ZMod 2,
      ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, b j • A j).rank ≤ L := fun b => by
    simpa [Matrix.rank, Module.finrank_fin_fun] using
      Submodule.finrank_le (LinearMap.range ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, b j • A j).mulVecLin)
  have hadd : (∑ b ∈ (Finset.univ : Finset (Fin d → ZMod 2)).erase 0,
        (L - ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, b j • A j).rank)) +
      (∑ b ∈ (Finset.univ : Finset (Fin d → ZMod 2)).erase 0,
        ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, b j • A j).rank) =
      (2 ^ d - 1) * L := by
    rw [← Finset.sum_add_distrib]
    calc ∑ b ∈ (Finset.univ : Finset (Fin d → ZMod 2)).erase 0,
          (L - ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, b j • A j).rank +
            ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, b j • A j).rank)
        = ∑ _b ∈ (Finset.univ : Finset (Fin d → ZMod 2)).erase 0, L := by
          refine Finset.sum_congr rfl fun b _ => Nat.sub_add_cancel (hrk_le b)
      _ = (2 ^ d - 1) * L := by rw [Finset.sum_const, hcard, smul_eq_mul]
  have hpow : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    ring
  have hpow_ge : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hsub_eq : (2 ^ d - 1) * L = 2 ^ (d - 1) * L + (2 ^ (d - 1) - 1) * L := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-- **Theorem 2(a), Eq. (7) — `RM*(1, d)` Vector-Linear Collapse:**
For every `d ≥ 3` and any reduced binary `(N = 1, K = 2^d - 1)` instance with adapted basis
`H = [H₁ | H₂]` whose rows are `(1, b)` for all nonzero `b ∈ 𝔽₂^d \ {0}` (i.e., `ker F = RM*(1, d)`
and `G = 1_{2^d - 1}`), every `R ∈ R_lin` satisfies `∑ k, R k ≥ 2^{d-1} - 1`, and
`R_{Z,lin}^* = R_{Z,bin}^* = (2^{d-1} - 1) / (2^d - 1)`. -/
theorem thm_binary_msz_a_rm_star {d M : ℕ} (hd : 3 ≤ d)
    (inst : VLSAInstance (ZMod 2) M 1 (2 ^ d - 1))
    (H : AdaptedBasis inst d)
    (eNZ : Fin (2 ^ d - 1) ≃ {b : Fin d → ZMod 2 // b ≠ 0})
    (hH1 : ∀ k : Fin (2 ^ d - 1), H.H1 k 0 = 1)
    (hH2 : ∀ k : Fin (2 ^ d - 1), ∀ j : Fin d, H.H2 k j = (eNZ k).1 j) :
    (∀ R ∈ inst.R_lin, (2 ^ (d - 1) - 1 : ℝ) ≤ ∑ k : Fin (2 ^ d - 1), R k) ∧
    (inst.R_Z_lin_star = ((2 ^ (d - 1) - 1 : ℝ) / (2 ^ d - 1 : ℝ))) ∧
    (sInf {R : ℝ | (fun _ => R) ∈ inst.P_bin} = ((2 ^ (d - 1) - 1 : ℝ) / (2 ^ d - 1 : ℝ))) := by
  classical
  have hRlin_sum : ∀ R ∈ inst.R_lin, (2 ^ (d - 1) - 1 : ℝ) ≤ ∑ k : Fin (2 ^ d - 1), R k := by
    rw [prop_foundations_d_pencil inst H]
    have hclosed : IsClosed {x : Fin (2 ^ d - 1) → ℝ | (2 ^ (d - 1) - 1 : ℝ) ≤ ∑ k, x k} :=
      isClosed_le continuous_const (by fun_prop)
    refine closure_minimal ?_ hclosed
    rintro R ⟨h, ⟨L, hL, A, hh⟩, hle⟩
    let A' : Fin d → Matrix (Fin L) (Fin L) (ZMod 2) := fun j l l' => A j l (0, l')
    have hrk_eq : ∀ k : Fin (2 ^ d - 1),
        (pencilMatrix (H.H1 k) (H.H2 k) A).rank =
          ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, (eNZ k).1 j • A' j).rank := by
      intro k
      let eCol : Fin 1 × Fin L ≃ Fin L :=
        { toFun := fun p => p.2
          invFun := fun l => (0, l)
          left_inv := fun ⟨i, l⟩ => by fin_cases i; rfl
          right_inv := fun _ => rfl }
      set B : Matrix (Fin L) (Fin L) (ZMod 2) :=
        (1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, (eNZ k).1 j • A' j
      have hmat : ∀ v : Fin 1 × Fin L → ZMod 2,
          (pencilMatrix (H.H1 k) (H.H2 k) A).mulVec v = B.mulVec (v ∘ eCol.symm) := by
        intro v; ext l
        simp only [Matrix.mulVec, dotProduct, pencilMatrix, Matrix.of_apply, B, eCol, hH2 k,
          Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Fintype.sum_prod_type, Fin.sum_univ_one, Function.comp_apply, Equiv.coe_fn_symm_mk]
        refine Finset.sum_congr rfl fun l' _ => ?_
        by_cases hll : l = l'
        · subst hll; simp [hH1 k, A']
        · simp [hll, A']
      have hrange : LinearMap.range (pencilMatrix (H.H1 k) (H.H2 k) A).mulVecLin =
          LinearMap.range B.mulVecLin := by
        ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
        constructor
        · rintro ⟨v, rfl⟩; exact ⟨v ∘ eCol.symm, (hmat v).symm⟩
        · rintro ⟨w, rfl⟩; refine ⟨w ∘ eCol, ?_⟩; rw [hmat]; congr 1
      unfold Matrix.rank
      rw [hrange]
    have hsum_h : (2 ^ (d - 1) - 1 : ℝ) ≤ ∑ k : Fin (2 ^ d - 1), h k := by
      have hsum_eq : ∑ k : Fin (2 ^ d - 1), h k =
          (∑ k : Fin (2 ^ d - 1), (((1 : Matrix (Fin L) (Fin L) (ZMod 2)) +
            ∑ j : Fin d, (eNZ k).1 j • A' j).rank : ℝ)) / (L : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by rw [hh k, hrk_eq k]
      rw [hsum_eq, le_div_iff₀ (Nat.cast_pos.mpr hL)]
      have hbij : ∑ k : Fin (2 ^ d - 1),
          ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, (eNZ k).1 j • A' j).rank =
          ∑ b ∈ (Finset.univ : Finset (Fin d → ZMod 2)).erase 0,
            ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, b j • A' j).rank := by
        refine Finset.sum_bij (fun k _ => (eNZ k).1)
          (fun k _ => Finset.mem_erase.mpr ⟨(eNZ k).2, Finset.mem_univ _⟩)
          (fun k₁ _ k₂ _ h => eNZ.injective (Subtype.ext h))
          (fun b hb => ⟨eNZ.symm ⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _,
            by simp [eNZ.apply_symm_apply]⟩)
          (fun _ _ => rfl)
      have hnat := rmStar1_rank_sum_ge (by omega : 1 ≤ d) A'
      rw [← hbij] at hnat
      have hcast : (((2 ^ (d - 1) - 1) * L : ℕ) : ℝ) ≤
          ((∑ k : Fin (2 ^ d - 1),
            ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ j : Fin d, (eNZ k).1 j • A' j).rank : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      have hpow_ge : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
      push_cast [Nat.cast_sub hpow_ge] at hcast
      exact hcast
    exact hsum_h.trans (Finset.sum_le_sum fun k _ => hle k)
  have hsym_ach : (fun _ : Fin (2 ^ d - 1) => ((2 ^ (d - 1) - 1 : ℝ) / (2 ^ d - 1 : ℝ))) ∈ inst.P_bin := by
    let I_of (v : Fin d → ZMod 2) : Finset (Fin (2 ^ d - 1)) :=
      Finset.univ.filter (fun k => (1 : ZMod 2) + ∑ j : Fin d, v j * (eNZ k).1 j ≠ 0)
    have hI_valid : ∀ v : Fin d → ZMod 2, inst.rho (I_of v) = 1 := by
      intro v
      let c : Fin (2 ^ d - 1) → ZMod 2 := H.H1.mulVec (fun _ => 1) + H.H2.mulVec v
      have hc_val : ∀ k : Fin (2 ^ d - 1), c k = 1 + ∑ j : Fin d, v j * (eNZ k).1 j := by
        intro k
        simp only [c, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hH1 k, mul_one,
          hH2 k, mul_comm]
      have hcF : inst.F.mulVec c = 0 := by
        dsimp only [c]
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, H.FH1, H.FH2,
          Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero]
      have hcG : inst.G.mulVec c = fun _ => 1 := by
        dsimp only [c]
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, H.GH1, H.GH2,
          Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
      let Hc : Matrix (Fin (2 ^ d - 1)) (Fin 1) (ZMod 2) := fun k _ => c k
      have hFHc : inst.F * Hc = 0 := by
        ext i j; fin_cases j
        change (inst.F.mulVec c) i = 0
        rw [hcF]; rfl
      have hGHc : inst.G * Hc = 1 := by
        ext i j; fin_cases i; fin_cases j
        change (inst.G.mulVec c) 0 = 1
        rw [hcG]
      exact rho_eq_N_of_supported_right_inv inst (I_of v) Hc hFHc hGHc
        (fun k hk _ => by change c k = 0; rw [hc_val k]; simpa [I_of] using hk)
    set Vnz : Finset (Fin d → ZMod 2) := Finset.univ.erase 0
    have hVnz_card : Vnz.card = 2 ^ d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [Fintype.card_pi, ZMod.card]
    have hVnz_pos : (0 : ℝ) < (2 ^ d - 1 : ℝ) := by
      have : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      have : (1 : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast (by omega : 1 < 2 ^ d)
      linarith
    have hcount_k : ∀ k : Fin (2 ^ d - 1),
        (Vnz.filter (fun v => k ∈ I_of v)).card = 2 ^ (d - 1) - 1 := by
      intro k
      set b := (eNZ k).1
      have hb : b ≠ 0 := (eNZ k).2
      obtain ⟨j₀, hj₀⟩ : ∃ j, b j ≠ 0 := Function.ne_iff.mp hb
      have hbj0 : b j₀ = 1 := zmod2_eq_one_of_ne_zero hj₀
      set d' := d - 1
      have hd1 : d = d' + 1 := by omega
      let eD : Fin d ≃ Fin (d' + 1) := finCongr hd1
      let b' : Fin (d' + 1) → ZMod 2 := b ∘ eD.symm
      let j₀' : Fin (d' + 1) := eD j₀
      have hbj0' : b' j₀' = 1 := by simp [b', j₀', hbj0]
      have hall : (Finset.univ.filter (fun v : Fin d → ZMod 2 => ∑ j, v j * b j = 0)).card =
          2 ^ d' := by
        let e : (Fin d' → ZMod 2) ≃ {v : Fin d → ZMod 2 // ∑ j, v j * b j = 0} :=
          { toFun := fun q =>
              ⟨fun j => Fin.insertNth (α := fun _ => ZMod 2) j₀' (∑ r : Fin d', q r * b' (j₀'.succAbove r)) q (eD j), by
                rw [← Equiv.sum_comp eD.symm]
                have hsum : ∑ i : Fin (d' + 1),
                    Fin.insertNth (α := fun _ => ZMod 2) j₀' (∑ r : Fin d', q r * b' (j₀'.succAbove r)) q (eD (eD.symm i)) *
                      b (eD.symm i) =
                    ∑ i : Fin (d' + 1),
                      Fin.insertNth (α := fun _ => ZMod 2) j₀' (∑ r : Fin d', q r * b' (j₀'.succAbove r)) q i * b' i := by
                  refine Finset.sum_congr rfl fun i _ => by simp [b']
                rw [hsum, Fin.sum_univ_succAbove _ j₀']
                simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hbj0', mul_one]
                exact zmod2_add_self _⟩
            invFun := fun v r => v.1 (eD.symm (j₀'.succAbove r))
            left_inv := fun q => by
              ext r
              change Fin.insertNth (α := fun _ => ZMod 2) j₀' _ q (eD (eD.symm (j₀'.succAbove r))) = q r
              rw [eD.apply_symm_apply, Fin.insertNth_apply_succAbove]
            right_inv := fun v => by
              ext j
              dsimp only
              by_cases hj : eD j = j₀'
              · rw [hj, Fin.insertNth_apply_same]
                have hv := v.2
                rw [← Equiv.sum_comp eD.symm] at hv
                have hv' : ∑ i : Fin (d' + 1), v.1 (eD.symm i) * b' i = 0 := hv
                rw [Fin.sum_univ_succAbove _ j₀', hbj0', mul_one] at hv'
                have hjeq : eD.symm j₀' = j := by rw [← hj, eD.symm_apply_apply]
                rw [hjeq] at hv'
                have : ∀ x y : ZMod 2, x + y = 0 → y = x := fun x y h => by
                  rw [← add_zero y, ← h, ← add_assoc, add_comm y x, add_assoc, zmod2_add_self, add_zero]
                exact this _ _ hv'
              · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj
                rw [← hr, Fin.insertNth_apply_succAbove]
                have : eD.symm (j₀'.succAbove r) = j := by rw [hr, eD.symm_apply_apply]
                rw [this] }
        rw [← Fintype.card_coe]
        simpa [Fintype.card_pi, ZMod.card] using Fintype.card_congr e.symm
      have hfilt_eq : Vnz.filter (fun v => k ∈ I_of v) =
          (Finset.univ.filter (fun v : Fin d → ZMod 2 => ∑ j, v j * b j = 0)).erase 0 := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, Vnz, I_of, b]
        constructor
        · rintro ⟨hv, hne⟩
          refine ⟨hv, ?_⟩
          by_contra hnz
          have h1 : ∑ j : Fin d, v j * (eNZ k).1 j = 1 := zmod2_eq_one_of_ne_zero hnz
          rw [h1] at hne
          exact hne (zmod2_add_self 1)
        · rintro ⟨hv, h0⟩
          refine ⟨hv, ?_⟩
          rw [h0, add_zero]
          exact one_ne_zero
      rw [hfilt_eq, Finset.card_erase_of_mem (by simp), hall]
    refine ⟨∑ v ∈ Vnz, (1 / (2 ^ d - 1 : ℝ)) • (fun k : Fin (2 ^ d - 1) => if k ∈ I_of v then (1 : ℝ) else 0),
      ?_, ?_⟩
    · refine convex_convexHull ℝ _ |>.sum_mem (fun _ _ => by positivity) ?_ ?_
      · rw [Finset.sum_const, hVnz_card, nsmul_eq_mul]
        have hpow_ge : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        field_simp [ne_of_gt hVnz_pos]
      · intro v _
        exact subset_convexHull ℝ _ ⟨I_of v, hI_valid v, rfl⟩
    · intro k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_boole,
        hcount_k k]
      have hpow_ge : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      ring_nf
      exact le_rfl
  have hPbin_sub_Rlin : inst.P_bin ⊆ inst.R_lin := P_bin_sub_R_lin inst
  have hK_real_pos : (0 : ℝ) < (2 ^ d - 1 : ℝ) := by
    have : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    have : (1 : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast (by omega : 1 < 2 ^ d)
    linarith
  have hpow_sub : ((2 ^ d - 1 : ℕ) : ℝ) = (2 ^ d - 1 : ℝ) := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  refine ⟨hRlin_sum, ?_, ?_⟩
  · apply le_antisymm
    · exact csInf_le ⟨0, fun r hr => by
        have h := hRlin_sum _ hr
        have hsum : ∑ _k : Fin (2 ^ d - 1), r = (2 ^ d - 1 : ℝ) * r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpow_sub]
        rw [hsum] at h
        have hnum : (0 : ℝ) ≤ 2 ^ (d - 1) - 1 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by exact_mod_cast Nat.one_le_pow (d - 1) 2 (by norm_num)
          linarith
        nlinarith⟩ (hPbin_sub_Rlin hsym_ach)
    · refine le_csInf ⟨_, hPbin_sub_Rlin hsym_ach⟩ fun r hr => ?_
      have h := hRlin_sum _ hr
      have hsum : ∑ _k : Fin (2 ^ d - 1), r = (2 ^ d - 1 : ℝ) * r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpow_sub]
      rw [hsum] at h
      rw [div_le_iff₀ hK_real_pos]
      linarith
  · apply le_antisymm
    · exact csInf_le ⟨0, fun r hr => by
        have h := hRlin_sum _ (hPbin_sub_Rlin hr)
        have hsum : ∑ _k : Fin (2 ^ d - 1), r = (2 ^ d - 1 : ℝ) * r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpow_sub]
        rw [hsum] at h
        have hnum : (0 : ℝ) ≤ 2 ^ (d - 1) - 1 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by exact_mod_cast Nat.one_le_pow (d - 1) 2 (by norm_num)
          linarith
        nlinarith⟩ hsym_ach
    · refine le_csInf ⟨_, hsym_ach⟩ fun r hr => ?_
      have h := hRlin_sum _ (hPbin_sub_Rlin hr)
      have hsum : ∑ _k : Fin (2 ^ d - 1), r = (2 ^ d - 1 : ℝ) * r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpow_sub]
      rw [hsum] at h
      rw [div_le_iff₀ hK_real_pos]
      linarith

/-! ### Part 2: Theorem 2(c) — Hamming `[7, 4, 3]` Shannon Converse & 67-Subspace Ingleton Polymatroid -/

private lemma f2_basis_ext (x : Fin 3 → ZMod 2) (hx : x ≠ 0) :
    ∃ y z : Fin 3 → ZMod 2, y ≠ 0 ∧ z ≠ 0 ∧ y ≠ x ∧ z ≠ x ∧ z ≠ y ∧ z ≠ x + y := by
  -- Explicitly pick two standard basis vectors complementing the first nonzero coordinate of x!
  by_cases h0 : x 0 ≠ 0
  · refine ⟨![0, 1, 0], ![0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact one_ne_zero (congrFun h 1)
    · intro h; exact one_ne_zero (congrFun h 2)
    · intro h; exact h0 (congrFun h 0).symm
    · intro h; exact h0 (congrFun h 0).symm
    · intro h; exact one_ne_zero (congrFun h 1).symm
    · intro h; exact h0 (by simpa using (congrFun h 0).symm)
  · push Not at h0
    by_cases h1 : x 1 ≠ 0
    · refine ⟨![1, 0, 0], ![0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact one_ne_zero (congrFun h 0)
      · intro h; exact one_ne_zero (congrFun h 2)
      · intro h; exact h1 (congrFun h 1).symm
      · intro h; exact h1 (congrFun h 1).symm
      · intro h; exact one_ne_zero (congrFun h 0).symm
      · intro h; exact h1 (by simpa using (congrFun h 1).symm)
    · push Not at h1
      have h2 : x 2 ≠ 0 := by
        intro h2; apply hx; ext i; fin_cases i <;> assumption
      refine ⟨![1, 0, 0], ![0, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact one_ne_zero (congrFun h 0)
      · intro h; exact one_ne_zero (congrFun h 1)
      · intro h; exact h2 (congrFun h 2).symm
      · intro h; exact h2 (congrFun h 2).symm
      · intro h; exact one_ne_zero (congrFun h 0).symm
      · intro h; exact h2 (by simpa using (congrFun h 2).symm)

private lemma f2_six_others (x y z : Fin 3 → ZMod 2)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y) (hzyx : z ≠ x + y) :
    ({y, x + y, z, x + z, y + z, x + y + z} : Finset (Fin 3 → ZMod 2)) =
      ((Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0).erase x ∧
    y ≠ x + y ∧ y ≠ z ∧ y ≠ x + z ∧ y ≠ y + z ∧ y ≠ x + y + z ∧
    x + y ≠ z ∧ x + y ≠ x + z ∧ x + y ≠ y + z ∧ x + y ≠ x + y + z ∧
    z ≠ x + z ∧ z ≠ y + z ∧ z ≠ x + y + z ∧
    x + z ≠ y + z ∧ x + z ≠ x + y + z ∧ y + z ≠ x + y + z := by
  have hadd_self : ∀ u : Fin 3 → ZMod 2, u + u = 0 := fun u => by ext i; exact zmod2_add_self (u i)
  have hcancel : ∀ u v : Fin 3 → ZMod 2, u + v = 0 ↔ u = v := fun u v => by
    constructor
    · intro h; calc u = u + (v + v) := by rw [hadd_self, add_zero]
        _ = (u + v) + v := by rw [add_assoc]
        _ = v := by rw [h, zero_add]
    · rintro rfl; exact hadd_self u
  have hne_of_add : ∀ u v w : Fin 3 → ZMod 2, u = v + w → u + v = w := fun u v w h => by
    rw [h, add_comm v w, add_assoc, hadd_self, add_zero]
  have d12 : y ≠ x + y := fun h => hx (by
    have := hne_of_add y y x (by rw [add_comm]; exact h); rw [hadd_self] at this; exact this.symm)
  have d13 : y ≠ z := hzy.symm
  have d14 : y ≠ x + z := fun h => hzyx (by
    have := hne_of_add y x z h; rw [add_comm]; exact this.symm)
  have d15 : y ≠ y + z := fun h => hz (by
    have := hne_of_add y y z h; rw [hadd_self] at this; exact this.symm)
  have d16 : y ≠ x + y + z := fun h => hzx (by
    have h1 : y + y = x + z := by
      calc y + y = (x + y + z) + y := by rw [← h]
        _ = (y + y) + (x + z) := by abel
        _ = x + z := by rw [hadd_self, zero_add]
    rw [hadd_self] at h1
    exact ((hcancel x z).mp h1.symm).symm)
  have d23 : x + y ≠ z := hzyx.symm
  have d24 : x + y ≠ x + z := fun h => hzy (by
    have := hne_of_add (x + y) x z h; rw [add_comm x y, add_assoc, hadd_self, add_zero] at this; exact this.symm)
  have d25 : x + y ≠ y + z := fun h => hzx (by
    have h1 : x = z := by
      calc x = (x + y) + y := by rw [add_assoc, hadd_self, add_zero]
        _ = (y + z) + y := by rw [h]
        _ = (y + y) + z := by abel
        _ = z := by rw [hadd_self, zero_add]
    exact h1.symm)
  have d26 : x + y ≠ x + y + z := fun h => hz (by
    have := hne_of_add (x + y) (x + y) z h; rw [hadd_self] at this; exact this.symm)
  have d34 : z ≠ x + z := fun h => hx (by
    have := hne_of_add z z x (by rw [add_comm]; exact h); rw [hadd_self] at this; exact this.symm)
  have d35 : z ≠ y + z := fun h => hy (by
    have := hne_of_add z z y (by rw [add_comm]; exact h); rw [hadd_self] at this; exact this.symm)
  have d36 : z ≠ x + y + z := fun h => hyx (by
    have := hne_of_add z z (x + y) (by rw [add_comm]; exact h); rw [hadd_self] at this
    exact ((hcancel x y).mp this.symm).symm)
  have d45 : x + z ≠ y + z := fun h => hyx (by
    have h1 : x = y := by
      calc x = (x + z) + z := by rw [add_assoc, hadd_self, add_zero]
        _ = (y + z) + z := by rw [h]
        _ = y := by rw [add_assoc, hadd_self, add_zero]
    exact h1.symm)
  have d46 : x + z ≠ x + y + z := fun h => hy (by
    have h1 : (x + z) + (x + z) = y := by
      calc (x + z) + (x + z) = (x + y + z) + (x + z) := by rw [← h]
        _ = (x + x) + (z + z) + y := by abel
        _ = y := by rw [hadd_self, hadd_self, zero_add, zero_add]
    rw [hadd_self] at h1; exact h1.symm)
  have d56 : y + z ≠ x + y + z := fun h => hx (by
    have h1 : (y + z) + (y + z) = x := by
      calc (y + z) + (y + z) = (x + y + z) + (y + z) := by rw [← h]
        _ = (y + y) + (z + z) + x := by abel
        _ = x := by rw [hadd_self, hadd_self, zero_add, zero_add]
    rw [hadd_self] at h1; exact h1.symm)
  refine ⟨?_, d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hyx, hy⟩
    · exact ⟨fun h => hy (by have := hne_of_add x x y h.symm; rw [hadd_self] at this; exact this.symm),
        fun h => hyx ((hcancel x y).mp h).symm⟩
    · exact ⟨hzx, hz⟩
    · exact ⟨fun h => hz (by have := hne_of_add x x z h.symm; rw [hadd_self] at this; exact this.symm),
        fun h => hzx ((hcancel x z).mp h).symm⟩
    · exact ⟨fun h => hzyx (by have := hne_of_add x y z h.symm; exact this.symm),
        fun h => hzy ((hcancel y z).mp h).symm⟩
    · exact ⟨fun h => hzy (by
        have h1 : y + z = 0 := by
          calc y + z = (x + x) + (y + z) := by rw [hadd_self, zero_add]
            _ = (x + y + z) + x := by abel
            _ = x + x := by rw [h]
            _ = 0 := hadd_self x
        exact ((hcancel y z).mp h1).symm),
        fun h => hzyx ((hcancel (x + y) z).mp h).symm⟩
  · have hcard6 : ({y, x + y, z, x + z, y + z, x + y + z} : Finset (Fin 3 → ZMod 2)).card = 6 := by
      simp [Finset.card_insert_of_notMem, d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56]
    have hcard_rhs : (((Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0).erase x).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [Fintype.card_pi, ZMod.card]
    omega

private lemma f2_nz_card : ((Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0).card = 7 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [Fintype.card_pi, ZMod.card]

set_option maxHeartbeats 400000 in
/-- **Theorem 2(c), Eq. (8) — Hamming `[7, 4, 3]` 4-Line Shannon Converse:**
For any deterministic section `S_b = U + b · F(U)` (`b ∈ 𝔽₂³ \ {0}`) at blocklength `L`
(with `U` uniform on `𝔽₂^L`), every `b₀ ∈ 𝔽₂³ \ {0}` satisfies
`2 H_2(S_{b₀}) + ∑_{b ≠ b₀} H_2(S_b) ≥ 3 L`, whence `∑_{b ≠ 0} H_2(S_b) / L ≥ 21 / 8`. -/
theorem thm_binary_msz_c_shannon_section {L : ℕ} (hL : 0 < L)
    (F : (Fin L → ZMod 2) → (Fin 3 → Fin L → ZMod 2)) :
    let P := ProbDist.uniform (α := Fin L → ZMod 2)
    let S : (Fin 3 → ZMod 2) → (Fin L → ZMod 2) → (Fin L → ZMod 2) :=
      fun b u l => u l + ∑ j : Fin 3, b j * F u j l
    (∀ b₀ : Fin 3 → ZMod 2, b₀ ≠ 0 →
      2 * H2 P (S b₀) +
        ∑ b ∈ ((Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0).erase b₀, H2 P (S b) ≥
        3 * (L : ℝ)) ∧
    ((21 : ℝ) / 8 ≤ (∑ b ∈ (Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0, H2 P (S b)) / (L : ℝ)) := by
  intro P S
  have hHU : H2 P (id : (Fin L → ZMod 2) → (Fin L → ZMod 2)) = (L : ℝ) := by
    rw [H2_uniform]
    have hcard : (Fintype.card (Fin L → ZMod 2) : ℝ) = (2 : ℝ) ^ L := by
      simp [Fintype.card_pi, ZMod.card]
    unfold log2
    rw [hcard, Real.log_pow, mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
  have hmain : ∀ b₀ : Fin 3 → ZMod 2, b₀ ≠ 0 →
      2 * H2 P (S b₀) +
        ∑ b ∈ ((Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0).erase b₀, H2 P (S b) ≥
        3 * (L : ℝ) := by
    intro b₀ hb₀
    obtain ⟨b₁, b₂, hb₁, hb₂, h10, h20, h21, h201⟩ := f2_basis_ext b₀ hb₀
    let e1 := b₁
    let e2 := b₀ + b₁
    let e3 := b₂
    let e4 := b₀ + b₂
    let e5 := b₁ + b₂
    let e6 := b₀ + b₁ + b₂
    rcases f2_six_others b₀ b₁ b₂ hb₀ hb₁ hb₂ h10 h20 h21 h201 with
      ⟨hset6, d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩
    let F0 : (Fin L → ZMod 2) → (Fin L → ZMod 2) := fun u l => ∑ j : Fin 3, b₀ j * F u j l
    have hpair1 : ∀ u, (fun l => S e1 u l + S e2 u l) = F0 u := by
      intro u; ext l
      simp only [S, F0, e1, e2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have h1 : ∀ a b c : ZMod 2, (a + b) + (a + (c + b)) = c := fun a b c => by
        calc (a + b) + (a + (c + b)) = (a + a) + (b + b) + c := by ring
          _ = c := by rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]
      exact h1 _ _ _
    have hpair2 : ∀ u, (fun l => S e3 u l + S e4 u l) = F0 u := by
      intro u; ext l
      simp only [S, F0, e3, e4, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have h1 : ∀ a b c : ZMod 2, (a + b) + (a + (c + b)) = c := fun a b c => by
        calc (a + b) + (a + (c + b)) = (a + a) + (b + b) + c := by ring
          _ = c := by rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]
      exact h1 _ _ _
    have hpair3 : ∀ u, (fun l => S e5 u l + S e6 u l) = F0 u := by
      intro u; ext l
      simp only [S, F0, e5, e6, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have h1 : ∀ a b c d : ZMod 2, (a + (b + c)) + (a + ((d + b) + c)) = d := fun a b c d => by
        calc (a + (b + c)) + (a + ((d + b) + c)) = (a + a) + ((b + b) + ((c + c) + d)) := by ring
          _ = d := by rw [zmod2_add_self, zmod2_add_self, zmod2_add_self, zero_add, zero_add, zero_add]
      exact h1 (u l) (∑ j : Fin 3, b₁ j * F u j l) (∑ j : Fin 3, b₂ j * F u j l) (∑ j : Fin 3, b₀ j * F u j l)
    have hrecU : ∀ u, (fun l => S e1 u l + S e3 u l + S e5 u l) = u := by
      intro u; ext l
      simp only [S, e1, e3, e5, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have h1 : ∀ a b c : ZMod 2, (a + b) + (a + c) + (a + (b + c)) = a := fun a b c => by
        calc (a + b) + (a + c) + (a + (b + c)) = (a + a) + ((b + b) + ((c + c) + a)) := by ring
          _ = a := by rw [zmod2_add_self, zmod2_add_self, zmod2_add_self, zero_add, zero_add, zero_add]
      exact h1 (u l) (∑ j : Fin 3, b₁ j * F u j l) (∑ j : Fin 3, b₂ j * F u j l)
    have hrecU0 : ∀ u, (fun l => F0 u l + S b₀ u l) = u := by
      intro u; ext l
      simp only [S, F0]
      have h1 : ∀ a b : ZMod 2, b + (a + b) = a := fun a b => by
        calc b + (a + b) = (b + b) + a := by ring
          _ = a := by rw [zmod2_add_self, zero_add]
      exact h1 _ _
    set X12 : (Fin L → ZMod 2) → (Fin L → ZMod 2) × (Fin L → ZMod 2) := fun u => (S e1 u, S e2 u)
    set X34 : (Fin L → ZMod 2) → (Fin L → ZMod 2) × (Fin L → ZMod 2) := fun u => (S e3 u, S e4 u)
    set X56 : (Fin L → ZMod 2) → (Fin L → ZMod 2) × (Fin L → ZMod 2) := fun u => (S e5 u, S e6 u)
    set X1234 : (Fin L → ZMod 2) → _ := fun u => (X12 u, X34 u)
    have hsub1 : H2 P X12 + H2 P X34 ≥ H2 P F0 + H2 P X1234 := by
      have h := H2_submod P X12 X34 F0
      have hX : H2 P (fun u => (X12 u, F0 u)) = H2 P X12 := by
        apply le_antisymm
        · have heq : (fun u => (X12 u, F0 u)) =
              (fun p : (Fin L → ZMod 2) × (Fin L → ZMod 2) => (p, fun l => p.1 l + p.2 l)) ∘ X12 := by
            ext u <;> simp [X12, hpair1 u]
          rw [heq]; exact H2_map_le P X12 _
        · exact H2_map_le P (fun u => (X12 u, F0 u)) Prod.fst
      have hY : H2 P (fun u => (X34 u, F0 u)) = H2 P X34 := by
        apply le_antisymm
        · have heq : (fun u => (X34 u, F0 u)) =
              (fun p : (Fin L → ZMod 2) × (Fin L → ZMod 2) => (p, fun l => p.1 l + p.2 l)) ∘ X34 := by
            ext u <;> simp [X34, hpair2 u]
          rw [heq]; exact H2_map_le P X34 _
        · exact H2_map_le P (fun u => (X34 u, F0 u)) Prod.fst
      have hXY : H2 P X1234 ≤ H2 P (fun u => (X12 u, X34 u, F0 u)) :=
        H2_map_le P (fun u => (X12 u, X34 u, F0 u)) (fun t => (t.1, t.2.1))
      linarith
    have hsub2 : H2 P X1234 + H2 P X56 ≥ H2 P F0 + H2 P (fun u => (X1234 u, X56 u)) := by
      have h := H2_submod P X1234 X56 F0
      have hX : H2 P (fun u => (X1234 u, F0 u)) = H2 P X1234 := by
        apply le_antisymm
        · have heq : (fun u => (X1234 u, F0 u)) =
              (fun p => (p, fun l => p.1.1 l + p.1.2 l)) ∘ X1234 := by
            ext u <;> simp [X1234, X12, hpair1 u]
          rw [heq]; exact H2_map_le P X1234 _
        · exact H2_map_le P (fun u => (X1234 u, F0 u)) Prod.fst
      have hY : H2 P (fun u => (X56 u, F0 u)) = H2 P X56 := by
        apply le_antisymm
        · have heq : (fun u => (X56 u, F0 u)) =
              (fun p : (Fin L → ZMod 2) × (Fin L → ZMod 2) => (p, fun l => p.1 l + p.2 l)) ∘ X56 := by
            ext u <;> simp [X56, hpair3 u]
          rw [heq]; exact H2_map_le P X56 _
        · exact H2_map_le P (fun u => (X56 u, F0 u)) Prod.fst
      have hXY : H2 P (fun u => (X1234 u, X56 u)) ≤ H2 P (fun u => (X1234 u, X56 u, F0 u)) :=
        H2_map_le P (fun u => (X1234 u, X56 u, F0 u)) (fun t => (t.1, t.2.1))
      linarith
    have hall_ge_L : (L : ℝ) ≤ H2 P (fun u => (X1234 u, X56 u)) := by
      rw [← hHU]
      have hcomp : (id : (Fin L → ZMod 2) → (Fin L → ZMod 2)) =
          (fun t => fun l => t.1.1.1 l + t.1.2.1 l + t.2.1 l) ∘ (fun u => (X1234 u, X56 u)) := by
        ext u l; exact (congrFun (hrecU u) l).symm
      rw [hcomp]
      exact H2_map_le P (fun u => (X1234 u, X56 u)) (fun t l => t.1.1.1 l + t.1.2.1 l + t.2.1 l)
    have hF0_ge : (L : ℝ) ≤ H2 P F0 + H2 P (S b₀) := by
      rw [← hHU]
      have h1 : H2 P (id : (Fin L → ZMod 2) → (Fin L → ZMod 2)) ≤ H2 P (fun u => (F0 u, S b₀ u)) := by
        have hcomp : (id : (Fin L → ZMod 2) → (Fin L → ZMod 2)) =
            (fun p : (Fin L → ZMod 2) × (Fin L → ZMod 2) => fun l => p.1 l + p.2 l) ∘
              (fun u => (F0 u, S b₀ u)) := by
          ext u l; exact (congrFun (hrecU0 u) l).symm
        rw [hcomp]
        exact H2_map_le P (fun u => (F0 u, S b₀ u)) (fun p l => p.1 l + p.2 l)
      exact h1.trans (H2_pair_le_add P F0 (S b₀))
    have hp1 : H2 P X12 ≤ H2 P (S e1) + H2 P (S e2) := H2_pair_le_add P (S e1) (S e2)
    have hp2 : H2 P X34 ≤ H2 P (S e3) + H2 P (S e4) := H2_pair_le_add P (S e3) (S e4)
    have hp3 : H2 P X56 ≤ H2 P (S e5) + H2 P (S e6) := H2_pair_le_add P (S e5) (S e6)
    have hsum6 : ∑ b ∈ ((Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0).erase b₀, H2 P (S b) =
        H2 P (S e1) + H2 P (S e2) + H2 P (S e3) + H2 P (S e4) + H2 P (S e5) + H2 P (S e6) := by
      rw [← hset6]
      dsimp only [e1, e2, e3, e4, e5, e6]
      rw [Finset.sum_insert (by simp [d12, d13, d14, d15, d16]),
          Finset.sum_insert (by simp [d23, d24, d25, d26]),
          Finset.sum_insert (by simp [d34, d35, d36]),
          Finset.sum_insert (by simp [d45, d46]),
          Finset.sum_insert (by simp [d56]),
          Finset.sum_singleton]
      ring
    linarith
  refine ⟨hmain, ?_⟩
  set NZ : Finset (Fin 3 → ZMod 2) := Finset.univ.erase 0
  have hNZ_card : NZ.card = 7 := f2_nz_card
  have hsum7 : ∑ b₀ ∈ NZ,
      (2 * H2 P (S b₀) + ∑ b ∈ NZ.erase b₀, H2 P (S b)) =
      8 * ∑ b ∈ NZ, H2 P (S b) := by
    have hinner : ∀ b₀ ∈ NZ,
        2 * H2 P (S b₀) + ∑ b ∈ NZ.erase b₀, H2 P (S b) =
          H2 P (S b₀) + ∑ b ∈ NZ, H2 P (S b) := by
      intro b₀ hb₀
      have := Finset.add_sum_erase NZ (fun b => H2 P (S b)) hb₀
      linarith
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, hNZ_card,
      nsmul_eq_mul]
    ring
  have hge21 : 21 * (L : ℝ) ≤ 8 * ∑ b ∈ NZ, H2 P (S b) := by
    rw [← hsum7]
    calc 21 * (L : ℝ) = ∑ _b₀ ∈ NZ, (3 * (L : ℝ)) := by
          rw [Finset.sum_const, hNZ_card, nsmul_eq_mul]; ring
      _ ≤ ∑ b₀ ∈ NZ, (2 * H2 P (S b₀) + ∑ b ∈ NZ.erase b₀, H2 P (S b)) :=
          Finset.sum_le_sum fun b₀ hb₀ => hmain b₀ (Finset.mem_erase.mp hb₀).1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [le_div_iff₀ hL_pos]
  linarith

/-! ### Part 3: Theorem 2(c) — 67-Subspace `GL_3(𝔽₂)`-Invariant Ingleton Polymatroid -/

/-- Encode a vector `v : Fin 4 → ZMod 2` as a 4-bit natural number (`bit 3 = v 0`, `bits 2..0 = v 1, v 2, v 3`). -/
def vec4ToNat (v : Fin 4 → ZMod 2) : Nat :=
  (v 0).val * 8 + (v 3).val * 4 + (v 2).val * 2 + (v 1).val

private lemma vec4ToNat_lt (v : Fin 4 → ZMod 2) : vec4ToNat v < 16 := by
  unfold vec4ToNat
  have h0 : (v 0).val < 2 := ZMod.val_lt (v 0)
  have h1 : (v 1).val < 2 := ZMod.val_lt (v 1)
  have h2 : (v 2).val < 2 := ZMod.val_lt (v 2)
  have h3 : (v 3).val < 2 := ZMod.val_lt (v 3)
  omega

open Classical in
/-- The `GL_3(𝔽₂)`-invariant rational polymatroid `h : Submodule (ZMod 2) (Fin 4 → ZMod 2) → ℚ`
of Theorem 2(c) (where `e₀ = (1, 0, 0, 0)` represents `U` and `{v : v 0 = 0}` represents `F`). -/
noncomputable def hamming67H (V : Submodule (ZMod 2) (Fin 4 → ZMod 2)) : ℚ :=
  let eU : Fin 4 → ZMod 2 := fun i => if i = 0 then 1 else 0
  let Fsub : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
    { carrier := {v | v 0 = 0}
      add_mem' := fun {a b} ha hb => by change a 0 + b 0 = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {x} ha => by change c * x 0 = 0; rw [ha, mul_zero] }
  match Module.finrank (ZMod 2) V with
  | 0 => 0
  | 1 => if eU ∈ V then 1 else if V ≤ Fsub then 5 / 8 else 3 / 8
  | 2 => if eU ∈ V then 1 else if V ≤ Fsub then 7 / 8 else 3 / 4
  | 3 => if eU ∉ V ∧ V ≠ Fsub then 7 / 8 else 1
  | _ => 1

private lemma hasBit_eq_testBit (n y : Nat) : (((n >>> y) &&& 1) != 0) = n.testBit y := by
  rw [Nat.testBit, Nat.and_one_is_mod]
  by_cases h : (n >>> y) % 2 = 0
  · simp [h]
  · have hlt : (n >>> y) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have h1 : (n >>> y) % 2 = 1 := by omega
    simp [h1]

private lemma bit_or_one_shift (acc k y : Nat) (hy : y < 16) (hk : k < 16) :
    (((acc ||| (1 <<< k)) >>> y) &&& 1 != 0) = (((acc >>> y) &&& 1 != 0) || (k == y)) := by
  rw [hasBit_eq_testBit, hasBit_eq_testBit, Nat.testBit_or]
  have h3 : ((1 <<< k).testBit y) = (k == y) := by
    have : ∀ a b : Fin 16, ((1 <<< a.val).testBit b.val) = (a.val == b.val) := by decide
    exact this ⟨k, hk⟩ ⟨y, hy⟩
  rw [h3]

private lemma bit_and_mask (u v z : Nat) :
    (((u &&& v) >>> z) &&& 1 != 0) = (((u >>> z) &&& 1 != 0) && ((v >>> z) &&& 1 != 0)) := by
  rw [hasBit_eq_testBit, hasBit_eq_testBit, hasBit_eq_testBit, Nat.testBit_and]

private lemma nat_eq_of_low16_bits (m₁ m₂ : Nat) (h1 : m₁ < 65536) (h2 : m₂ < 65536)
    (hall : ∀ x < 16, ((m₁ >>> x) &&& 1 != 0) = ((m₂ >>> x) &&& 1 != 0)) : m₁ = m₂ := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16
  · have h := hall i hi
    rwa [hasBit_eq_testBit, hasBit_eq_testBit] at h
  · have hpow : 65536 ≤ 2 ^ i := by
      have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 hpow)]

private def fGL3 (m0 m1 m2 x : Nat) : Nat :=
  (x &&& 8) ||| BinaryMSZCert.applyA m0 m1 m2 (x &&& 7)

private lemma list_all_range {n : Nat} {p : Nat → Bool}
    (h : (List.range n).all p = true) (i : Nat) (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

private lemma fGL3_decide_ok :
    (List.range 8).all (fun m0 => (List.range 8).all (fun m1 =>
      (List.range 8).all (fun m2 =>
        if BinaryMSZCert.isGL3 m0 m1 m2 then
          (fGL3 m0 m1 m2 0 == 0) && (fGL3 m0 m1 m2 8 == 8) &&
          (List.range 16).all (fun x =>
            fGL3 m0 m1 m2 x < 16 &&
            ((fGL3 m0 m1 m2 x < 8) == (x < 8)) &&
            (List.range 16).all (fun y =>
              (fGL3 m0 m1 m2 (x ^^^ y) == (fGL3 m0 m1 m2 x ^^^ fGL3 m0 m1 m2 y)) &&
              ((fGL3 m0 m1 m2 x != fGL3 m0 m1 m2 y) || (x == y))))
        else true))) = true := by decide

private lemma fGL3_props {m0 m1 m2 : Nat} (hgl : BinaryMSZCert.isGL3 m0 m1 m2 = true) :
    (∀ x < 16, fGL3 m0 m1 m2 x < 16) ∧
    (∀ x < 16, ∀ y < 16, fGL3 m0 m1 m2 (x ^^^ y) = (fGL3 m0 m1 m2 x ^^^ fGL3 m0 m1 m2 y)) ∧
    (∀ x < 16, ∀ y < 16, fGL3 m0 m1 m2 x = fGL3 m0 m1 m2 y → x = y) ∧
    (fGL3 m0 m1 m2 0 = 0) ∧ (fGL3 m0 m1 m2 8 = 8) ∧
    (∀ x < 16, (fGL3 m0 m1 m2 x < 8) ↔ (x < 8)) := by
  have hm_lt : m0 < 8 ∧ m1 < 8 ∧ m2 < 8 := by
    unfold BinaryMSZCert.isGL3 at hgl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgl
    exact ⟨hgl.1.1.1.1.1.1.1.1.2, hgl.1.1.1.1.1.1.2, hgl.1.1.1.1.2⟩
  have h := list_all_range (list_all_range (list_all_range fGL3_decide_ok m0 hm_lt.1) m1 hm_lt.2.1) m2 hm_lt.2.2
  simp only [hgl, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_, fun x hx y hy heq => ?_, h.1.1, h.1.2, fun x hx => ?_⟩
  · have hx' := list_all_range h.2 x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'; exact hx'.1.1
  · have hx' := list_all_range h.2 x hx
    simp only [Bool.and_eq_true] at hx'
    have hy' := list_all_range hx'.2 y hy
    simp only [Bool.and_eq_true, beq_iff_eq] at hy'; exact hy'.1
  · have hx' := list_all_range h.2 x hx
    simp only [Bool.and_eq_true] at hx'
    have hy' := list_all_range hx'.2 y hy
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hy'
    rcases hy'.2 with hne | heq'
    · exact absurd heq hne
    · exact heq'
  · have hx' := list_all_range h.2 x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at hx'; exact hx'.1.2

private lemma span3_in_subs67_ok :
    (List.range 16).all (fun a => (List.range 16).all (fun b =>
      (List.range 16).all (fun c =>
        let ma := 1 ||| (1 <<< a)
        let mb := 1 ||| (1 <<< b)
        let mc := 1 ||| (1 <<< c)
        let sp := BinaryMSZCert.joinMask (BinaryMSZCert.joinMask ma mb) mc
        BinaryMSZCert.subs67.contains sp))) = true := by decide

private lemma actSubMask_bit {m0 m1 m2 : Nat} (hgl : BinaryMSZCert.isGL3 m0 m1 m2 = true)
    (m y : Nat) (hy : y < 16) :
    (((BinaryMSZCert.actSubMask m0 m1 m2 m >>> y) &&& 1 != 0) = true ↔
      ∃ x < 16, ((m >>> x) &&& 1 != 0) = true ∧ fGL3 m0 m1 m2 x = y) := by
  have hfp := fGL3_props hgl
  unfold BinaryMSZCert.actSubMask
  have hfold : ∀ (l : List Nat) (acc : Nat), (∀ x ∈ l, x < 16) →
      (((l.foldl (fun a x => if (m >>> x) &&& 1 != 0 then a ||| (1 <<< fGL3 m0 m1 m2 x) else a) acc >>> y) &&& 1 != 0) = true ↔
        (((acc >>> y) &&& 1 != 0) = true ∨ ∃ x ∈ l, ((m >>> x) &&& 1 != 0) = true ∧ fGL3 m0 m1 m2 x = y)) := by
    intro l; induction l with
    | nil => intro acc _; simp
    | cons a t ih =>
      intro acc hl
      simp only [List.foldl_cons]
      rw [ih _ (fun x hx => hl x (List.mem_cons_of_mem a hx))]
      have ha : a < 16 := hl a List.mem_cons_self
      by_cases hm : ((m >>> a) &&& 1 != 0) = true
      · rw [if_pos hm, bit_or_one_shift acc (fGL3 m0 m1 m2 a) y hy (hfp.1 a ha)]
        simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
        constructor
        · rintro ((hacc | hfa) | ⟨x, hx, hmx, hfx⟩)
          · left; exact hacc
          · right; exact ⟨a, Or.inl rfl, hm, hfa⟩
          · right; exact ⟨x, Or.inr hx, hmx, hfx⟩
        · rintro (hacc | ⟨x, rfl | hx, hmx, hfx⟩)
          · left; left; exact hacc
          · left; right; exact hfx
          · right; exact ⟨x, hx, hmx, hfx⟩
      · rw [if_neg hm]
        simp only [List.mem_cons]
        constructor
        · rintro (hacc | ⟨x, hx, hmx, hfx⟩)
          · left; exact hacc
          · right; exact ⟨x, Or.inr hx, hmx, hfx⟩
        · rintro (hacc | ⟨x, rfl | hx, hmx, hfx⟩)
          · left; exact hacc
          · exact absurd hmx hm
          · right; exact ⟨x, hx, hmx, hfx⟩
  have := hfold (List.range 16) 0 (fun x hx => List.mem_range.mp hx)
  simpa [fGL3, List.mem_range] using this

private lemma joinMask_bit (m₁ m₂ z : Nat) (hz : z < 16) :
    (((BinaryMSZCert.joinMask m₁ m₂ >>> z) &&& 1 != 0) = true ↔
      ∃ a < 16, ∃ b < 16, ((m₁ >>> a) &&& 1 != 0) = true ∧
        ((m₂ >>> b) &&& 1 != 0) = true ∧ (a ^^^ b) = z) := by
  unfold BinaryMSZCert.joinMask
  have hinner : ∀ (l : List Nat) (a acc : Nat), a < 16 → (∀ b ∈ l, b < 16) →
      (((l.foldl (fun a2 b => if (m₂ >>> b) &&& 1 != 0 then a2 ||| (1 <<< (a ^^^ b)) else a2) acc >>> z) &&& 1 != 0) = true ↔
        (((acc >>> z) &&& 1 != 0) = true ∨ ∃ b ∈ l, ((m₂ >>> b) &&& 1 != 0) = true ∧ (a ^^^ b) = z)) := by
    intro l a; induction l with
    | nil => intro acc _ _; simp
    | cons b t ih =>
      intro acc ha hl
      simp only [List.foldl_cons]
      rw [ih _ ha (fun x hx => hl x (List.mem_cons_of_mem b hx))]
      have hb : b < 16 := hl b List.mem_cons_self
      have hxor_lt : a ^^^ b < 16 := by
        have : ∀ x y : Fin 16, x.val ^^^ y.val < 16 := by decide
        exact this ⟨a, ha⟩ ⟨b, hb⟩
      by_cases hmb : ((m₂ >>> b) &&& 1 != 0) = true
      · rw [if_pos hmb, bit_or_one_shift acc (a ^^^ b) z hz hxor_lt]
        simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
        constructor
        · rintro ((hacc | hfa) | ⟨x, hx, hmx, hfx⟩)
          · left; exact hacc
          · right; exact ⟨b, Or.inl rfl, hmb, hfa⟩
          · right; exact ⟨x, Or.inr hx, hmx, hfx⟩
        · rintro (hacc | ⟨x, rfl | hx, hmx, hfx⟩)
          · left; left; exact hacc
          · left; right; exact hfx
          · right; exact ⟨x, hx, hmx, hfx⟩
      · rw [if_neg hmb]
        simp only [List.mem_cons]
        constructor
        · rintro (hacc | ⟨x, hx, hmx, hfx⟩)
          · left; exact hacc
          · right; exact ⟨x, Or.inr hx, hmx, hfx⟩
        · rintro (hacc | ⟨x, rfl | hx, hmx, hfx⟩)
          · left; exact hacc
          · exact absurd hmx hmb
          · right; exact ⟨x, hx, hmx, hfx⟩
  have houter : ∀ (l : List Nat) (acc : Nat), (∀ a ∈ l, a < 16) →
      (((l.foldl (fun acc a => if (m₁ >>> a) &&& 1 != 0 then
          (List.range 16).foldl (fun a2 b => if (m₂ >>> b) &&& 1 != 0 then a2 ||| (1 <<< (a ^^^ b)) else a2) acc
        else acc) acc >>> z) &&& 1 != 0) = true ↔
        (((acc >>> z) &&& 1 != 0) = true ∨
          ∃ a ∈ l, ∃ b < 16, ((m₁ >>> a) &&& 1 != 0) = true ∧ ((m₂ >>> b) &&& 1 != 0) = true ∧ (a ^^^ b) = z)) := by
    intro l; induction l with
    | nil => intro acc _; simp
    | cons a t ih =>
      intro acc hl
      simp only [List.foldl_cons]
      rw [ih _ (fun x hx => hl x (List.mem_cons_of_mem a hx))]
      have ha : a < 16 := hl a List.mem_cons_self
      by_cases hma : ((m₁ >>> a) &&& 1 != 0) = true
      · rw [if_pos hma, hinner (List.range 16) a acc ha (fun b hb => List.mem_range.mp hb)]
        simp only [List.mem_range, List.mem_cons]
        constructor
        · rintro ((hacc | ⟨b, hb, hmb, hxor⟩) | ⟨x, hx, b, hb, hmx, hmb, hxor⟩)
          · left; exact hacc
          · right; exact ⟨a, Or.inl rfl, b, hb, hma, hmb, hxor⟩
          · right; exact ⟨x, Or.inr hx, b, hb, hmx, hmb, hxor⟩
        · rintro (hacc | ⟨x, rfl | hx, b, hb, hmx, hmb, hxor⟩)
          · left; left; exact hacc
          · left; right; exact ⟨b, hb, hmb, hxor⟩
          · right; exact ⟨x, hx, b, hb, hmx, hmb, hxor⟩
      · rw [if_neg hma]
        simp only [List.mem_cons]
        constructor
        · rintro (hacc | ⟨x, hx, b, hb, hmx, hmb, hxor⟩)
          · left; exact hacc
          · right; exact ⟨x, Or.inr hx, b, hb, hmx, hmb, hxor⟩
        · rintro (hacc | ⟨x, rfl | hx, b, hb, hmx, hmb, hxor⟩)
          · left; exact hacc
          · exact absurd hmx hma
          · right; exact ⟨x, hx, b, hb, hmx, hmb, hxor⟩
  have := houter (List.range 16) 0 (fun a ha => List.mem_range.mp ha)
  simpa [List.mem_range] using this

private lemma actSubMask_lt {m0 m1 m2 : Nat} (hgl : BinaryMSZCert.isGL3 m0 m1 m2 = true) (m : Nat) :
    BinaryMSZCert.actSubMask m0 m1 m2 m < 65536 := by
  have hfp := fGL3_props hgl
  unfold BinaryMSZCert.actSubMask
  have hfold : ∀ (l : List Nat) (acc : Nat), acc < 2 ^ 16 → (∀ x ∈ l, x < 16) →
      l.foldl (fun a x => if (m >>> x) &&& 1 != 0 then a ||| (1 <<< fGL3 m0 m1 m2 x) else a) acc < 2 ^ 16 := by
    intro l; induction l with
    | nil => intro acc hacc _; exact hacc
    | cons a t ih =>
      intro acc hacc hl
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun x hx => hl x (List.mem_cons_of_mem a hx))
      split_ifs
      · have hlt : 1 <<< fGL3 m0 m1 m2 a < 2 ^ 16 := by
          have := hfp.1 a (hl a List.mem_cons_self)
          have : ∀ k : Fin 16, 1 <<< k.val < 2 ^ 16 := by decide
          exact this ⟨_, ‹_›⟩
        exact Nat.or_lt_two_pow hacc hlt
      · exact hacc
  exact hfold (List.range 16) 0 (by norm_num) (fun x hx => List.mem_range.mp hx)

private lemma joinMask_lt (m₁ m₂ : Nat) : BinaryMSZCert.joinMask m₁ m₂ < 65536 := by
  unfold BinaryMSZCert.joinMask
  have hinner : ∀ (l : List Nat) (a acc : Nat), a < 16 → acc < 2 ^ 16 → (∀ b ∈ l, b < 16) →
      l.foldl (fun a2 b => if (m₂ >>> b) &&& 1 != 0 then a2 ||| (1 <<< (a ^^^ b)) else a2) acc < 2 ^ 16 := by
    intro l a; induction l with
    | nil => intro acc _ hacc _; exact hacc
    | cons b t ih =>
      intro acc ha hacc hl
      simp only [List.foldl_cons]
      refine ih _ ha ?_ (fun x hx => hl x (List.mem_cons_of_mem b hx))
      split_ifs
      · have hlt : 1 <<< (a ^^^ b) < 2 ^ 16 := by
          have : ∀ x y : Fin 16, 1 <<< (x.val ^^^ y.val) < 2 ^ 16 := by decide
          exact this ⟨a, ha⟩ ⟨b, hl b List.mem_cons_self⟩
        exact Nat.or_lt_two_pow hacc hlt
      · exact hacc
  have houter : ∀ (l : List Nat) (acc : Nat), acc < 65536 → (∀ a ∈ l, a < 16) →
      l.foldl (fun acc a => if (m₁ >>> a) &&& 1 != 0 then
          (List.range 16).foldl (fun a2 b => if (m₂ >>> b) &&& 1 != 0 then a2 ||| (1 <<< (a ^^^ b)) else a2) acc
        else acc) acc < 65536 := by
    intro l; induction l with
    | nil => intro acc hacc _; exact hacc
    | cons a t ih =>
      intro acc hacc hl
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun x hx => hl x (List.mem_cons_of_mem a hx))
      split_ifs
      · exact hinner (List.range 16) a acc (hl a List.mem_cons_self) hacc (fun b hb => List.mem_range.mp hb)
      · exact hacc
  exact houter (List.range 16) 0 (by norm_num) (fun a ha => List.mem_range.mp ha)

private lemma actSubMask_join {m0 m1 m2 : Nat} (hgl : BinaryMSZCert.isGL3 m0 m1 m2 = true)
    (m₁ m₂ : Nat) :
    BinaryMSZCert.actSubMask m0 m1 m2 (BinaryMSZCert.joinMask m₁ m₂) =
      BinaryMSZCert.joinMask (BinaryMSZCert.actSubMask m0 m1 m2 m₁)
        (BinaryMSZCert.actSubMask m0 m1 m2 m₂) := by
  have hfp := fGL3_props hgl
  apply nat_eq_of_low16_bits _ _ (actSubMask_lt hgl _) (joinMask_lt _ _)
  intro z hz
  rw [Bool.eq_iff_iff, actSubMask_bit hgl _ z hz, joinMask_bit _ _ z hz]
  constructor
  · rintro ⟨x, hx, hxj, rfl⟩
    rw [joinMask_bit m₁ m₂ x hx] at hxj
    rcases hxj with ⟨a, ha, b, hb, hma, hmb, rfl⟩
    refine ⟨fGL3 m0 m1 m2 a, hfp.1 a ha, fGL3 m0 m1 m2 b, hfp.1 b hb,
      (actSubMask_bit hgl m₁ _ (hfp.1 a ha)).mpr ⟨a, ha, hma, rfl⟩,
      (actSubMask_bit hgl m₂ _ (hfp.1 b hb)).mpr ⟨b, hb, hmb, rfl⟩,
      (hfp.2.1 a ha b hb).symm⟩
  · rintro ⟨fa, hfa, fb, hfb, hma, hmb, rfl⟩
    rw [actSubMask_bit hgl m₁ fa hfa] at hma
    rw [actSubMask_bit hgl m₂ fb hfb] at hmb
    rcases hma with ⟨a, ha, hma, rfl⟩
    rcases hmb with ⟨b, hb, hmb, rfl⟩
    have hab_lt : a ^^^ b < 16 := by
      have : ∀ x y : Fin 16, x.val ^^^ y.val < 16 := by decide
      exact this ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a ^^^ b, hab_lt,
      (joinMask_bit m₁ m₂ (a ^^^ b) hab_lt).mpr ⟨a, ha, b, hb, hma, hmb, rfl⟩,
      hfp.2.1 a ha b hb⟩

private lemma mem_subs67_of_closed (m : Nat) (hm : m < 65536) (h0 : ((m &&& 1) == 1) = true)
    (hcl : BinaryMSZCert.joinMask m m = m) :
    ∃ j < 67, BinaryMSZCert.subs67.getD j 0 = m := by
  let V : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
    { carrier := {v | ((m >>> vec4ToNat v) &&& 1 != 0) = true}
      zero_mem' := by
        change ((m >>> 0) &&& 1 != 0) = true
        simp only [Nat.shiftRight_zero, beq_iff_eq] at h0 ⊢; simp [h0]
      add_mem' := by
        intro a b ha hb
        have hxor : vec4ToNat (a + b) = vec4ToNat a ^^^ vec4ToNat b := by
          have : ∀ x y : Fin 4 → ZMod 2, vec4ToNat (x + y) = vec4ToNat x ^^^ vec4ToNat y := by decide
          exact this a b
        change ((m >>> vec4ToNat (a + b)) &&& 1 != 0) = true
        rw [← hcl, joinMask_bit m m (vec4ToNat (a + b)) (vec4ToNat_lt _)]
        exact ⟨vec4ToNat a, vec4ToNat_lt a, vec4ToNat b, vec4ToNat_lt b, ha, hb, hxor.symm⟩
      smul_mem' := by
        intro c v hv
        by_cases hc : c = 0
        · subst hc
          change ((m >>> vec4ToNat (0 • v)) &&& 1 != 0) = true
          rw [zero_smul]
          have hv0 : vec4ToNat 0 = 0 := rfl
          rw [hv0, Nat.shiftRight_zero]
          simp only [beq_iff_eq] at h0; simp [h0]
        · have hc1 : c = 1 := zmod2_eq_one_of_ne_zero hc
          subst hc1
          change ((m >>> vec4ToNat ((1 : ZMod 2) • v)) &&& 1 != 0) = true
          rwa [one_smul] }
  by_cases hdim4 : Module.finrank (ZMod 2) V = 4
  · refine ⟨66, by norm_num, ?_⟩
    have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hdim4, Module.finrank_fin_fun])
    apply nat_eq_of_low16_bits _ _ (by decide) hm
    intro x hx
    have hv_ex : ∃ v : Fin 4 → ZMod 2, vec4ToNat v = x := by
      have : ∀ k : Fin 16, ∃ v : Fin 4 → ZMod 2, vec4ToNat v = k.val := by decide
      exact this ⟨x, hx⟩
    obtain ⟨v, rfl⟩ := hv_ex
    have hvV : v ∈ V := by rw [htop]; trivial
    have h1 : ((65535 >>> vec4ToNat v) &&& 1 != 0) = true := by
      have : ∀ k : Fin 16, ((65535 >>> k.val) &&& 1 != 0) = true := by decide
      exact this ⟨vec4ToNat v, hx⟩
    change ((65535 >>> vec4ToNat v) &&& 1 != 0) = ((m >>> vec4ToNat v) &&& 1 != 0)
    rw [h1, hvV]
  · have hle4 : Module.finrank (ZMod 2) V ≤ 4 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le V
    let bV := Module.finBasis (ZMod 2) V
    let gen (i : Fin 3) : Fin 4 → ZMod 2 :=
      if hi : i.val < Module.finrank (ZMod 2) V then (bV ⟨i.val, hi⟩).1 else 0
    have hgen_mem : ∀ i : Fin 3, gen i ∈ V := fun i => by
      dsimp only [gen]; split_ifs with hi; exact (bV ⟨i.val, hi⟩).2; exact V.zero_mem
    have hgen_span : ∀ v ∈ V, ∃ c0 c1 c2 : ZMod 2, v = c0 • gen 0 + c1 • gen 1 + c2 • gen 2 := by
      intro v hv
      let rep := bV.repr ⟨v, hv⟩
      let c (i : Fin 3) : ZMod 2 :=
        if hi : i.val < Module.finrank (ZMod 2) V then rep ⟨i.val, hi⟩ else 0
      refine ⟨c 0, c 1, c 2, ?_⟩
      have hv_eq : v = ∑ j : Fin (Module.finrank (ZMod 2) V), rep j • (bV j).1 := by
        calc v = (∑ j : Fin (Module.finrank (ZMod 2) V), rep j • bV j : V).1 :=
              (congrArg Subtype.val (bV.sum_repr ⟨v, hv⟩)).symm
          _ = ∑ j : Fin (Module.finrank (ZMod 2) V), rep j • (bV j).1 := by simp
      rw [hv_eq]
      have hfr : Module.finrank (ZMod 2) V = 0 ∨ Module.finrank (ZMod 2) V = 1 ∨
          Module.finrank (ZMod 2) V = 2 ∨ Module.finrank (ZMod 2) V = 3 := by omega
      rcases hfr with h0' | h1' | h2' | h3'
      · have : ∑ j : Fin (Module.finrank (ZMod 2) V), rep j • (bV j).1 = 0 := by
          rw [← Equiv.sum_comp (finCongr h0').symm]; simp
        rw [this]; simp [c, gen, h0']
      · have hfin1 : ∑ j : Fin (Module.finrank (ZMod 2) V), rep j • (bV j).1 =
            rep ⟨0, by omega⟩ • (bV ⟨0, by omega⟩).1 := by
          rw [← Equiv.sum_comp (finCongr h1').symm, Fin.sum_univ_one]; rfl
        rw [hfin1]; simp [c, gen, h1']
      · have hfin2 : ∑ j : Fin (Module.finrank (ZMod 2) V), rep j • (bV j).1 =
            rep ⟨0, by omega⟩ • (bV ⟨0, by omega⟩).1 + rep ⟨1, by omega⟩ • (bV ⟨1, by omega⟩).1 := by
          rw [← Equiv.sum_comp (finCongr h2').symm, Fin.sum_univ_two]; rfl
        rw [hfin2]; simp [c, gen, h2']
      · have hfin3 : ∑ j : Fin (Module.finrank (ZMod 2) V), rep j • (bV j).1 =
            rep ⟨0, by omega⟩ • (bV ⟨0, by omega⟩).1 + rep ⟨1, by omega⟩ • (bV ⟨1, by omega⟩).1 +
            rep ⟨2, by omega⟩ • (bV ⟨2, by omega⟩).1 := by
          rw [← Equiv.sum_comp (finCongr h3').symm, Fin.sum_univ_three]; rfl
        rw [hfin3]; simp [c, gen, h3']
    set a := vec4ToNat (gen 0)
    set b := vec4ToNat (gen 1)
    set c := vec4ToNat (gen 2)
    have ha : a < 16 := vec4ToNat_lt _
    have hb : b < 16 := vec4ToNat_lt _
    have hc : c < 16 := vec4ToNat_lt _
    set sp := BinaryMSZCert.joinMask (BinaryMSZCert.joinMask (1 ||| (1 <<< a)) (1 ||| (1 <<< b))) (1 ||| (1 <<< c))
    have hsp_eq : sp = m := by
      apply nat_eq_of_low16_bits sp m (joinMask_lt _ _) hm
      intro x hx
      have hv_ex : ∃ v : Fin 4 → ZMod 2, vec4ToNat v = x := by
        have : ∀ k : Fin 16, ∃ v : Fin 4 → ZMod 2, vec4ToNat v = k.val := by decide
        exact this ⟨x, hx⟩
      obtain ⟨v, rfl⟩ := hv_ex
      rw [Bool.eq_iff_iff]
      have hpair_bit : ∀ (k y : Nat), k < 16 → y < 16 →
          ((((1 ||| (1 <<< k)) >>> y) &&& 1 != 0) = true ↔ y = 0 ∨ y = k) := by
        intro k y hk hy
        have : ∀ a b : Fin 16, ((((1 ||| (1 <<< a.val)) >>> b.val) &&& 1 != 0) = true ↔ b.val = 0 ∨ b.val = a.val) := by
          decide
        exact this ⟨k, hk⟩ ⟨y, hy⟩
      have hxor_vec : ∀ x y : Fin 4 → ZMod 2, vec4ToNat (x + y) = vec4ToNat x ^^^ vec4ToNat y := by decide
      have hsmul_vec : ∀ (r : ZMod 2) (w : Fin 4 → ZMod 2), vec4ToNat (r • w) = if r = 0 then 0 else vec4ToNat w := by
        intro r w
        by_cases hr : r = 0
        · subst hr; simp [vec4ToNat]
        · have hr1 : r = 1 := zmod2_eq_one_of_ne_zero hr
          subst hr1; simp
      rw [joinMask_bit _ _ _ hx]
      constructor
      · rintro ⟨u, hu, z, hz, hu_j, hz_c, hxz⟩
        rw [joinMask_bit _ _ _ hu] at hu_j
        rcases hu_j with ⟨x0, hx0, x1, hx1, hx0_a, hx1_b, hxu⟩
        rw [hpair_bit a x0 ha hx0] at hx0_a
        rw [hpair_bit b x1 hb hx1] at hx1_b
        rw [hpair_bit c z hc hz] at hz_c
        let r0 : ZMod 2 := if x0 = 0 then 0 else 1
        let r1 : ZMod 2 := if x1 = 0 then 0 else 1
        let r2 : ZMod 2 := if z = 0 then 0 else 1
        have hv_eq : vec4ToNat (r0 • gen 0 + r1 • gen 1 + r2 • gen 2) = vec4ToNat v := by
          rw [hxor_vec, hxor_vec, hsmul_vec, hsmul_vec, hsmul_vec]
          have h0' : (if r0 = 0 then 0 else a) = x0 := by
            rcases hx0_a with h | h <;> subst h
            · simp [r0]
            · by_cases ha0 : a = 0 <;> simp [r0, ha0]
          have h1' : (if r1 = 0 then 0 else b) = x1 := by
            rcases hx1_b with h | h <;> subst h
            · simp [r1]
            · by_cases hb0 : b = 0 <;> simp [r1, hb0]
          have h2' : (if r2 = 0 then 0 else c) = z := by
            rcases hz_c with h | h <;> subst h
            · simp [r2]
            · by_cases hc0 : c = 0 <;> simp [r2, hc0]
          rw [h0', h1', h2', hxu, hxz]
        have hv_inj : ∀ w₁ w₂ : Fin 4 → ZMod 2, vec4ToNat w₁ = vec4ToNat w₂ → w₁ = w₂ := by decide
        have hv_mem : v ∈ V := by
          rw [← hv_inj _ _ hv_eq]
          exact V.add_mem (V.add_mem (V.smul_mem r0 (hgen_mem 0)) (V.smul_mem r1 (hgen_mem 1)))
            (V.smul_mem r2 (hgen_mem 2))
        exact hv_mem
      · intro hv_mem
        obtain ⟨c0, c1, c2, rfl⟩ := hgen_span v hv_mem
        have hx0_lt : vec4ToNat (c0 • gen 0) < 16 := vec4ToNat_lt _
        have hx1_lt : vec4ToNat (c1 • gen 1) < 16 := vec4ToNat_lt _
        have hx2_lt : vec4ToNat (c2 • gen 2) < 16 := vec4ToNat_lt _
        have hu_lt : vec4ToNat (c0 • gen 0 + c1 • gen 1) < 16 := vec4ToNat_lt _
        refine ⟨vec4ToNat (c0 • gen 0 + c1 • gen 1), hu_lt, vec4ToNat (c2 • gen 2), hx2_lt, ?_, ?_, (hxor_vec _ _).symm⟩
        · rw [joinMask_bit _ _ _ hu_lt]
          refine ⟨vec4ToNat (c0 • gen 0), hx0_lt, vec4ToNat (c1 • gen 1), hx1_lt, ?_, ?_, (hxor_vec _ _).symm⟩
          · rw [hpair_bit a _ ha hx0_lt, hsmul_vec]; by_cases h : c0 = 0 <;> simp [h, a]
          · rw [hpair_bit b _ hb hx1_lt, hsmul_vec]; by_cases h : c1 = 0 <;> simp [h, b]
        · rw [hpair_bit c _ hc hx2_lt, hsmul_vec]; by_cases h : c2 = 0 <;> simp [h, c]
    have hsp_mem : BinaryMSZCert.subs67.contains sp = true :=
      list_all_range (list_all_range (list_all_range span3_in_subs67_ok a ha) b hb) c hc
    rw [hsp_eq] at hsp_mem
    have hmem : m ∈ BinaryMSZCert.subs67 := List.mem_of_elem_eq_true (by simpa using hsp_mem)
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
    have hlen : BinaryMSZCert.subs67.length = 67 := by decide
    refine ⟨j, hlen ▸ hj_lt, ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt] using hj_eq

private def h8OfMask (m : Nat) : Nat :=
  let sz := (List.range 16).foldl (fun acc x => acc + ((m >>> x) &&& 1)) 0
  if sz == 1 then 0
  else if sz == 2 then
    if (m >>> 8) &&& 1 != 0 then 8
    else if (m &&& 0xFF00) == 0 then 5
    else 3
  else if sz == 4 then
    if (m >>> 8) &&& 1 != 0 then 8
    else if (m &&& 0xFF00) == 0 then 7
    else 6
  else if sz == 8 then
    if ((m >>> 8) &&& 1 == 0) && (m != 0x00FF) then 7 else 8
  else 8

private lemma h8List_eq_h8OfMask (i : Nat) (hi : i < 67) :
    BinaryMSZCert.h8List.getD i 0 = h8OfMask (BinaryMSZCert.subs67.getD i 0) := by
  have hchk : (List.range 67).all (fun i =>
      BinaryMSZCert.h8List.getD i 0 == h8OfMask (BinaryMSZCert.subs67.getD i 0)) = true := by decide
  exact beq_iff_eq.mp (list_all_range hchk i hi)

private lemma h8OfMask_actSubMask {m0 m1 m2 : Nat} (hgl : BinaryMSZCert.isGL3 m0 m1 m2 = true)
    (m : Nat) (hm : m < 65536) :
    h8OfMask (BinaryMSZCert.actSubMask m0 m1 m2 m) = h8OfMask m := by
  have hfp := fGL3_props hgl
  have hsurj : ∀ y < 16, ∃ x < 16, fGL3 m0 m1 m2 x = y := by
    have hinj : Function.Injective (fun x : Fin 16 => (⟨fGL3 m0 m1 m2 x.val, hfp.1 x.val x.isLt⟩ : Fin 16)) := by
      intro x₁ x₂ h; exact Fin.ext (hfp.2.2.1 x₁.val x₁.isLt x₂.val x₂.isLt (congrArg Fin.val h))
    intro y hy
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj ⟨y, hy⟩
    exact ⟨x.val, x.isLt, congrArg Fin.val hx⟩
  have hsz : (List.range 16).foldl (fun acc x => acc + ((BinaryMSZCert.actSubMask m0 m1 m2 m >>> x) &&& 1)) 0 =
      (List.range 16).foldl (fun acc x => acc + ((m >>> x) &&& 1)) 0 := by
    have hfold_sum : ∀ (f : Nat → Nat),
        (List.range 16).foldl (fun acc x => acc + f x) 0 = ∑ x : Fin 16, f x.val := by
      intro f
      have h1 : ∀ (l : List Nat) (init : Nat), l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
        intro l; induction l with
        | nil => intro init; simp
        | cons a t ih => intro init; simp [ih, add_assoc]
      rw [h1, zero_add]
      have h2 : ∀ n, ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp
      exact h2 16
    rw [hfold_sum, hfold_sum]
    let e : Fin 16 ≃ Fin 16 := Equiv.ofBijective
      (fun x : Fin 16 => ⟨fGL3 m0 m1 m2 x.val, hfp.1 x.val x.isLt⟩)
      ⟨fun x₁ x₂ h => Fin.ext (hfp.2.2.1 x₁.val x₁.isLt x₂.val x₂.isLt (congrArg Fin.val h)),
       fun y => by obtain ⟨x, hx, hfx⟩ := hsurj y.val y.isLt; exact ⟨⟨x, hx⟩, Fin.ext hfx⟩⟩
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : ((BinaryMSZCert.actSubMask m0 m1 m2 m >>> (e x).val) &&& 1 != 0) = true ↔
        ((m >>> x.val) &&& 1 != 0) = true := by
      rw [actSubMask_bit hgl m (e x).val (e x).isLt]
      constructor
      · rintro ⟨x', hx', hmx', hfx'⟩
        have : x' = x.val := hfp.2.2.1 x' hx' x.val x.isLt hfx'; rwa [← this]
      · intro hmx; exact ⟨x.val, x.isLt, hmx, rfl⟩
    have hlt1 : (BinaryMSZCert.actSubMask m0 m1 m2 m >>> (e x).val) &&& 1 < 2 := by
      rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by norm_num)
    have hlt2 : (m >>> x.val) &&& 1 < 2 := by
      rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by norm_num)
    by_cases h1 : ((m >>> x.val) &&& 1 != 0) = true
    · have h2 := hiff.mpr h1; simp only [bne_iff_ne, ne_eq] at h1 h2; omega
    · have h2 : ((BinaryMSZCert.actSubMask m0 m1 m2 m >>> (e x).val) &&& 1 != 0) ≠ true := mt hiff.mp h1
      simp only [bne_iff_ne, ne_eq, not_not] at h1 h2; omega
  have hbit8 : ((BinaryMSZCert.actSubMask m0 m1 m2 m >>> 8) &&& 1 != 0) = ((m >>> 8) &&& 1 != 0) := by
    rw [Bool.eq_iff_iff, actSubMask_bit hgl m 8 (by norm_num)]
    constructor
    · rintro ⟨x, hx, hmx, hfx⟩
      have : x = 8 := hfp.2.2.1 x hx 8 (by norm_num) (hfx.trans hfp.2.2.2.2.1.symm); rwa [← this]
    · intro h8; exact ⟨8, by norm_num, h8, hfp.2.2.2.2.1⟩
  have hhigh_iff : ∀ n < 65536, ((n &&& 0xFF00) == 0) = true ↔ ∀ y < 16, 8 ≤ y → ((n >>> y) &&& 1 != 0) = false := by
    intro n hn
    constructor
    · intro h y hy hy8
      have h0 : n &&& 0xFF00 = 0 := beq_iff_eq.mp h
      have htb : (n &&& 0xFF00).testBit y = false := by rw [h0]; simp
      rw [Nat.testBit_and] at htb
      have hmask : (0xFF00 : Nat).testBit y = true := by
        have : ∀ k : Fin 16, 8 ≤ k.val → (0xFF00 : Nat).testBit k.val = true := by decide
        exact this ⟨y, hy⟩ hy8
      rw [hmask, Bool.and_true] at htb
      rwa [hasBit_eq_testBit]
    · intro hall
      rw [beq_iff_eq]
      apply nat_eq_of_low16_bits (n &&& 0xFF00) 0 (lt_of_le_of_lt Nat.and_le_left hn) (by norm_num)
      intro y hy
      rw [bit_and_mask]
      by_cases hy8 : 8 ≤ y
      · rw [hall y hy hy8]; simp
      · have : ((0xFF00 >>> y) &&& 1 != 0) = false := by
          have : ∀ k : Fin 8, ((0xFF00 >>> k.val) &&& 1 != 0) = false := by decide
          exact this ⟨y, by omega⟩
        rw [this]; simp
  have hhigh : ((BinaryMSZCert.actSubMask m0 m1 m2 m &&& 0xFF00) == 0) = ((m &&& 0xFF00) == 0) := by
    rw [Bool.eq_iff_iff, hhigh_iff _ (actSubMask_lt hgl m), hhigh_iff m hm]
    constructor
    · intro h x hx hx8
      have hfx_ge8 : 8 ≤ fGL3 m0 m1 m2 x := by have := (hfp.2.2.2.2.2 x hx).not; omega
      have hfalse := h (fGL3 m0 m1 m2 x) (hfp.1 x hx) hfx_ge8
      by_contra hne
      have htrue : ((m >>> x) &&& 1 != 0) = true := by
        cases hq : ((m >>> x) &&& 1 != 0)
        · exact absurd hq hne
        · rfl
      have := (actSubMask_bit hgl m _ (hfp.1 x hx)).mpr ⟨x, hx, htrue, rfl⟩
      rw [hfalse] at this; exact Bool.false_ne_true this
    · intro h y hy hy8
      obtain ⟨x, hx, rfl⟩ := hsurj y hy
      have hx8 : 8 ≤ x := by have := (hfp.2.2.2.2.2 x hx).not; omega
      by_contra hne
      have htrue : ((BinaryMSZCert.actSubMask m0 m1 m2 m >>> fGL3 m0 m1 m2 x) &&& 1 != 0) = true := by
        cases hq : ((BinaryMSZCert.actSubMask m0 m1 m2 m >>> fGL3 m0 m1 m2 x) &&& 1 != 0)
        · exact absurd hq hne
        · rfl
      obtain ⟨x', hx', hmx', hfx'⟩ := (actSubMask_bit hgl m _ hy).mp htrue
      have : x' = x := hfp.2.2.1 x' hx' x hx hfx'
      subst this
      rw [h x' hx' hx8] at hmx'; exact Bool.false_ne_true hmx'
  have hff : (BinaryMSZCert.actSubMask m0 m1 m2 m == 0x00FF) = (m == 0x00FF) := by
    have hact_ff : BinaryMSZCert.actSubMask m0 m1 m2 0x00FF = 0x00FF := by
      apply nat_eq_of_low16_bits _ _ (actSubMask_lt hgl _) (by norm_num)
      intro y hy
      rw [Bool.eq_iff_iff, actSubMask_bit hgl _ y hy]
      have hff_bit : ∀ k < 16, ((0x00FF >>> k) &&& 1 != 0) = true ↔ k < 8 := by
        intro k hk
        have : ∀ j : Fin 16, ((0x00FF >>> j.val) &&& 1 != 0) = true ↔ j.val < 8 := by decide
        exact this ⟨k, hk⟩
      rw [hff_bit y hy]
      constructor
      · rintro ⟨x, hx, hmx, rfl⟩; exact (hfp.2.2.2.2.2 x hx).mpr ((hff_bit x hx).mp hmx)
      · intro hy8; obtain ⟨x, hx, rfl⟩ := hsurj y hy
        exact ⟨x, hx, (hff_bit x hx).mpr ((hfp.2.2.2.2.2 x hx).mp hy8), rfl⟩
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro heq
      apply nat_eq_of_low16_bits m 0x00FF hm (by norm_num)
      intro x hx
      have h1 := congrArg (fun n => (n >>> fGL3 m0 m1 m2 x) &&& 1 != 0) (heq.trans hact_ff.symm)
      rw [Bool.eq_iff_iff, actSubMask_bit hgl m _ (hfp.1 x hx),
        actSubMask_bit hgl 0x00FF _ (hfp.1 x hx)] at h1
      rw [Bool.eq_iff_iff]
      constructor
      · intro hmx; obtain ⟨x', hx', h2, hfx'⟩ := h1.mp ⟨x, hx, hmx, rfl⟩
        have : x' = x := hfp.2.2.1 x' hx' x hx hfx'; rwa [← this]
      · intro hmx; obtain ⟨x', hx', h2, hfx'⟩ := h1.mpr ⟨x, hx, hmx, rfl⟩
        have : x' = x := hfp.2.2.1 x' hx' x hx hfx'; rwa [← this]
    · rintro rfl; exact hact_ff
  unfold h8OfMask
  have hbit8_eq : ((BinaryMSZCert.actSubMask m0 m1 m2 m >>> 8) &&& 1 == 0) = ((m >>> 8) &&& 1 == 0) := by
    have : ∀ a b : Nat, (a != 0) = (b != 0) → (a == 0) = (b == 0) := by
      intro a b h; cases a <;> cases b <;> simp_all
    exact this _ _ hbit8
  have hff_ne : (BinaryMSZCert.actSubMask m0 m1 m2 m != 0x00FF) = (m != 0x00FF) := by
    simp only [bne, hff]
  rw [hsz, hbit8, hbit8_eq, hhigh, hff_ne]

set_option maxRecDepth 4000 in
private lemma subs67_closed_ok :
    (List.range 67).all (fun i =>
      let m := BinaryMSZCert.subs67.getD i 0
      m < 65536 && ((m &&& 1) == 1) && (BinaryMSZCert.joinMask m m == m)) = true := by decide

set_option maxRecDepth 4000 in
private lemma joinTbl_comm_ok :
    (List.range 67).all (fun i => (List.range 67).all (fun j =>
      (BinaryMSZCert.joinTbl.getD i []).getD j 0 == (BinaryMSZCert.joinTbl.getD j []).getD i 0)) = true := by decide

set_option maxRecDepth 4000 in
private lemma joinTbl_sub_ok :
    (List.range 67).all (fun i => (List.range 67).all (fun j =>
      let mi := BinaryMSZCert.subs67.getD i 0
      let mj := BinaryMSZCert.subs67.getD j 0
      if (mi &&& mj) == mi then (BinaryMSZCert.joinTbl.getD i []).getD j 0 == j else true)) = true := by decide

set_option maxHeartbeats 800000 in
/-- **Theorem 2(c) — 67-Subspace `GL_3(𝔽₂)`-Invariant Ingleton Polymatroid:**
On the 67-element lattice of subspaces of `𝔽₂⁴`, the `GL_3(𝔽₂)`-invariant function `h`
(encoded by `BinaryMSZCert.h8List / 8`) satisfies:
1. Monotonicity (`A ≤ B → h A ≤ h B`),
2. Submodularity (`h (A ⊔ B) + h (A ⊓ B) ≤ h A + h B`),
3. Ingleton's inequality across ALL `67^4` quadruples `(A, B, C, D)`,
4. `∑_{b ≠ 0} hamming67H ⟨S_b⟩ = 21 / 8 < 3`. -/
theorem thm_binary_msz_c_ingleton :
    (∀ i j : Fin 67,
      ((BinaryMSZCert.subs67.getD i.val 0 &&& BinaryMSZCert.subs67.getD j.val 0) ==
        BinaryMSZCert.subs67.getD i.val 0) →
      (BinaryMSZCert.h8List.getD i.val 0 : ℚ) / 8 ≤ (BinaryMSZCert.h8List.getD j.val 0 : ℚ) / 8) ∧
    (∀ i j : Fin 67,
      let ji := (BinaryMSZCert.joinTbl.getD i.val []).getD j.val 0
      let ii := (BinaryMSZCert.interTbl.getD i.val []).getD j.val 0
      (BinaryMSZCert.h8List.getD ji 0 : ℚ) / 8 + (BinaryMSZCert.h8List.getD ii 0 : ℚ) / 8 ≤
      (BinaryMSZCert.h8List.getD i.val 0 : ℚ) / 8 + (BinaryMSZCert.h8List.getD j.val 0 : ℚ) / 8) ∧
    (∀ a b c d : Fin 67,
      let join (x y : Nat) : Nat := (BinaryMSZCert.joinTbl.getD x []).getD y 0
      let h (x : Nat) : ℚ := (BinaryMSZCert.h8List.getD x 0 : ℚ) / 8
      h a.val + h b.val + h (join (join a.val b.val) c.val) +
        h (join (join a.val b.val) d.val) + h (join c.val d.val) ≤
      h (join a.val b.val) + h (join a.val c.val) + h (join a.val d.val) +
        h (join b.val c.val) + h (join b.val d.val)) ∧
    ((∑ b ∈ (Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0,
      hamming67H (Submodule.span (ZMod 2) {fun i => Fin.cases (1 : ZMod 2) b i})) = 21 / 8) := by
  have hms_raw : ∀ i < 67, ∀ j < 67,
      let mi := BinaryMSZCert.subs67.getD i 0
      let hi := BinaryMSZCert.h8List.getD i 0
      let jrow := BinaryMSZCert.joinTbl.getD i []
      let irow := BinaryMSZCert.interTbl.getD i []
      let mj := BinaryMSZCert.subs67.getD j 0
      let hj := BinaryMSZCert.h8List.getD j 0
      let ji := jrow.getD j 0
      let ii := irow.getD j 0
      ((if (mi &&& mj) == mi then hi <= hj else true) &&
        (BinaryMSZCert.h8List.getD ji 0 + BinaryMSZCert.h8List.getD ii 0 <= hi + hj)) = true := by
    intro i hi j hj
    exact list_all_range (list_all_range BinaryMSZCert.mono_submod_ok i hi) j hj
  have hmono_nat : ∀ i < 67, ∀ j < 67,
      (BinaryMSZCert.subs67.getD i 0 &&& BinaryMSZCert.subs67.getD j 0) ==
        BinaryMSZCert.subs67.getD i 0 →
      BinaryMSZCert.h8List.getD i 0 ≤ BinaryMSZCert.h8List.getD j 0 := by
    intro i hi j hj hsub
    have h := (Bool.and_eq_true _ _).mp (hms_raw i hi j hj)
    have h1 := h.1
    simp only [hsub, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  have hsubmod_nat : ∀ i < 67, ∀ j < 67,
      BinaryMSZCert.h8List.getD ((BinaryMSZCert.joinTbl.getD i []).getD j 0) 0 +
      BinaryMSZCert.h8List.getD ((BinaryMSZCert.interTbl.getD i []).getD j 0) 0 ≤
      BinaryMSZCert.h8List.getD i 0 + BinaryMSZCert.h8List.getD j 0 := by
    intro i hi j hj
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (hms_raw i hi j hj)).2
  have htbl_raw : ∀ i < 67, ∀ j < 67,
      let mi := BinaryMSZCert.subs67.getD i 0
      let mj := BinaryMSZCert.subs67.getD j 0
      let ji := (BinaryMSZCert.joinTbl.getD i []).getD j 0
      let ii := (BinaryMSZCert.interTbl.getD i []).getD j 0
      ji < 67 ∧ ii < 67 ∧
      BinaryMSZCert.subs67.getD ji 0 = BinaryMSZCert.joinMask mi mj ∧
      BinaryMSZCert.subs67.getD ii 0 = (mi &&& mj) := by
    intro i hi j hj
    have hchk : ∀ lo len, BinaryMSZCert.checkTablesRange lo len = true →
        lo ≤ i → i < lo + len →
        let mi := BinaryMSZCert.subs67.getD i 0
        let mj := BinaryMSZCert.subs67.getD j 0
        let ji := (BinaryMSZCert.joinTbl.getD i []).getD j 0
        let ii := (BinaryMSZCert.interTbl.getD i []).getD j 0
        ji < 67 ∧ ii < 67 ∧
        BinaryMSZCert.subs67.getD ji 0 = BinaryMSZCert.joinMask mi mj ∧
        BinaryMSZCert.subs67.getD ii 0 = (mi &&& mj) := by
      intro lo len hc hlo hhi
      have h2 := list_all_range (list_all_range hc (i - lo) (by omega)) j hj
      have heq : lo + (i - lo) = i := by omega
      simp only [heq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
      exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
    by_cases h0 : i < 17
    · exact hchk 0 17 BinaryMSZCert.tables_chunk0_ok (by omega) (by omega)
    · by_cases h1 : i < 34
      · exact hchk 17 17 BinaryMSZCert.tables_chunk1_ok (by omega) (by omega)
      · by_cases h2 : i < 51
        · exact hchk 34 17 BinaryMSZCert.tables_chunk2_ok (by omega) (by omega)
        · exact hchk 51 16 BinaryMSZCert.tables_chunk3_ok (by omega) (by omega)
  have hsubs_inj : ∀ i < 67, ∀ j < 67,
      BinaryMSZCert.subs67.getD i 0 = BinaryMSZCert.subs67.getD j 0 → i = j := by
    have hchk : (List.range 67).all (fun i => (List.range 67).all (fun j =>
        (BinaryMSZCert.subs67.getD i 0 != BinaryMSZCert.subs67.getD j 0) || (i == j))) = true := by
      decide
    intro i hi j hj heq
    have h := list_all_range (list_all_range hchk i hi) j hj
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with hne | heq'
    · exact absurd heq hne
    · exact heq'
  have hgl3_act_sub : ∀ m0 m1 m2 : Nat, BinaryMSZCert.isGL3 m0 m1 m2 = true →
      ∃ act : Fin 67 → Fin 67,
        (∀ i : Fin 67, BinaryMSZCert.subs67.getD (act i).val 0 =
          BinaryMSZCert.actSubMask m0 m1 m2 (BinaryMSZCert.subs67.getD i.val 0)) ∧
        (∀ i : Fin 67, BinaryMSZCert.h8List.getD (act i).val 0 = BinaryMSZCert.h8List.getD i.val 0) ∧
        (∀ i j : Fin 67,
          (BinaryMSZCert.joinTbl.getD (act i).val []).getD (act j).val 0 =
            (act ⟨(BinaryMSZCert.joinTbl.getD i.val []).getD j.val 0, (htbl_raw i.val i.isLt j.val j.isLt).1⟩).val) := by
    intro m0 m1 m2 hgl
    have hsubs_ok : ∀ i < 67,
        let m := BinaryMSZCert.subs67.getD i 0
        m < 65536 ∧ ((m &&& 1) == 1) = true ∧ BinaryMSZCert.joinMask m m = m := by
      intro i hi
      have h := list_all_range subs67_closed_ok i hi
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact ⟨h.1.1, beq_iff_eq.mpr h.1.2, h.2⟩
    have hex : ∀ i : Fin 67, ∃ j : Fin 67,
        BinaryMSZCert.subs67.getD j.val 0 =
          BinaryMSZCert.actSubMask m0 m1 m2 (BinaryMSZCert.subs67.getD i.val 0) := by
      intro i
      have hi := hsubs_ok i.val i.isLt
      have h0 : ((BinaryMSZCert.actSubMask m0 m1 m2 (BinaryMSZCert.subs67.getD i.val 0) &&& 1) == 1) = true := by
        have hfp := fGL3_props hgl
        have hb0 : ((BinaryMSZCert.actSubMask m0 m1 m2 (BinaryMSZCert.subs67.getD i.val 0) >>> 0) &&& 1 != 0) = true := by
          rw [actSubMask_bit hgl _ 0 (by norm_num)]
          have hi0 : (BinaryMSZCert.subs67.getD i.val 0 &&& 1) = 1 := beq_iff_eq.mp hi.2.1
          exact ⟨0, by norm_num, by rw [Nat.shiftRight_zero, hi0]; decide, hfp.2.2.2.1⟩
        simp only [Nat.shiftRight_zero, bne_iff_ne, ne_eq] at hb0
        have hlt2 : (BinaryMSZCert.actSubMask m0 m1 m2 (BinaryMSZCert.subs67.getD i.val 0) &&& 1) < 2 := by
          rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by norm_num)
        rw [beq_iff_eq]; omega
      have hcl : BinaryMSZCert.joinMask (BinaryMSZCert.actSubMask m0 m1 m2 (BinaryMSZCert.subs67.getD i.val 0))
          (BinaryMSZCert.actSubMask m0 m1 m2 (BinaryMSZCert.subs67.getD i.val 0)) =
          BinaryMSZCert.actSubMask m0 m1 m2 (BinaryMSZCert.subs67.getD i.val 0) := by
        rw [← actSubMask_join hgl, hi.2.2]
      obtain ⟨j, hj_lt, hj_eq⟩ := mem_subs67_of_closed _ (actSubMask_lt hgl _) h0 hcl
      exact ⟨⟨j, hj_lt⟩, hj_eq⟩
    choose act hact using hex
    refine ⟨act, hact, ?_, ?_⟩
    · intro i
      rw [h8List_eq_h8OfMask (act i).val (act i).isLt, h8List_eq_h8OfMask i.val i.isLt, hact i]
      exact h8OfMask_actSubMask hgl _ (hsubs_ok i.val i.isLt).1
    · intro i j
      have ht1 := htbl_raw (act i).val (act i).isLt (act j).val (act j).isLt
      have ht2 := htbl_raw i.val i.isLt j.val j.isLt
      set k : Fin 67 := ⟨(BinaryMSZCert.joinTbl.getD i.val []).getD j.val 0, ht2.1⟩
      apply hsubs_inj _ ht1.1 _ (act k).isLt
      rw [ht1.2.2.1, hact i, hact j, ← actSubMask_join hgl, ← ht2.2.2.1, ← hact k]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hsub
    have := hmono_nat i.val i.isLt j.val j.isLt hsub
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr this) (by norm_num)
  · intro i j
    have := hsubmod_nat i.val i.isLt j.val j.isLt
    have hq : ((BinaryMSZCert.h8List.getD ((BinaryMSZCert.joinTbl.getD i.val []).getD j.val 0) 0 : ℚ) +
        (BinaryMSZCert.h8List.getD ((BinaryMSZCert.interTbl.getD i.val []).getD j.val 0) 0 : ℚ)) ≤
        ((BinaryMSZCert.h8List.getD i.val 0 : ℚ) + (BinaryMSZCert.h8List.getD j.val 0 : ℚ)) := by
      exact_mod_cast this
    linarith
  · let join (x y : Nat) : Nat := (BinaryMSZCert.joinTbl.getD x []).getD y 0
    let inter (x y : Nat) : Nat := (BinaryMSZCert.interTbl.getD x []).getD y 0
    let h8 (x : Nat) : Nat := BinaryMSZCert.h8List.getD x 0
    have hing_nat : ∀ a b c d : Fin 67,
        h8 a.val + h8 b.val + h8 (join (join a.val b.val) c.val) +
          h8 (join (join a.val b.val) d.val) + h8 (join c.val d.val) ≤
        h8 (join a.val b.val) + h8 (join a.val c.val) + h8 (join a.val d.val) +
          h8 (join b.val c.val) + h8 (join b.val d.val) := by
      have hjoin_comm : ∀ x y : Fin 67, join x.val y.val = join y.val x.val := by
        intro x y; exact beq_iff_eq.mp (list_all_range (list_all_range joinTbl_comm_ok x.val x.isLt) y.val y.isLt)
      have hcomp_case : ∀ a b c d : Fin 67,
          (BinaryMSZCert.subs67.getD a.val 0 &&& BinaryMSZCert.subs67.getD b.val 0) =
            BinaryMSZCert.subs67.getD a.val 0 →
          h8 a.val + h8 b.val + h8 (join (join a.val b.val) c.val) +
            h8 (join (join a.val b.val) d.val) + h8 (join c.val d.val) ≤
          h8 (join a.val b.val) + h8 (join a.val c.val) + h8 (join a.val d.val) +
            h8 (join b.val c.val) + h8 (join b.val d.val) := by
        intro a b c d hab
        have hjb : join a.val b.val = b.val := by
          have h := list_all_range (list_all_range joinTbl_sub_ok a.val a.isLt) b.val b.isLt
          simp only [hab, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h
          exact h
        rw [hjb]
        set ac := join a.val c.val
        set ad := join a.val d.val
        have hac_lt : ac < 67 := (htbl_raw a.val a.isLt c.val c.isLt).1
        have had_lt : ad < 67 := (htbl_raw a.val a.isLt d.val d.isLt).1
        have hsm := hsubmod_nat ac hac_lt ad had_lt
        have hcd_lt : join c.val d.val < 67 := (htbl_raw c.val c.isLt d.val d.isLt).1
        have hacd_lt : join ac ad < 67 := (htbl_raw ac hac_lt ad had_lt).1
        have hiad_lt : inter ac ad < 67 := (htbl_raw ac hac_lt ad had_lt).2.1
        have ha_le : h8 a.val ≤ h8 (inter ac ad) := by
          apply hmono_nat a.val a.isLt (inter ac ad) hiad_lt
          have ht_i := htbl_raw ac hac_lt ad had_lt
          rw [beq_iff_eq, ht_i.2.2.2]
          have hsub_l : ∀ x y : Fin 67,
              (BinaryMSZCert.subs67.getD x.val 0 &&& BinaryMSZCert.subs67.getD (join x.val y.val) 0) =
                BinaryMSZCert.subs67.getD x.val 0 := by
            have hchk : (List.range 67).all (fun i => (List.range 67).all (fun j =>
                let mi := BinaryMSZCert.subs67.getD i 0
                (mi &&& BinaryMSZCert.subs67.getD (join i j) 0) == mi)) = true := by decide
            intro x y; exact beq_iff_eq.mp (list_all_range (list_all_range hchk x.val x.isLt) y.val y.isLt)
          rw [← Nat.and_assoc, hsub_l a c, hsub_l a d]
        have hcd_le : h8 (join c.val d.val) ≤ h8 (join ac ad) := by
          apply hmono_nat (join c.val d.val) hcd_lt (join ac ad) hacd_lt
          have ht_cd := htbl_raw c.val c.isLt d.val d.isLt
          have ht_acad := htbl_raw ac hac_lt ad had_lt
          have hsub_r : ∀ x y : Fin 67,
              (BinaryMSZCert.subs67.getD y.val 0 &&& BinaryMSZCert.subs67.getD (join x.val y.val) 0) =
                BinaryMSZCert.subs67.getD y.val 0 := by
            have hchk : (List.range 67).all (fun i => (List.range 67).all (fun j =>
                let mj := BinaryMSZCert.subs67.getD j 0
                (mj &&& BinaryMSZCert.subs67.getD (join i j) 0) == mj)) = true := by decide
            intro x y; exact beq_iff_eq.mp (list_all_range (list_all_range hchk x.val x.isLt) y.val y.isLt)
          rw [beq_iff_eq]
          have hsubs_lt : ∀ i < 67, BinaryMSZCert.subs67.getD i 0 < 65536 := by
            have hchk : (List.range 67).all (fun i => BinaryMSZCert.subs67.getD i 0 < 65536) = true := by decide
            intro i hi; exact of_decide_eq_true (list_all_range hchk i hi)
          apply nat_eq_of_low16_bits _ _ (lt_of_le_of_lt Nat.and_le_left (hsubs_lt _ hcd_lt)) (hsubs_lt _ hcd_lt)
          intro z hz
          rw [bit_and_mask]
          by_cases hcz : ((BinaryMSZCert.subs67.getD (join c.val d.val) 0 >>> z) &&& 1 != 0) = true
          · rw [hcz, Bool.true_and]
            rw [ht_cd.2.2.1, joinMask_bit _ _ z hz] at hcz
            rcases hcz with ⟨x, hx, y, hy, hxc, hyd, hxy⟩
            rw [ht_acad.2.2.1, joinMask_bit _ _ z hz]
            have hx_ac : ((BinaryMSZCert.subs67.getD ac 0 >>> x) &&& 1 != 0) = true := by
              have h1 := congrArg (fun n => (n >>> x) &&& 1 != 0) (hsub_r a c)
              rw [bit_and_mask, hxc, Bool.true_and] at h1
              exact h1
            have hy_ad : ((BinaryMSZCert.subs67.getD ad 0 >>> y) &&& 1 != 0) = true := by
              have h1 := congrArg (fun n => (n >>> y) &&& 1 != 0) (hsub_r a d)
              rw [bit_and_mask, hyd, Bool.true_and] at h1
              exact h1
            exact ⟨x, hx, y, hy, hx_ac, hy_ad, hxy⟩
          · have hfalse : ((BinaryMSZCert.subs67.getD (join c.val d.val) 0 >>> z) &&& 1 != 0) = false := by
              cases hq : ((BinaryMSZCert.subs67.getD (join c.val d.val) 0 >>> z) &&& 1 != 0)
              · rfl
              · exact absurd hq hcz
            rw [hfalse]; simp
        dsimp only [h8, join, inter, ac, ad] at hsm ha_le hcd_le ⊢
        omega
      have hrep_ing : ∀ ri < 55, ∀ c d : Fin 67,
          let (ra, rb) := BinaryMSZCert.nontrivPairReps.getD ri (0, 0)
          h8 ra + h8 rb + h8 (join (join ra rb) c.val) +
            h8 (join (join ra rb) d.val) + h8 (join c.val d.val) ≤
          h8 (join ra rb) + h8 (join ra c.val) + h8 (join ra d.val) +
            h8 (join rb c.val) + h8 (join rb d.val) := by
        have hall55 : BinaryMSZCert.nontrivPairReps.all BinaryMSZCert.checkIngletonPair = true := by
          have hsplit : BinaryMSZCert.nontrivPairReps =
              (BinaryMSZCert.nontrivPairReps.take 11) ++
              ((BinaryMSZCert.nontrivPairReps.drop 11).take 11) ++
              ((BinaryMSZCert.nontrivPairReps.drop 22).take 11) ++
              ((BinaryMSZCert.nontrivPairReps.drop 33).take 11) ++
              ((BinaryMSZCert.nontrivPairReps.drop 44).take 11) := by decide
          rw [hsplit]
          have h0 : (BinaryMSZCert.nontrivPairReps.take 11).all BinaryMSZCert.checkIngletonPair = true :=
            BinaryMSZCert.ingleton_chunk0_ok
          simp [List.all_append, h0, BinaryMSZCert.ingleton_chunk1_ok, BinaryMSZCert.ingleton_chunk2_ok,
            BinaryMSZCert.ingleton_chunk3_ok, BinaryMSZCert.ingleton_chunk4_ok]
        intro ri hri c d
        have hlen : BinaryMSZCert.nontrivPairReps.length = 55 := by decide
        have hmem : BinaryMSZCert.nontrivPairReps.getD ri (0, 0) ∈ BinaryMSZCert.nontrivPairReps := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem (by omega)
        have hpair := List.all_eq_true.mp hall55 _ hmem
        rcases hrep : BinaryMSZCert.nontrivPairReps.getD ri (0, 0) with ⟨ra, rb⟩
        rw [hrep] at hpair
        dsimp only
        have hle_case : ∀ x y : Fin 67, x.val ≤ y.val →
            h8 ra + h8 rb + h8 (join (join ra rb) x.val) +
              h8 (join (join ra rb) y.val) + h8 (join x.val y.val) ≤
            h8 (join ra rb) + h8 (join ra x.val) + h8 (join ra y.val) +
              h8 (join rb x.val) + h8 (join rb y.val) := by
          intro x y hxy
          have hc := list_all_range hpair x.val x.isLt
          have hd' := list_all_range hc (y.val - x.val) (by omega)
          have heq : x.val + (y.val - x.val) = y.val := by omega
          simp only [heq, decide_eq_true_eq] at hd'
          dsimp only [h8, join]
          omega
        by_cases hcd : c.val ≤ d.val
        · exact hle_case c d hcd
        · have := hle_case d c (by omega)
          rw [hjoin_comm d c] at this
          omega
      intro a b c d
      by_cases hab : (BinaryMSZCert.subs67.getD a.val 0 &&& BinaryMSZCert.subs67.getD b.val 0) =
          BinaryMSZCert.subs67.getD a.val 0
      · exact hcomp_case a b c d hab
      · by_cases hba : (BinaryMSZCert.subs67.getD b.val 0 &&& BinaryMSZCert.subs67.getD a.val 0) =
            BinaryMSZCert.subs67.getD b.val 0
        · have := hcomp_case b a c d hba
          rw [hjoin_comm b a] at this
          omega
        · have hsw := BinaryMSZCert.subWits_ok
          unfold BinaryMSZCert.checkSubWits at hsw
          simp only [Bool.and_eq_true, beq_iff_eq] at hsw
          have hsw_a : let w := BinaryMSZCert.subWits.getD a.val (0, 0, 0, 0)
              BinaryMSZCert.isGL3 w.1 w.2.1 w.2.2.1 = true ∧ w.2.2.2 < 11 ∧
              BinaryMSZCert.actSubMask w.1 w.2.1 w.2.2.1 (BinaryMSZCert.subs67.getD a.val 0) =
                BinaryMSZCert.subs67.getD (BinaryMSZCert.canonSubs.getD w.2.2.2 0) 0 := by
            have hzip := List.all_eq_true.mp hsw.2
            have ha_lt_sw : a.val < BinaryMSZCert.subWits.length := by rw [hsw.1]; exact a.isLt
            have hmem : (let (m0, m1, m2, ci) := BinaryMSZCert.subWits[a.val]
                BinaryMSZCert.isGL3 m0 m1 m2 && ci < BinaryMSZCert.canonSubs.length &&
                BinaryMSZCert.actSubMask m0 m1 m2 (BinaryMSZCert.subs67.getD a.val 0) ==
                  BinaryMSZCert.subs67.getD (BinaryMSZCert.canonSubs.getD ci 0) 0) = true := by
              have hlen_z : (List.zipWith (fun i w =>
                  let (m0, m1, m2, ci) := w
                  BinaryMSZCert.isGL3 m0 m1 m2 && ci < BinaryMSZCert.canonSubs.length &&
                  BinaryMSZCert.actSubMask m0 m1 m2 (BinaryMSZCert.subs67.getD i 0) ==
                    BinaryMSZCert.subs67.getD (BinaryMSZCert.canonSubs.getD ci 0) 0)
                  (List.range 67) BinaryMSZCert.subWits).length = 67 := by simp [hsw.1]
              have hget := hzip _ (List.getElem_mem (n := a.val) (by rw [hlen_z]; exact a.isLt))
              simpa [List.getElem_zipWith] using hget
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt_sw]
            have hclen : BinaryMSZCert.canonSubs.length = 11 := by decide
            simp only [Option.getD_some, hclen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmem ⊢
            exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩
          rcases hwa : BinaryMSZCert.subWits.getD a.val (0, 0, 0, 0) with ⟨m0, m1, m2, ci⟩
          rw [hwa] at hsw_a
          obtain ⟨act1, hact1_sub, hact1_h8, hact1_join⟩ := hgl3_act_sub m0 m1 m2 hsw_a.1
          have hca_lt : BinaryMSZCert.canonSubs.getD ci 0 < 67 := by
            have hchk : BinaryMSZCert.canonSubs.all (· < 67) = true := by decide
            have hclen : BinaryMSZCert.canonSubs.length = 11 := by decide
            have hci_lt : ci < 11 := hsw_a.2.1
            have hmem : BinaryMSZCert.canonSubs.getD ci 0 ∈ BinaryMSZCert.canonSubs := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
              exact List.getElem_mem (by omega)
            exact of_decide_eq_true (List.all_eq_true.mp hchk _ hmem)
          have hact1_a : (act1 a).val = BinaryMSZCert.canonSubs.getD ci 0 :=
            hsubs_inj _ (act1 a).isLt _ hca_lt ((hact1_sub a).trans hsw_a.2.2)
          set b' := act1 b
          have hnc' : (BinaryMSZCert.subs67.getD (act1 a).val 0 &&& BinaryMSZCert.subs67.getD b'.val 0) ≠
              BinaryMSZCert.subs67.getD (act1 a).val 0 ∧
              (BinaryMSZCert.subs67.getD (act1 a).val 0 &&& BinaryMSZCert.subs67.getD b'.val 0) ≠
              BinaryMSZCert.subs67.getD b'.val 0 := by
            have hfp := fGL3_props hsw_a.1
            have hand_comm : ∀ x y : Fin 67,
                BinaryMSZCert.actSubMask m0 m1 m2 (BinaryMSZCert.subs67.getD x.val 0 &&& BinaryMSZCert.subs67.getD y.val 0) =
                  (BinaryMSZCert.subs67.getD (act1 x).val 0 &&& BinaryMSZCert.subs67.getD (act1 y).val 0) := by
              intro x y
              rw [hact1_sub x, hact1_sub y]
              apply nat_eq_of_low16_bits _ _ (actSubMask_lt hsw_a.1 _)
                (lt_of_le_of_lt Nat.and_le_left (actSubMask_lt hsw_a.1 _))
              intro z hz
              rw [Bool.eq_iff_iff, actSubMask_bit hsw_a.1 _ z hz, bit_and_mask, Bool.and_eq_true,
                actSubMask_bit hsw_a.1 _ z hz, actSubMask_bit hsw_a.1 _ z hz]
              constructor
              · rintro ⟨w, hw, hmw, rfl⟩
                rw [bit_and_mask, Bool.and_eq_true] at hmw
                exact ⟨⟨w, hw, hmw.1, rfl⟩, ⟨w, hw, hmw.2, rfl⟩⟩
              · rintro ⟨⟨w₁, hw₁, h1, hfz1⟩, ⟨w₂, hw₂, h2, hfz2⟩⟩
                have : w₁ = w₂ := hfp.2.2.1 w₁ hw₁ w₂ hw₂ (hfz1.trans hfz2.symm)
                subst this
                refine ⟨w₁, hw₁, ?_, hfz1⟩
                rw [bit_and_mask, Bool.and_eq_true]; exact ⟨h1, h2⟩
            have hact_inj : ∀ u v : Nat, u < 65536 → v < 65536 →
                BinaryMSZCert.actSubMask m0 m1 m2 u = BinaryMSZCert.actSubMask m0 m1 m2 v → u = v := by
              intro u v hu hv heq
              apply nat_eq_of_low16_bits u v hu hv
              intro x hx
              have h1 := congrArg (fun n => (n >>> fGL3 m0 m1 m2 x) &&& 1 != 0) heq
              rw [Bool.eq_iff_iff, actSubMask_bit hsw_a.1 u _ (hfp.1 x hx),
                actSubMask_bit hsw_a.1 v _ (hfp.1 x hx)] at h1
              rw [Bool.eq_iff_iff]
              constructor
              · intro hux
                obtain ⟨x', hx', hvx', hfx'⟩ := h1.mp ⟨x, hx, hux, rfl⟩
                have : x' = x := hfp.2.2.1 x' hx' x hx hfx'; rwa [← this]
              · intro hvx
                obtain ⟨x', hx', hux', hfx'⟩ := h1.mpr ⟨x, hx, hvx, rfl⟩
                have : x' = x := hfp.2.2.1 x' hx' x hx hfx'; rwa [← this]
            have hsubs_lt : ∀ i < 67, BinaryMSZCert.subs67.getD i 0 < 65536 := by
              have hchk : (List.range 67).all (fun i => BinaryMSZCert.subs67.getD i 0 < 65536) = true := by decide
              intro i hi; exact of_decide_eq_true (list_all_range hchk i hi)
            constructor
            · intro h; apply hab
              apply hact_inj _ _ (lt_of_le_of_lt Nat.and_le_left (hsubs_lt a.val a.isLt)) (hsubs_lt a.val a.isLt)
              rw [hand_comm a b, h, ← hact1_sub a]
            · intro h; apply hba
              apply hact_inj _ _ (lt_of_le_of_lt Nat.and_le_left (hsubs_lt b.val b.isLt)) (hsubs_lt b.val b.isLt)
              rw [Nat.and_comm, hand_comm a b, h, ← hact1_sub b]
          let pwList (idx : Nat) : List (Nat × Nat × Nat × Nat) :=
            match idx with
            | 0 => BinaryMSZCert.pairWits_0 | 1 => BinaryMSZCert.pairWits_1
            | 2 => BinaryMSZCert.pairWits_2 | 3 => BinaryMSZCert.pairWits_3
            | 4 => BinaryMSZCert.pairWits_4 | 5 => BinaryMSZCert.pairWits_5
            | 6 => BinaryMSZCert.pairWits_6 | 7 => BinaryMSZCert.pairWits_7
            | 8 => BinaryMSZCert.pairWits_8 | 9 => BinaryMSZCert.pairWits_9
            | _ => BinaryMSZCert.pairWits_10
          have hpw_ok : BinaryMSZCert.checkPairWits ci (pwList ci) = true := by
            have hci := hsw_a.2.1
            interval_cases ci
            · exact BinaryMSZCert.pairWits_0_ok
            · exact BinaryMSZCert.pairWits_1_ok
            · exact BinaryMSZCert.pairWits_2_ok
            · exact BinaryMSZCert.pairWits_3_ok
            · exact BinaryMSZCert.pairWits_4_ok
            · exact BinaryMSZCert.pairWits_5_ok
            · exact BinaryMSZCert.pairWits_6_ok
            · exact BinaryMSZCert.pairWits_7_ok
            · exact BinaryMSZCert.pairWits_8_ok
            · exact BinaryMSZCert.pairWits_9_ok
            · exact BinaryMSZCert.pairWits_10_ok
          unfold BinaryMSZCert.checkPairWits at hpw_ok
          simp only [Bool.and_eq_true, beq_iff_eq] at hpw_ok
          have hb'_lt_pw : b'.val < (pwList ci).length := by rw [hpw_ok.1]; exact b'.isLt
          have hpw_b : let w := (pwList ci).getD b'.val (0, 0, 0, 0)
              let (n0, n1, n2, ri) := w
              let (ra, rb) := BinaryMSZCert.nontrivPairReps.getD ri (0, 0)
              let ma := BinaryMSZCert.subs67.getD (act1 a).val 0
              let mb := BinaryMSZCert.subs67.getD b'.val 0
              BinaryMSZCert.isGL3 n0 n1 n2 = true ∧ ri < 55 ∧
              ((BinaryMSZCert.actSubMask n0 n1 n2 ma = BinaryMSZCert.subs67.getD ra 0 ∧
                BinaryMSZCert.actSubMask n0 n1 n2 mb = BinaryMSZCert.subs67.getD rb 0) ∨
               (BinaryMSZCert.actSubMask n0 n1 n2 ma = BinaryMSZCert.subs67.getD rb 0 ∧
                BinaryMSZCert.actSubMask n0 n1 n2 mb = BinaryMSZCert.subs67.getD ra 0)) := by
            have hzip := List.all_eq_true.mp hpw_ok.2
            have hlen_z : (List.zipWith (fun b w =>
                let ca := BinaryMSZCert.canonSubs.getD ci 0
                let ma := BinaryMSZCert.subs67.getD ca 0
                let mb := BinaryMSZCert.subs67.getD b 0
                if (ma &&& mb) == ma || (ma &&& mb) == mb then true else
                let (m0, m1, m2, ri) := w
                let (ra, rb) := BinaryMSZCert.nontrivPairReps.getD ri (0, 0)
                let mra := BinaryMSZCert.subs67.getD ra 0; let mrb := BinaryMSZCert.subs67.getD rb 0
                let pa := BinaryMSZCert.actSubMask m0 m1 m2 ma; let pb := BinaryMSZCert.actSubMask m0 m1 m2 mb
                BinaryMSZCert.isGL3 m0 m1 m2 && ri < 55 && ((pa == mra && pb == mrb) || (pa == mrb && pb == mra)))
                (List.range 67) (pwList ci)).length = 67 := by simp [hpw_ok.1]
            have hget := hzip _ (List.getElem_mem (n := b'.val) (by rw [hlen_z]; exact b'.isLt))
            simp only [List.getElem_zipWith, List.getElem_range, ← hact1_a] at hget
            have hcond_false : ((BinaryMSZCert.subs67.getD (act1 a).val 0 &&& BinaryMSZCert.subs67.getD b'.val 0) ==
                BinaryMSZCert.subs67.getD (act1 a).val 0 ||
                (BinaryMSZCert.subs67.getD (act1 a).val 0 &&& BinaryMSZCert.subs67.getD b'.val 0) ==
                BinaryMSZCert.subs67.getD b'.val 0) = false := by
              rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
              exact hnc'
            rw [hcond_false] at hget
            simp only [Bool.false_eq_true, ↓reduceIte] at hget
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb'_lt_pw]
            simp only [id_eq, Option.getD_some, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
              beq_iff_eq] at hget ⊢
            exact ⟨hget.1.1, hget.1.2, hget.2⟩
          rcases hwb : (pwList ci).getD b'.val (0, 0, 0, 0) with ⟨n0, n1, n2, ri⟩
          rcases hrr : BinaryMSZCert.nontrivPairReps.getD ri (0, 0) with ⟨ra, rb⟩
          rw [hwb] at hpw_b
          dsimp only at hpw_b
          rw [hrr] at hpw_b
          obtain ⟨act2, hact2_sub, hact2_h8, hact2_join⟩ := hgl3_act_sub n0 n1 n2 hpw_b.1
          let act : Fin 67 → Fin 67 := fun x => act2 (act1 x)
          have hact_h8 : ∀ x : Fin 67, h8 (act x).val = h8 x.val := fun x =>
            (hact2_h8 (act1 x)).trans (hact1_h8 x)
          have hact_join_eq : ∀ x y : Fin 67,
              join (act x).val (act y).val = (act ⟨join x.val y.val, (htbl_raw x.val x.isLt y.val y.isLt).1⟩).val := by
            intro x y
            have h1 := hact2_join (act1 x) (act1 y)
            have h2 := hact1_join x y
            dsimp only [act, join] at h1 h2 ⊢
            rw [h1]
            exact congrArg (fun z => (act2 z).val) (Fin.ext h2)
          have hrep_lt : ra < 67 ∧ rb < 67 := by
            have hchk : BinaryMSZCert.nontrivPairReps.all (fun p => p.1 < 67 && p.2 < 67) = true := by decide
            have hlen : BinaryMSZCert.nontrivPairReps.length = 55 := by decide
            have hmem : (ra, rb) ∈ BinaryMSZCert.nontrivPairReps := by
              rw [← hrr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
              exact List.getElem_mem (by omega)
            have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hchk (ra, rb) hmem)
            exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
          have hing_act := hrep_ing ri hpw_b.2.1 (act c) (act d)
          rw [hrr] at hing_act
          have hab_eq : ((act a).val = ra ∧ (act b).val = rb) ∨ ((act a).val = rb ∧ (act b).val = ra) := by
            rcases hpw_b.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              exact ⟨hsubs_inj _ (act a).isLt _ hrep_lt.1 ((hact2_sub (act1 a)).trans h1),
                     hsubs_inj _ (act b).isLt _ hrep_lt.2 ((hact2_sub (act1 b)).trans h2)⟩
            · right
              exact ⟨hsubs_inj _ (act a).isLt _ hrep_lt.2 ((hact2_sub (act1 a)).trans h1),
                     hsubs_inj _ (act b).isLt _ hrep_lt.1 ((hact2_sub (act1 b)).trans h2)⟩
          have htr : ∀ x y : Fin 67, h8 (join x.val y.val) = h8 (join (act x).val (act y).val) := by
            intro x y; rw [hact_join_eq x y, hact_h8]
          have htr3 : ∀ x y z : Fin 67,
              h8 (join (join x.val y.val) z.val) = h8 (join (join (act x).val (act y).val) (act z).val) := by
            intro x y z
            have hxy_lt := (htbl_raw x.val x.isLt y.val y.isLt).1
            rw [hact_join_eq x y, hact_join_eq ⟨join x.val y.val, hxy_lt⟩ z, hact_h8]
          rw [← hact_h8 a, ← hact_h8 b, htr3 a b c, htr3 a b d, htr c d,
            htr a b, htr a c, htr a d, htr b c, htr b d]
          rcases hab_eq with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
          · rw [ha_eq, hb_eq]; exact hing_act
          · rw [ha_eq, hb_eq, hjoin_comm ⟨rb, hrep_lt.2⟩ ⟨ra, hrep_lt.1⟩]
            dsimp only at hing_act ⊢
            omega
    intro a b c d
    have h := hing_nat a b c d
    have hq : ((h8 a.val : ℚ) + (h8 b.val : ℚ) + (h8 (join (join a.val b.val) c.val) : ℚ) +
        (h8 (join (join a.val b.val) d.val) : ℚ) + (h8 (join c.val d.val) : ℚ)) ≤
        ((h8 (join a.val b.val) : ℚ) + (h8 (join a.val c.val) : ℚ) + (h8 (join a.val d.val) : ℚ) +
        (h8 (join b.val c.val) : ℚ) + (h8 (join b.val d.val) : ℚ)) := by
      exact_mod_cast h
    dsimp only [h8, join] at hq
    linarith
  · have hterm : ∀ b : Fin 3 → ZMod 2, b ≠ 0 →
        hamming67H (Submodule.span (ZMod 2) {fun i => Fin.cases (1 : ZMod 2) b i}) = 3 / 8 := by
      intro b hb
      set v : Fin 4 → ZMod 2 := fun i => Fin.cases (1 : ZMod 2) b i
      have hv_ne : v ≠ 0 := fun h => (one_ne_zero (α := ZMod 2)) (by simpa [v] using congrFun h 0)
      have hdim1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) = 1 :=
        finrank_span_singleton hv_ne
      unfold hamming67H
      rw [hdim1]
      dsimp only
      have heU_not : (fun i : Fin 4 => if i = 0 then (1 : ZMod 2) else 0) ∉ Submodule.span (ZMod 2) {v} := by
        rw [Submodule.mem_span_singleton]
        rintro ⟨c, hc⟩
        have h0 := congrFun hc 0
        simp only [Pi.smul_apply, smul_eq_mul, v, Fin.cases_zero, mul_one, ↓reduceIte] at h0
        obtain ⟨j, hj⟩ : ∃ j : Fin 3, b j ≠ 0 := Function.ne_iff.mp hb
        have hjs := congrFun hc j.succ
        simp only [Pi.smul_apply, smul_eq_mul, v, Fin.cases_succ, h0, one_mul,
          Fin.succ_ne_zero, ↓reduceIte] at hjs
        exact hj hjs
      have hnotF : ¬ (Submodule.span (ZMod 2) {v} ≤
          ({ carrier := {w : Fin 4 → ZMod 2 | w 0 = 0}
             add_mem' := fun {a b} ha hb => by change a 0 + b 0 = 0; rw [ha, hb, add_zero]
             zero_mem' := rfl
             smul_mem' := fun c {x} ha => by change c * x 0 = 0; rw [ha, mul_zero] } :
             Submodule (ZMod 2) (Fin 4 → ZMod 2))) := by
        intro hle
        have hv_mem : v ∈ Submodule.span (ZMod 2) {v} := Submodule.subset_span (Set.mem_singleton v)
        have h0 : v 0 = 0 := hle hv_mem
        exact (one_ne_zero (α := ZMod 2)) h0
      simp [heU_not, hnotF]
    rw [Finset.sum_congr rfl fun b hb => hterm b (Finset.mem_erase.mp hb).1]
    rw [Finset.sum_const, f2_nz_card]
    norm_num

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
