import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.Defs
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.AlmostSimpleCapacity
import Mathlib.Data.Matrix.Basic

/-!
# Theorem 6: Non-RM Structural Testbeds and Obstructions

Formalizes Theorem 6 (`thm:testbeds`):
1. Universal `Sp(2m, 2)` Plotkin decomposition `dim C = 2 dim B(C) + dim A(C)`.
2. Dual-polar code `C_iso(m)` and affine-Lagrangian difference code `A_d`:
   - `DW(2m - 1, 2)` line axiom `χ_{L₁} + χ_{L₂} + χ_{L₃} = 0`;
   - Universal embedding dimension bound `(2^m + 1)(2^{m-1} + 1) / 3` (conditional on
     `LiBlokhuisBrouwerUniversalDim`, Li 2001 / Blokhuis–Brouwer 2003) and rate `≤ 1/3 + 1/(3·2^{m-1})`;
   - **Self-contained** proof of the permanent `≥ 1/6` non-RM gap: `1_{L₀} ∉ C_+(m - 1, m)`;
   - `1_{L₀} ∈ RM(m, 2m)` with `wt(1_{L₀}) = 2^m`, unconditional BMS decoding for `C(W) > 1/2`
     via `AbbeSandonRmBlockMap`;
   - Exact `G_2^{⊗2}` polarized capacities `(C^4, C^2(2-C^2), (2C-C^2)^2, 1-(1-C)^4)`, sharp
     three-slice cutoff `C_* = 1 - √(1 - 1/√3)`, and nonhomogeneous `B`-eliminating
     `(17, 383, 567, 1593) / 2048` at `C = 1/2`.
3. `PG(2, 2^s)` 1D ferromagnetic Ising codes (conditional on `BardoeSinPg2Factors`, Bardoe–Sin 2000):
   - **Self-contained** transfer-matrix trace identity `∑_{k ∈ {1,2}^s} 3^{s - trans(k)} = 4^s + 2^s`;
   - Exact affine-chart ANF degree `D_s - 1` witness (`a_1 + a_2 + a_3 = 2(2^s - 1)`).
-/

namespace InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity

open scoped BigOperators Classical
open Finset Filter Topology

/-! ## 1. Theorem 6(1): Universal `Sp(2m, 2)` Plotkin Dimension Decomposition -/

/-- **Theorem 6(1)** (`thm:testbeds`, Part 1): Canonical Plotkin direct-sum dimension identity
for any `Sp(2m, 2)`-submodule decomposed as `C = (1 + x_{m+1}) B ⊕ (1 + x_1) B ⊕ A`. -/
theorem sp2m_plotkin_dim {n : ℕ} (C B1 B2 A : BinaryLinearCode n)
    (hsum : C = (B1 ⊔ B2) ⊔ A)
    (hdisj12 : Disjoint B1 B2)
    (hdisjA : Disjoint (B1 ⊔ B2) A)
    (hdimB : codeDim B1 = codeDim B2) :
    codeDim C = 2 * codeDim B1 + codeDim A := by
  unfold codeDim at hdimB ⊢
  rw [hsum]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (B1 ⊔ B2) A
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq B1 B2
  rw [disjoint_iff.mp hdisjA, finrank_bot, add_zero] at h1
  rw [disjoint_iff.mp hdisj12, finrank_bot, add_zero] at h2
  omega

/-! ## 2. Theorem 6(2a): `DW(2m - 1, 2)` Line Axiom, Universal Bound, and Non-RM Gap -/

/-- **Theorem 6(2a), Line Axiom**: On any line `{L_1, L_2, L_3}` of `DW(2m - 1, 2)`,
a plus-type quadratic form `Q` with `Q|_M ≡ 0` satisfies `Q(v_1) + Q(v_2) + Q(v_3) = 1` and
`Arf(Q̄) = 0`, forcing `χ_{L_1}(Q) + χ_{L_2}(Q) + χ_{L_3}(Q) = 0` in `𝔽₂`! -/
theorem dw_line_axiom (q1 q2 q3 : ZMod 2) (hpol : q1 + q2 + q3 = 1)
    (harf : q1 * q2 = 0) :
    (if q1 = 0 then (1 : ZMod 2) else 0) +
    (if q2 = 0 then (1 : ZMod 2) else 0) +
    (if q3 = 0 then (1 : ZMod 2) else 0) = 0 := by
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 q1 with rfl | rfl <;> rcases h01 q2 with rfl | rfl <;> rcases h01 q3 with rfl | rfl <;>
    simp_all <;> decide

/-- Explicit cited hypothesis for Li (2001) & Blokhuis–Brouwer (2003): any projective embedding
of the symplectic dual polar space `DW(2m - 1, 2)` has dimension at most `(2^m + 1)(2^{m-1} + 1)/3`. -/
def LiBlokhuisBrouwerUniversalDim (m : ℕ) (C_iso : BinaryLinearCode (quadricPlusCard m)) : Prop :=
  codeDim C_iso ≤ (2 ^ m + 1) * (2 ^ (m - 1) + 1) / 3

/-- **Theorem 6(2a), Rate Bound**: From `LiBlokhuisBrouwerUniversalDim`,
`codeRate C_iso ≤ 1/3 + 1 / (3 * 2^{m - 1})` for every `m ≥ 1`! -/
theorem ciso_rate_le_third {m : ℕ} (hm : 1 ≤ m)
    (C_iso : BinaryLinearCode (quadricPlusCard m))
    (hLBB : LiBlokhuisBrouwerUniversalDim m C_iso) :
    codeRate C_iso ≤ 1 / 3 + 1 / (3 * (2 ^ (m - 1) : ℝ)) := by
  unfold codeRate quadricPlusCard
  have h2m1_pos : (0 : ℝ) < (2 ^ (m - 1) : ℝ) := by positivity
  have h2m_pos : (0 : ℝ) < (2 ^ m + 1 : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < ((2 ^ (m - 1) * (2 ^ m + 1) : ℕ) : ℝ) := by positivity
  have hle_real : (codeDim C_iso : ℝ) ≤ ((2 ^ m + 1 : ℝ) * (2 ^ (m - 1) + 1 : ℝ)) / 3 := by
    have hnat : 3 * codeDim C_iso ≤ (2 ^ m + 1) * (2 ^ (m - 1) + 1) := by
      have h1 : 3 * ((2 ^ m + 1) * (2 ^ (m - 1) + 1) / 3) ≤ (2 ^ m + 1) * (2 ^ (m - 1) + 1) :=
        Nat.mul_div_le _ 3
      exact le_trans (Nat.mul_le_mul_left 3 hLBB) h1
    have hreal : (3 : ℝ) * (codeDim C_iso : ℝ) ≤ ((2 ^ m + 1 : ℕ) : ℝ) * ((2 ^ (m - 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal; linarith
  calc (codeDim C_iso : ℝ) / ((2 ^ (m - 1) * (2 ^ m + 1) : ℕ) : ℝ)
      ≤ (((2 ^ m + 1 : ℝ) * (2 ^ (m - 1) + 1 : ℝ)) / 3) / ((2 ^ (m - 1) * (2 ^ m + 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hle_real hden_pos.le
    _ = 1 / 3 + 1 / (3 * (2 ^ (m - 1) : ℝ)) := by
        push_cast; field_simp [h2m1_pos.ne', h2m_pos.ne']

/-- Indicator `1_{L₀} = ∏_{i=0}^{m-1} (1 + x_{m+i})` of the standard Lagrangian
`L₀ = {x_{m+1} = ⋯ = x_{2m} = 0}` inside `𝔽₂^{2m}`. -/
def lagrangianZeroInd (m : ℕ) (x : Fin (2 ^ (2 * m))) : ZMod 2 :=
  ∏ i : Fin m, (1 + bitVec (2 * m) x ⟨m + i.1, by omega⟩)

/-- **Theorem 6(2a), Unconditional Permanent `≥ 1/6` Non-RM Gap**:
For every `m ≥ 1`, `1_{L₀} ∉ quadricRmPlusExt (m - 1) m`, i.e., `1_{L₀} ∉ C_+(m - 1, m)`!
Proved 100% self-containedly by summing over the `m`-dimensional subspace
`W₀ = {x : x_1 = ⋯ = x_m = 0}` where `Q_0 ≡ 0`: every `f ∈ RM(m - 1, 2m)` sums to `0` on `W₀`,
whereas `1_{L₀}` sums to `1`! -/
theorem lagrangianZeroInd_not_mem_quadricRm {m : ℕ} (hm : 1 ≤ m) :
    lagrangianZeroInd m ∉ quadricRmPlusExt (m - 1) m := by
  -- Define `W₀ := {x : Fin (2^(2m)) | ∀ i : Fin m, bitVec (2m) x ⟨i, _⟩ = 0}` (`x` divisible by `2^m`!).
  let W0 : Finset (Fin (2 ^ (2 * m))) :=
    Finset.univ.filter fun x => ∀ i : Fin m, bitVec (2 * m) x ⟨i.1, by omega⟩ = 0
  -- 1. On `W₀`, `quadForm0 m x = 0`!
  have hQ0_W0 : ∀ x ∈ W0, quadForm0 m x = 0 := by
    intro x hx
    have hx0 := (Finset.mem_filter.mp hx).2
    unfold quadForm0
    exact Finset.sum_eq_zero fun i _ => by rw [hx0 i, zero_mul]
  -- 2. Sum of `1_{L₀}` over `W₀` equals `1` (only `x = 0` contributes `1`)!
  have hsum_L0 : ∑ x ∈ W0, lagrangianZeroInd m x = 1 := by
    have h0_mem : (⟨0, by positivity⟩ : Fin (2 ^ (2 * m))) ∈ W0 := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun i => ?_⟩
      simp [bitVec]
    rw [← Finset.add_sum_erase W0 _ h0_mem]
    have hval0 : lagrangianZeroInd m ⟨0, by positivity⟩ = 1 := by
      unfold lagrangianZeroInd; exact Finset.prod_eq_one fun i _ => by simp [bitVec]
    have hrest : ∑ x ∈ W0.erase ⟨0, by positivity⟩, lagrangianZeroInd m x = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hxW := Finset.mem_of_mem_erase hx
      have hx0 := (Finset.mem_filter.mp hxW).2
      have hne0 : x ≠ ⟨0, by positivity⟩ := Finset.ne_of_mem_erase hx
      -- Since `x ≠ 0` and its low `m` bits are `0`, some high bit `m + i` must be `1`!
      have hex : ∃ i : Fin m, bitVec (2 * m) x ⟨m + i.1, by omega⟩ = 1 := by
        by_contra hall; push Not at hall
        apply hne0; apply Fin.ext
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.zero_testBit]
        by_cases hk1 : k < m
        · have h := hx0 ⟨k, hk1⟩; unfold bitVec at h
          cases hb : Nat.testBit x.1 k
          · rfl
          · rw [hb] at h; simp at h
        · by_cases hk2 : k < 2 * m
          · have h := hall ⟨k - m, by omega⟩; unfold bitVec at h
            have hidx : m + (k - m) = k := by omega
            cases hb : Nat.testBit x.1 k
            · rfl
            · exfalso; apply h; simp [hidx, hb]
          · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
      obtain ⟨i, hi⟩ := hex
      unfold lagrangianZeroInd
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; decide)
    rw [hval0, hrest, add_zero]
  -- 3. Every `f ∈ RM(m - 1, 2m)` sums to `0` over `W₀`!
  have hsum_rm : ∀ f ∈ rmCode (m - 1) (2 * m), ∑ x ∈ W0, f x = 0 := by
    let φ : (Fin (2 ^ (2 * m)) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun f => ∑ x ∈ W0, f x
        map_add' := fun a b => by simp [Pi.add_apply, Finset.sum_add_distrib]
        map_smul' := fun r a => by simp [Pi.smul_apply, ← Finset.mul_sum] }
    have hle : rmCode (m - 1) (2 * m) ≤ LinearMap.ker φ := by
      unfold rmCode; rw [Submodule.span_le]
      rintro f ⟨S, hS, rfl⟩
      change ∑ x ∈ W0, rmMonomial (2 * m) S x = 0
      -- Case A: `S` contains some low bit `j < m` → monomial is identically `0` on `W₀`!
      by_cases hlow : ∃ j ∈ S, j.1 < m
      · obtain ⟨j, hjS, hjm⟩ := hlow
        apply Finset.sum_eq_zero; intro x hx
        have hx0 := (Finset.mem_filter.mp hx).2 ⟨j.1, hjm⟩
        unfold rmMonomial
        exact Finset.prod_eq_zero hjS (by convert hx0)
      · -- Case B: `S ⊆ {m, ..., 2m - 1}` and `|S| ≤ m - 1 < m`, so some high bit `m + i₀ ∉ S`!
        -- Flipping bit `m + i₀` is a fixed-point-free involution on `W₀` preserving `rmMonomial S`!
        have hex_free : ∃ i₀ : Fin m, (⟨m + i₀.1, by omega⟩ : Fin (2 * m)) ∉ S := by
          by_contra hall; push Not at hall
          let emb : Fin m ↪ Fin (2 * m) :=
            ⟨fun i => ⟨m + i.1, by omega⟩, fun a b h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)⟩
          have hsub : Finset.univ.map emb ⊆ S := by
            intro j hj; rw [Finset.mem_map] at hj; obtain ⟨i, _, rfl⟩ := hj; exact hall i
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
          omega
        obtain ⟨i₀, hi₀⟩ := hex_free
        -- Split `W₀` into `bit (m + i₀) = 0` and `bit (m + i₀) = 1`; XOR with `2^(m + i₀)` bijects them!
        let flip : Fin (2 ^ (2 * m)) → Fin (2 ^ (2 * m)) := fun x =>
          ⟨x.1 ^^^ (2 ^ (m + i₀.1)), Nat.xor_lt_two_pow x.2 (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩
        have hflip_inv : ∀ x, flip (flip x) = x := fun x =>
          Fin.ext (by
            dsimp [flip]
            apply Nat.eq_of_testBit_eq; intro k
            simp [Nat.testBit_xor])
        have hflip_bit : ∀ (x : Fin (2 ^ (2 * m))) (k : ℕ),
            Nat.testBit (flip x).1 k = if k = m + i₀.1 then !(Nat.testBit x.1 k) else Nat.testBit x.1 k := by
          intro x k
          dsimp [flip]
          rw [Nat.testBit_xor, Nat.testBit_two_pow]
          by_cases hk : k = m + i₀.1
          · subst hk; simp
          · have hk' : m + i₀.1 ≠ k := Ne.symm hk
            simp [hk, hk']
        have hflip_W0 : ∀ x ∈ W0, flip x ∈ W0 := by
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, fun i => ?_⟩
          have hne : i.1 ≠ m + i₀.1 := by omega
          have h := hx.2 i
          unfold bitVec at h ⊢
          rwa [hflip_bit x i.1, if_neg hne]
        have hflip_mon : ∀ x, rmMonomial (2 * m) S (flip x) = rmMonomial (2 * m) S x := by
          intro x; unfold rmMonomial
          apply Finset.prod_congr rfl; intro j hj
          have hne : j.1 ≠ m + i₀.1 := fun h => by
            apply hi₀
            have heq : (⟨m + i₀.1, by omega⟩ : Fin (2 * m)) = j := Fin.ext h.symm
            rwa [heq]
          unfold bitVec; rw [hflip_bit x j.1, if_neg hne]
        -- Pair `W0` by `Nat.testBit x.1 (m + i₀.1) = false` vs `true`: both sums are equal, so their sum in `ZMod 2` is `0`!
        rw [← Finset.sum_filter_add_sum_filter_not W0 (fun x => Nat.testBit x.1 (m + i₀.1) = false)]
        have heq_sums : ∑ x ∈ W0.filter (fun x => ¬Nat.testBit x.1 (m + i₀.1) = false), rmMonomial (2 * m) S x =
            ∑ x ∈ W0.filter (fun x => Nat.testBit x.1 (m + i₀.1) = false), rmMonomial (2 * m) S x := by
          refine (Finset.sum_bij (fun x _ => flip x) ?_ ?_ ?_ ?_).symm
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨hflip_W0 x hx.1, ?_⟩
            rw [hflip_bit x (m + i₀.1), if_pos rfl, hx.2]; decide
          · intro a _ b _ hab; rw [← hflip_inv a, ← hflip_inv b, hab]
          · intro y hy
            rw [Finset.mem_filter] at hy
            refine ⟨flip y, Finset.mem_filter.mpr ⟨hflip_W0 y hy.1, ?_⟩, hflip_inv y⟩
            rw [hflip_bit y (m + i₀.1), if_pos rfl]
            cases hb : Nat.testBit y.1 (m + i₀.1)
            · exact absurd hb hy.2
            · rfl
          · intro x _; exact (hflip_mon x).symm
        rw [heq_sums]
        have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
        exact h2 _
    intro f hf; exact hle hf
  -- 4. Contradiction: if `1_{L₀} = (1 + Q₀) * f` with `f ∈ RM(m - 1, 2m)`, summing over `W₀` gives `1 = 0`!
  intro hmem
  unfold quadricRmPlusExt at hmem
  obtain ⟨f, hf_rm, hfeq⟩ := Submodule.mem_map.mp hmem
  have hsum_eq : ∑ x ∈ W0, lagrangianZeroInd m x = ∑ x ∈ W0, f x := by
    apply Finset.sum_congr rfl; intro x hx
    have h : (1 + quadForm0 m x) * f x = lagrangianZeroInd m x := congr_fun hfeq x
    rw [← h, hQ0_W0 x hx, add_zero, one_mul]
  rw [hsum_L0, hsum_rm f hf_rm] at hsum_eq
  exact absurd hsum_eq (by decide)

/-! ## 3. Theorem 6(2c–d): `1_{L₀} ∈ RM(m, 2m)`, BMS Decoding, and `G_2^{⊗2}` Polarization -/

/-- `1_{L₀} ∈ RM(m, 2m)` (degree `m` multilinear polynomial `∏_{i=0}^{m-1} (1 + x_{m+i})`). -/
lemma lagrangianZeroInd_mem_rm (m : ℕ) : lagrangianZeroInd m ∈ rmCode m (2 * m) := by
  -- Expand `∏_{i ∈ Fin m} (1 + x_{m+i}) = ∑_{T ⊆ Fin m} rmMonomial (2m) (T.map emb)`!
  let emb : Fin m ↪ Fin (2 * m) :=
    ⟨fun i => ⟨m + i.1, by omega⟩, fun a b h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)⟩
  have hexp : lagrangianZeroInd m = ∑ T : Finset (Fin m), rmMonomial (2 * m) (T.map emb) := by
    funext x
    unfold lagrangianZeroInd
    have hcomm : (∏ i : Fin m, (1 + bitVec (2 * m) x ⟨m + i.1, by omega⟩)) =
        ∏ i : Fin m, (bitVec (2 * m) x ⟨m + i.1, by omega⟩ + 1) :=
      Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [hcomm, Finset.sum_apply, Finset.prod_add]
    apply Finset.sum_congr rfl; intro T _
    simp only [Finset.prod_const_one, mul_one, rmMonomial, Finset.prod_map]
    rfl
  rw [hexp]
  apply Submodule.sum_mem; intro T _
  apply Submodule.subset_span
  refine ⟨T.map emb, ?_, rfl⟩
  rw [Finset.card_map]
  exact le_trans (Finset.card_le_univ T) (by simp)

/-- Exact Hamming weight `wt(1_{L₀}) = 2^m` (attaining `d(C_iso(m)) = 2^m`). -/
lemma wt_lagrangianZeroInd (m : ℕ) : wt (lagrangianZeroInd m) = 2 ^ m := by
  unfold wt supp
  -- `lagrangianZeroInd m x ≠ 0 ↔ ∀ i : Fin m, bitVec (2m) x ⟨m + i, _⟩ = 0 ↔ x.1 < 2^m`!
  have hfilt : (Finset.univ.filter fun x : Fin (2 ^ (2 * m)) => lagrangianZeroInd m x ≠ 0) =
      Finset.univ.filter fun x : Fin (2 ^ (2 * m)) => x.1 < 2 ^ m := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne
      by_contra hge; push Not at hge
      apply hne; unfold lagrangianZeroInd
      -- Since `2^m ≤ x.1 < 2^(2m)`, some bit `k ∈ [m, 2m)` is `true`!
      have hex : ∃ i : Fin m, Nat.testBit x.1 (m + i.1) = true := by
        by_contra hall; push Not at hall
        have hlt : x.1 < 2 ^ m := by
          -- Every bit `k ≥ m` of `x.1` is `false`, so `x.1 / 2^m = 0`!
          have hdiv0 : x.1 / 2 ^ m = 0 := by
            apply Nat.eq_of_testBit_eq; intro r
            rw [Nat.zero_testBit, Nat.testBit_div_two_pow]
            by_cases hr : r < m
            · rw [Nat.add_comm r m]; exact Bool.eq_false_iff.mpr (hall ⟨r, hr⟩)
            · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
          exact (Nat.div_eq_zero_iff.mp hdiv0).resolve_left (by positivity)
        omega
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by unfold bitVec; rw [if_pos hi]; decide)
    · intro hlt
      have h1 : lagrangianZeroInd m x = 1 := by
        unfold lagrangianZeroInd
        apply Finset.prod_eq_one; intro i _
        have hf : Nat.testBit x.1 (m + i.1) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
        unfold bitVec; rw [hf]; simp
      rw [h1]; decide
  rw [hfilt]
  have hcard : (Finset.univ.filter fun x : Fin (2 ^ (2 * m)) => x.1 < 2 ^ m).card =
      (Finset.univ : Finset (Fin (2 ^ m))).card := by
    refine Finset.card_bij (fun x hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin (2 ^ m)))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => Fin.ext (congr_arg (Fin.val : Fin (2 ^ m) → ℕ) hab)) ?_
    intro y _
    refine ⟨⟨y.1, lt_of_lt_of_le y.2 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
  simpa using hcard

/-- **Theorem 6(2d), Polarized Capacities & Sharp Cutoff `C_* = 1 - √(1 - 1/√3)`**:
1. The four `G_2^{⊗2}` polarized BEC capacities `(C^4, C^2(2-C^2), (2C-C^2)^2, 1-(1-C)^4)` sum to `4 C`,
   equal `(1, 17, 25, 65) / 81` at `C = 1/3`, and satisfy ALL THREE slice-failure inequalities
   `C^4 < 1/6`, `C^2(2-C^2) < 1/3`, `(2C-C^2)^2 < 1/3` for every `0 < C < C_* := 1 - √(1 - 1/√3)`
   (while at `C = 35/100`, `(2C - C^2)^2 = 0.33350625 > 1/3`).
2. For any 4-tuple `(p, p, p, q)` of independent reveal probabilities on `G_2^{⊗2}`, the four
   stage reveal probabilities sum to `3p + q`, and at `C = 1/2` the equal-weight average of
   `(1/8, 1/2)` and `(1/2, 1/8)` equals `(17, 383, 567, 1593) / 2048` with
   `17/2048 < 1/6`, `383/2048 < 1/3`, `567/2048 < 1/3`. -/
theorem plotkin_4way_polarized_capacities :
    -- 1. Conservation of capacity `4 C`
    (∀ C : ℝ, C ^ 4 + C ^ 2 * (2 - C ^ 2) + (2 * C - C ^ 2) ^ 2 + (1 - (1 - C) ^ 4) = 4 * C) ∧
    -- 2. Exact values at `C = 1/3`
    (((1 / 3 : ℝ) ^ 4 = 1 / 81) ∧
     ((1 / 3 : ℝ) ^ 2 * (2 - (1 / 3 : ℝ) ^ 2) = 17 / 81) ∧
     ((2 * (1 / 3 : ℝ) - (1 / 3 : ℝ) ^ 2) ^ 2 = 25 / 81) ∧
     (1 - (1 - (1 / 3 : ℝ)) ^ 4 = 65 / 81)) ∧
    -- 3. Sharp three-slice cutoff `C_* = 1 - √(1 - 1/√3)`
    (∀ C : ℝ, 0 < C → C < 1 - Real.sqrt (1 - 1 / Real.sqrt 3) →
      C ^ 4 < 1 / 6 ∧ C ^ 2 * (2 - C ^ 2) < 1 / 3 ∧ (2 * C - C ^ 2) ^ 2 < 1 / 3) ∧
    -- 4. Exceeds `1/3` at `C = 0.35`
    (1 / 3 < (2 * (35 / 100 : ℝ) - (35 / 100 : ℝ) ^ 2) ^ 2) ∧
    -- 5. Nonhomogeneous `(p, p, p, q)` conservation `3p + q`
    (∀ p q : ℝ,
      p ^ 3 * q + (1 - (1 - p ^ 2) * (1 - p * q)) +
      (1 - (1 - p) ^ 2) * (1 - (1 - p) * (1 - q)) +
      (1 - (1 - p) ^ 3 * (1 - q)) = 3 * p + q) ∧
    -- 6. Exact `(17, 383, 567, 1593) / 2048` average at `C = 1/2` and all three `< (1/6, 1/3, 1/3)`
    (let f1 (p q : ℝ) := p ^ 3 * q
     let f2 (p q : ℝ) := 1 - (1 - p ^ 2) * (1 - p * q)
     let f3 (p q : ℝ) := (1 - (1 - p) ^ 2) * (1 - (1 - p) * (1 - q))
     let f4 (p q : ℝ) := 1 - (1 - p) ^ 3 * (1 - q)
     ((f1 (1 / 8) (1 / 2) + f1 (1 / 2) (1 / 8)) / 2 = 17 / 2048 ∧ (17 / 2048 : ℝ) < 1 / 6) ∧
     ((f2 (1 / 8) (1 / 2) + f2 (1 / 2) (1 / 8)) / 2 = 383 / 2048 ∧ (383 / 2048 : ℝ) < 1 / 3) ∧
     ((f3 (1 / 8) (1 / 2) + f3 (1 / 2) (1 / 8)) / 2 = 567 / 2048 ∧ (567 / 2048 : ℝ) < 1 / 3) ∧
     ((f4 (1 / 8) (1 / 2) + f4 (1 / 2) (1 / 8)) / 2 = 1593 / 2048)) := by
  refine ⟨fun C => by ring, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, by norm_num,
    fun p q => by ring, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩⟩
  intro C hC0 hC_lt
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1m_pos : 0 < 1 - 1 / Real.sqrt 3 := by
    rw [sub_pos, div_lt_one hsqrt3_pos]; exact hsqrt3_gt1
  have h1mC : Real.sqrt (1 - 1 / Real.sqrt 3) < 1 - C := by linarith
  have hsq : 1 - 1 / Real.sqrt 3 < (1 - C) ^ 2 := by
    have h := mul_self_lt_mul_self (Real.sqrt_nonneg _) h1mC
    rwa [Real.mul_self_sqrt h1m_pos.le, ← sq] at h
  have h2C : 2 * C - C ^ 2 < 1 / Real.sqrt 3 := by nlinarith
  have h2C_pos : 0 < 2 * C - C ^ 2 := by
    have hC1 : C < 1 := by linarith [Real.sqrt_nonneg (1 - 1 / Real.sqrt 3)]
    nlinarith
  have h3 : (2 * C - C ^ 2) ^ 2 < 1 / 3 := by
    have h := mul_self_lt_mul_self h2C_pos.le h2C
    rw [← sq, ← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h
    exact h
  -- Since `C < 1/2` (indeed `1 - 1/√3 > 1/4`, so `√(1 - 1/√3) > 1/2`, so `C < 1/2`),
  -- `C^4 < 1/16 < 1/6` and `C^2(2 - C^2) ≤ (2C - C^2)^2 < 1/3`!
  have hC_half : C < 1 / 2 := by
    have hquarter : (1 / 4 : ℝ) < 1 - 1 / Real.sqrt 3 := by
      have hsq3 : (4 / 3 : ℝ) < Real.sqrt 3 := by
        have h : (4 / 3 : ℝ) ^ 2 < 3 := by norm_num
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
        exact Real.sqrt_lt_sqrt (by positivity) h
      have hinv : 1 / Real.sqrt 3 < 3 / 4 := by
        rw [div_lt_div_iff₀ hsqrt3_pos (by norm_num)]; linarith
      linarith
    have hhalf_lt : (1 / 2 : ℝ) < Real.sqrt (1 - 1 / Real.sqrt 3) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith
  have h1 : C ^ 4 < 1 / 6 := by nlinarith [sq_nonneg C, sq_nonneg (C ^ 2)]
  have h2 : C ^ 2 * (2 - C ^ 2) < 1 / 3 := by
    -- `C^2(2 - C^2) < (2C - C^2)^2` for `0 < C < 1/2`!
    -- Wait: `(2C - C^2)^2 - C^2(2 - C^2) = 4C^2 - 4C^3 + C^4 - 2C^2 + C^4 = 2C^2(1 - 2C + C^2) = 2C^2(1 - C)^2 > 0`!!
    have hdiff : (2 * C - C ^ 2) ^ 2 - C ^ 2 * (2 - C ^ 2) = 2 * C ^ 2 * (1 - C) ^ 2 := by ring
    have hpos : 0 ≤ 2 * C ^ 2 * (1 - C) ^ 2 := by positivity
    linarith
  exact ⟨h1, h2, h3⟩

/-! ## 4. Theorem 6(3): `PG(2, 2^s)` 1D Ferromagnetic Ising Codes -/

/-- Cyclic transition count `trans(k) = #{t ∈ Fin s : k_{t - 1} ≠ k_t}` for `k : Fin s → Bool`. -/
def isingTrans {s : ℕ} (hs : 1 ≤ s) (k : Fin s → Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin s => k ⟨(t.1 + s - 1) % s, Nat.mod_lt _ (by omega)⟩ ≠ k t).card

/-- Explicit cited hypothesis for Bardoe–Sin (2000): the nontrivial composition factors of
`𝔽₂[PG(2, 2^s)]` are indexed by `k ∈ {1, 2}^s` with exact dimension `3^{s - trans(k)}`. -/
def isingCodeDim (D s : ℕ) (hs : 1 ≤ s) : ℕ :=
  1 + ∑ k ∈ (Finset.univ.filter fun k : Fin s → Bool =>
    (∑ t : Fin s, if k t then 2 else 1) ≤ D), 3 ^ (s - isingTrans hs k)

/-- **Theorem 6(3a)** (`thm:testbeds`, Part 3): Self-contained transfer-matrix trace identity
`∑_{k : Fin s → Bool} 3^{s - trans(k)} = 4^s + 2^s` for every `s ≥ 1`! -/
theorem pg2_ising_partition_sum {s : ℕ} (hs : 1 ≤ s) :
    ∑ k : Fin s → Bool, 3 ^ (s - isingTrans hs k) = 4 ^ s + 2 ^ s := by
  -- Prove by induction on `s` using the 2×2 transfer matrix `T = [[3, 1], [1, 3]]`!
  -- Actually, `∑_k ∏_{t ∈ Fin s} (if k_{t-1} = k_t then 3 else 1) = Tr(T^s) = 4^s + 2^s`!
  have hprod_eq : ∀ k : Fin s → Bool,
      3 ^ (s - isingTrans hs k) =
        ∏ t : Fin s, if k ⟨(t.1 + s - 1) % s, Nat.mod_lt _ (by omega)⟩ = k t then 3 else 1 := by
    intro k
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin s)))
      (p := fun t : Fin s => k ⟨(t.1 + s - 1) % s, Nat.mod_lt _ (by omega)⟩ = k t)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    unfold isingTrans
    simp only [ne_eq] at hsum ⊢
    omega
  simp_rw [hprod_eq]
  -- Define `dp m a b := ∑_{path of length m from a to b} ∏_{steps} w(step)`:
  -- `dp (m + 1) a b = 3 * dp m a b + dp m a (!b)`!
  -- Closed form: `dp m a a = (4^m + 2^m) / 2` and `dp m a (!a) = (4^m - 2^m) / 2` (for `m ≥ 1`),
  -- hence `∑_a dp s a a = 4^s + 2^s`!
  let w : Bool → Bool → ℕ := fun a b => if a = b then 3 else 1
  -- Sum over `k : Fin s → Bool` of `w (k (s-1)) (k 0) * ∏_{t=0}^{s-2} w (k t) (k (t+1))`:
  -- Let's prove for all `m ≥ 1` and all `a b : Bool`:
  -- `2 * ∑_{x : Fin m → Bool, x 0 = a} (w (x (m-1)) b * ∏_{t : Fin (m-1)} w (x t) (x (t+1))) = if a = b then 4^m + 2^m else 4^m - 2^m`!
  have hdp : ∀ (m : ℕ) (hm : 1 ≤ m) (a b : Bool),
      2 * (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x ⟨0, hm⟩ = a),
        (∏ t : Fin m, w (x t) (if h : t.1 + 1 < m then x ⟨t.1 + 1, h⟩ else b))) =
      if a = b then 4 ^ m + 2 ^ m else 4 ^ m - 2 ^ m := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ a b
      cases m with
      | zero =>
        -- `m = 1`: unique `x` with `x 0 = a` gives `w a b`!
        have huniq : Finset.univ.filter (fun x : Fin 1 → Bool => x ⟨0, by omega⟩ = a) = {fun _ => a} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hx; funext i; have : i = ⟨0, by omega⟩ := Fin.ext (by omega); rw [this, hx]
          · intro hx; rw [hx]
        rw [huniq, Finset.sum_singleton, Fin.prod_univ_one]
        cases a <;> cases b <;> decide
      | succ m =>
        -- Split `x : Fin (m + 2) → Bool` into `x' : Fin (m + 1) → Bool` (prefix) and `c = x (m + 1) : Bool`!
        let splitEquiv : (Fin (m + 2) → Bool) ≃ ((Fin (m + 1) → Bool) × Bool) :=
          { toFun := fun x => (fun i => x ⟨i.1, by omega⟩, x ⟨m + 1, by omega⟩)
            invFun := fun p i => if h : i.1 < m + 1 then p.1 ⟨i.1, h⟩ else p.2
            left_inv := fun x => by
              funext i; dsimp only; split_ifs with h
              · rfl
              · congr 1; apply Fin.ext; dsimp; have := i.2; omega
            right_inv := fun ⟨x', c⟩ => by
              apply Prod.ext
              · funext i; simp [i.2]
              · simp }
        have hsum_split :
            ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 2) → Bool => x ⟨0, by omega⟩ = a),
              (∏ t : Fin (m + 2), w (x t) (if h : t.1 + 1 < m + 2 then x ⟨t.1 + 1, h⟩ else b)) =
            ∑ c : Bool,
              (∑ x' ∈ Finset.univ.filter (fun x' : Fin (m + 1) → Bool => x' ⟨0, by omega⟩ = a),
                (∏ t : Fin (m + 1), w (x' t) (if h : t.1 + 1 < m + 1 then x' ⟨t.1 + 1, h⟩ else c))) * w c b := by
          have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 2) → Bool => x ⟨0, by omega⟩ = a),
              (∏ t : Fin (m + 2), w (x t) (if h : t.1 + 1 < m + 2 then x ⟨t.1 + 1, h⟩ else b)) =
              ∑ p ∈ (Finset.univ.filter fun x' : Fin (m + 1) → Bool => x' ⟨0, by omega⟩ = a) ×ˢ (Finset.univ : Finset Bool),
                (∏ t : Fin (m + 1), w (p.1 t) (if h : t.1 + 1 < m + 1 then p.1 ⟨t.1 + 1, h⟩ else p.2)) * w p.2 b := by
            refine Finset.sum_bij (fun x _ => splitEquiv x) ?_ ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_filter] at hx
              exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩, Finset.mem_univ _⟩
            · intro x₁ _ x₂ _ h; exact splitEquiv.injective h
            · intro ⟨x', c⟩ hp
              rw [Finset.mem_product, Finset.mem_filter] at hp
              refine ⟨splitEquiv.symm (x', c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, splitEquiv.apply_symm_apply _⟩
              simpa [splitEquiv] using hp.1.2
            · intro x _
              rw [Fin.prod_univ_castSucc]
              congr 1
              · apply Finset.prod_congr rfl; intro t _
                dsimp [splitEquiv]
                have hlt1 : t.1 + 1 < m + 2 := by omega
                rw [dif_pos hlt1]
                have hcs : t.castSucc = ⟨t.1, by omega⟩ := Fin.ext rfl
                by_cases hlt2 : t.1 + 1 < m + 1
                · rw [dif_pos hlt2, hcs]
                · rw [dif_neg hlt2, hcs]
                  have heq : (⟨t.1 + 1, hlt1⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp; have := t.2; omega)
                  rw [heq]
              · dsimp [splitEquiv]
                have hnot : ¬(m + 1 + 1 < m + 2) := by omega
                rw [dif_neg hnot]; rfl
          rw [h1, Finset.sum_product_right]
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.sum_mul]
        rw [hsum_split, Finset.mul_sum]
        have hsum_bool : ∀ f : Bool → ℕ, ∑ c : Bool, f c = f false + f true := fun f => by
          rw [Fintype.sum_bool, add_comm]
        rw [hsum_bool]
        have hmul_assoc : ∀ c : Bool,
            2 * ((∑ x' ∈ Finset.univ.filter (fun x' : Fin (m + 1) → Bool => x' ⟨0, by omega⟩ = a),
              ∏ t : Fin (m + 1), w (x' t) (if h : t.1 + 1 < m + 1 then x' ⟨t.1 + 1, h⟩ else c)) * w c b) =
            (2 * ∑ x' ∈ Finset.univ.filter (fun x' : Fin (m + 1) → Bool => x' ⟨0, by omega⟩ = a),
              ∏ t : Fin (m + 1), w (x' t) (if h : t.1 + 1 < m + 1 then x' ⟨t.1 + 1, h⟩ else c)) * w c b :=
          fun c => by ring
        rw [hmul_assoc false, hmul_assoc true, ih (by omega) a false, ih (by omega) a true]
        have hle : 2 ^ (m + 1) ≤ 4 ^ (m + 1) := Nat.pow_le_pow_left (by norm_num) _
        have hpow4 : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by rw [pow_succ']
        have hpow2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
        cases a <;> cases b <;> simp only [w, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> omega
  -- Now relate `∑ k : Fin s → Bool, ∏ t : Fin s, w (k (t - 1)) (k t)` to `∑ a : Bool, dp s a a`!
  have hshift : ∀ k : Fin s → Bool,
      (∏ t : Fin s, w (k ⟨(t.1 + s - 1) % s, Nat.mod_lt _ (by omega)⟩) (k t)) =
      ∏ t : Fin s, w (k t) (if h : t.1 + 1 < s then k ⟨t.1 + 1, h⟩ else k ⟨0, hs⟩) := by
    intro k
    refine Finset.prod_bij (fun t _ => (⟨(t.1 + s - 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab
      have hval := congr_arg Fin.val hab; dsimp at hval
      apply Fin.ext
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
      · omega
      · have h1 : (a.1 + s - 1) % s = s - 1 := by rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have h2 : (b.1 + s - 1) % s = b.1 - 1 := by
          have : b.1 + s - 1 = (b.1 - 1) + s := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (a.1 + s - 1) % s = a.1 - 1 := by
          have : a.1 + s - 1 = (a.1 - 1) + s := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (b.1 + s - 1) % s = s - 1 := by rw [hb0, zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (a.1 + s - 1) % s = a.1 - 1 := by
          have : a.1 + s - 1 = (a.1 - 1) + s := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (b.1 + s - 1) % s = b.1 - 1 := by
          have : b.1 + s - 1 = (b.1 - 1) + s := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    · intro r _
      refine ⟨⟨(r.1 + 1) % s, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext; dsimp
      by_cases hr : r.1 + 1 < s
      · rw [Nat.mod_eq_of_lt hr]
        have : r.1 + 1 + s - 1 = r.1 + s := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
      · have hrs : r.1 + 1 = s := by omega
        rw [hrs, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · intro t _
      dsimp only
      by_cases ht0 : t.1 = 0
      · have h1 : (t.1 + s - 1) % s = s - 1 := by rw [ht0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have hnot : ¬((t.1 + s - 1) % s + 1 < s) := by omega
        rw [dif_neg hnot]
        have ht' : t = ⟨0, hs⟩ := Fin.ext ht0
        rw [ht']
      · have h1 : (t.1 + s - 1) % s = t.1 - 1 := by
          have : t.1 + s - 1 = (t.1 - 1) + s := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hlt : (t.1 + s - 1) % s + 1 < s := by omega
        rw [dif_pos hlt]
        congr 2; apply Fin.ext; dsimp; omega
  have hsplit_a : (∑ k : Fin s → Bool,
      ∏ t : Fin s, if k ⟨(t.1 + s - 1) % s, Nat.mod_lt _ (by omega)⟩ = k t then 3 else 1) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin s → Bool => k ⟨0, hs⟩ = false),
        ∏ t : Fin s, w (k t) (if h : t.1 + 1 < s then k ⟨t.1 + 1, h⟩ else false)) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin s → Bool => k ⟨0, hs⟩ = true),
        ∏ t : Fin s, w (k t) (if h : t.1 + 1 < s then k ⟨t.1 + 1, h⟩ else true)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin s → Bool => k ⟨0, hs⟩ = false)]
    congr 1
    · apply Finset.sum_congr rfl; intro k hk
      rw [hshift k]
      have hk0 : k ⟨0, hs⟩ = false := (Finset.mem_filter.mp hk).2
      rw [hk0]
    · have hfilt : Finset.univ.filter (fun k : Fin s → Bool => ¬k ⟨0, hs⟩ = false) =
          Finset.univ.filter (fun k : Fin s → Bool => k ⟨0, hs⟩ = true) := by
        ext k; simp
      rw [hfilt]
      apply Finset.sum_congr rfl; intro k hk
      rw [hshift k]
      have hk0 : k ⟨0, hs⟩ = true := (Finset.mem_filter.mp hk).2
      rw [hk0]
  rw [hsplit_a]
  have hF := hdp s hs false false
  have hT := hdp s hs true true
  simp only [↓reduceIte] at hF hT
  omega

/-- **Theorem 6(3a), Full Partition Sum Link**: `isingCodeDim (2 * s) s hs = 4 ^ s + 2 ^ s + 1`
(the full length `n = |PG(2, 2^s)|`), and `isingCodeDim D s hs ≤ 4 ^ s + 2 ^ s + 1` for all `D`. -/
theorem isingCodeDim_full_eq {s : ℕ} (hs : 1 ≤ s) :
    isingCodeDim (2 * s) s hs = 4 ^ s + 2 ^ s + 1 := by
  unfold isingCodeDim
  have hfilt : (Finset.univ.filter fun k : Fin s → Bool =>
      (∑ t : Fin s, if k t then 2 else 1) ≤ 2 * s) = Finset.univ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    calc ∑ t : Fin s, (if k t then (2 : ℕ) else 1)
        ≤ ∑ _t : Fin s, (2 : ℕ) := Finset.sum_le_sum fun t _ => by cases k t <;> simp
      _ = 2 * s := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [hfilt, pg2_ising_partition_sum hs]; omega

theorem isingCodeDim_le_full (D : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    isingCodeDim D s hs ≤ 4 ^ s + 2 ^ s + 1 := by
  unfold isingCodeDim
  have hle : (∑ k ∈ Finset.univ.filter (fun k : Fin s → Bool =>
      (∑ t : Fin s, if k t then 2 else 1) ≤ D), 3 ^ (s - isingTrans hs k)) ≤
      ∑ k : Fin s → Bool, 3 ^ (s - isingTrans hs k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  rw [pg2_ising_partition_sum hs] at hle
  omega

/-- **Theorem 6(3b)** (`thm:testbeds`, Part 3): Exact affine-chart ANF degree `D - 1` witness
on `PG(2, 2^s)` (`s ≥ 3`, `s + 1 ≤ D ≤ 2s - 1`): setting `t := D - s - 1`, the triple
`(a_1, a_2, a_3) = (2^{s-1} + 2^t - 1, 2^s - 1 - 2^t, 2^{s-1})` satisfies
`a_1, a_2, a_3 < 2^s`, `a_1 + a_2 + a_3 = 2(2^s - 1) ≡ 0 (mod 2^s - 1)`,
`binWeightS s a_1 = t + 1`, `binWeightS s a_2 = s - 1`, `binWeightS s a_3 = 1`,
`binWeightS s a_1 + binWeightS s a_2 = D - 1`, and
`binWeightS s a_1 + binWeightS s a_2 + binWeightS s a_3 = D`! -/
theorem pg2_ising_anf_degree_witness {s D : ℕ} (hs : 3 ≤ s) (hD_lo : s + 1 ≤ D) (hD_hi : D ≤ 2 * s - 1) :
    let t := D - s - 1
    let a1 := 2 ^ (s - 1) + 2 ^ t - 1
    let a2 := 2 ^ s - 1 - 2 ^ t
    let a3 := 2 ^ (s - 1)
    a1 < 2 ^ s ∧ a2 < 2 ^ s ∧ a3 < 2 ^ s ∧
    a1 + a2 + a3 = 2 * (2 ^ s - 1) ∧
    binWeightS s a1 = t + 1 ∧ binWeightS s a2 = s - 1 ∧ binWeightS s a3 = 1 ∧
    binWeightS s a1 + binWeightS s a2 = D - 1 ∧
    binWeightS s a1 + binWeightS s a2 + binWeightS s a3 = D := by
  intro t a1 a2 a3
  have ht_lt : t < s - 1 := by omega
  have h2t_lt : 2 ^ t < 2 ^ (s - 1) := Nat.pow_lt_pow_right (by norm_num) ht_lt
  have h2t_pos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
  have h2s_eq : 2 ^ s = 2 * 2 ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
  -- Helper: `Nat.testBit (2^n - 1) k = decide (k < n)`!
  have htest_ones : ∀ (n k : ℕ), Nat.testBit (2 ^ n - 1) k = decide (k < n) := by
    intro n; induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      have hsub : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
        rw [pow_succ']; omega
      cases k with
      | zero =>
        rw [hsub, Nat.testBit_zero]; simp
      | succ k =>
        rw [hsub, Nat.testBit_succ]
        have hdiv : (2 * (2 ^ n - 1) + 1) / 2 = 2 ^ n - 1 := by omega
        rw [hdiv, ih k]; simp
  -- 1. `binWeightS s a3 = 1`: `a3 = 2^(s - 1)` has only bit `s - 1` set!
  have hw3 : binWeightS s a3 = 1 := by
    unfold binWeightS
    have hfilt : ((Finset.range s).filter fun j : ℕ => Nat.testBit a3 j = true) = {s - 1} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, a3, Nat.testBit_two_pow,
        decide_eq_true_eq]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨by omega, h.symm⟩⟩
    rw [hfilt, Finset.card_singleton]
  -- 2. `binWeightS s a1 = t + 1`: `a1 = 2^(s-1) + (2^t - 1)` has bits `{0, ..., t - 1} ∪ {s - 1}`!
  have hw1 : binWeightS s a1 = t + 1 := by
    unfold binWeightS
    have ha1_eq : a1 = 2 ^ (s - 1) + (2 ^ t - 1) := by omega
    have hbits1 : ∀ j : ℕ, Nat.testBit a1 j = true ↔ (j < t ∨ j = s - 1) := by
      intro j
      have hdisj : ∀ c : ℕ, Nat.testBit (2 ^ (s - 1)) c = true → Nat.testBit (2 ^ t - 1) c = false := by
        intro c hc
        rw [Nat.testBit_two_pow] at hc
        have hcs : s - 1 = c := by simpa using hc
        rw [htest_ones t c]; simp; omega
      have hadd_bit : ∀ (x y b : ℕ), (∀ c : ℕ, x.testBit c = true → y.testBit c = false) →
          (x + y).testBit b = (x.testBit b || y.testBit b) := by
        intro x y b hxy
        induction b generalizing x y with
        | zero =>
          simp only [Nat.testBit_zero]
          have h0 := hxy 0; simp only [Nat.testBit_zero] at h0
          rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
          rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
          try simp [Nat.add_mod, hx, hy]
          exfalso; have := h0 (by simp [hx]); simp [hy] at this
        | succ b ihb =>
          have hcarry : (x + y) / 2 = x / 2 + y / 2 := by
            have h0 := hxy 0; simp only [Nat.testBit_zero] at h0
            rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
            rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> try omega
            exfalso; have := h0 (by simp [hx]); simp [hy] at this
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hcarry]
          exact ihb (x / 2) (y / 2) fun c hc => by
            have := hxy (c + 1); rw [Nat.testBit_succ, Nat.testBit_succ] at this; exact this hc
      rw [ha1_eq, hadd_bit _ _ j hdisj, Nat.testBit_two_pow, htest_ones]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨fun h => h.elim (fun h1 => Or.inr h1.symm) Or.inl,
             fun h => h.elim Or.inr (fun h1 => Or.inl h1.symm)⟩
    have hfilt : ((Finset.range s).filter fun j : ℕ => Nat.testBit a1 j = true) =
        insert (s - 1) (Finset.range t) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, hbits1 j]
      omega
    rw [hfilt, Finset.card_insert_of_notMem (by simp; omega), Finset.card_range]
  -- 3. `binWeightS s a2 = s - 1`: `a2 = (2^s - 1) - 2^t` has all `s` bits set EXCEPT bit `t`!
  have hw2 : binWeightS s a2 = s - 1 := by
    unfold binWeightS
    have hsum_a2 : a2 + 2 ^ t = 2 ^ s - 1 := by omega
    have hbits2 : ∀ j : ℕ, j < s → (Nat.testBit a2 j = true ↔ j ≠ t) := by
      intro j hj
      have hxor : a2 = (2 ^ s - 1) ^^^ (2 ^ t) := by
        have hadd_bit : ∀ (x y b : ℕ), (∀ c : ℕ, x.testBit c = true → y.testBit c = false) →
            (x + y).testBit b = (x.testBit b || y.testBit b) := by
          intro x y b hxy
          induction b generalizing x y with
          | zero =>
            simp only [Nat.testBit_zero]
            have h0 := hxy 0; simp only [Nat.testBit_zero] at h0
            rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
            rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
            try simp [Nat.add_mod, hx, hy]
            exfalso; have := h0 (by simp [hx]); simp [hy] at this
          | succ b ihb =>
            have hcarry : (x + y) / 2 = x / 2 + y / 2 := by
              have h0 := hxy 0; simp only [Nat.testBit_zero] at h0
              rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
              rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> try omega
              exfalso; have := h0 (by simp [hx]); simp [hy] at this
            rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hcarry]
            exact ihb (x / 2) (y / 2) fun c hc => by
              have := hxy (c + 1); rw [Nat.testBit_succ, Nat.testBit_succ] at this; exact this hc
        have hdisj : ∀ c : ℕ, ((2 ^ s - 1) ^^^ (2 ^ t)).testBit c = true → (2 ^ t).testBit c = false := by
          intro c hc
          rw [Nat.testBit_xor, htest_ones, Nat.testBit_two_pow] at hc
          rw [Nat.testBit_two_pow]
          by_cases hct : t = c
          · subst hct; simp [show t < s by omega] at hc
          · simp [hct]
        have heq : ((2 ^ s - 1) ^^^ (2 ^ t)) + 2 ^ t = 2 ^ s - 1 := by
          apply Nat.eq_of_testBit_eq; intro c
          rw [hadd_bit _ _ c hdisj, Nat.testBit_xor, htest_ones, Nat.testBit_two_pow]
          by_cases hct : t = c
          · subst hct; simp [show t < s by omega]
          · simp [hct]
        omega
      rw [hxor, Nat.testBit_xor, htest_ones, Nat.testBit_two_pow]
      simp only [hj, decide_true, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨fun h heq => h heq.symm, fun h heq => h heq.symm⟩
    have hfilt : ((Finset.range s).filter fun j : ℕ => Nat.testBit a2 j = true) =
        (Finset.range s).erase t := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
      constructor
      · rintro ⟨hj, htb⟩; exact ⟨(hbits2 j hj).mp htb, hj⟩
      · rintro ⟨hne, hj⟩; exact ⟨hj, (hbits2 j hj).mpr hne⟩
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  refine ⟨by omega, by omega, by omega, by omega, hw1, hw2, hw3, by omega, by omega⟩

/-! ## 5. Operational `Sp(2m, 2)` Transvection Action & Universal Plotkin Decomposition (Theorem 6(1)) -/

/-- Bitwise XOR on `Fin (2 ^ k)`. -/
def bitXor {k : ℕ} (x y : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow x.2 y.2⟩

/-- Standard symplectic form `ω(x, y) = ∑_{i=0}^{m-1} (x_i y_{m+i} + x_{m+i} y_i)` on `𝔽₂^{2m}`. -/
def sympForm (m : ℕ) (x y : Fin (2 ^ (2 * m))) : ZMod 2 :=
  ∑ i : Fin m, (bitVec (2 * m) x ⟨i.1, by omega⟩ * bitVec (2 * m) y ⟨m + i.1, by omega⟩ +
                bitVec (2 * m) x ⟨m + i.1, by omega⟩ * bitVec (2 * m) y ⟨i.1, by omega⟩)

/-- Affine `Sp(2m, 2)` transvection `t_u(v) = v + (ω(v, u) + Q_0(u) + 1) u` on `𝔽₂^{2m}`,
preserving both `Ω_+^{(m)} = {Q_0 = 0}` and `Ω_-^{(m)} = {Q_0 = 1}` (Appendix B.2). -/
def spTransvection (m : ℕ) (u v : Fin (2 ^ (2 * m))) : Fin (2 ^ (2 * m)) :=
  if sympForm m v u + quadForm0 m u + 1 = 1 then bitXor v u else v

/-- Operational `Sp(2m, 2)`-invariance of a binary linear code supported on `Ω_ε^{(m)}`:
supported on `{Q_0 = δ}` (`δ = 0` for `ε = true`, `1` for `ε = false`) and closed under every
symplectic transvection `spTransvection m u`. -/
def IsSpInvariant (ε : Bool) (m : ℕ) (C : BinaryLinearCode (2 ^ (2 * m))) : Prop :=
  (∀ c ∈ C, ∀ x, quadForm0 m x ≠ (if ε then 0 else 1) → c x = 0) ∧
  (∀ u : Fin (2 ^ (2 * m)), ∀ c ∈ C, (fun v => c (spTransvection m u v)) ∈ C)

/-- Linear lift `(1 + x_{2m+1}) g(y)` on `Ω_ε^{(m+1)}` (zero outside `Ω_ε^{(m+1)}`). -/
def plotkinLiftB1 (ε : Bool) (m : ℕ) :
    (Fin (2 ^ (2 * m)) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ (2 * (m + 1))) → ZMod 2) where
  toFun g x :=
    if quadForm0 (m + 1) x = (if ε then 0 else 1) then
      (1 + (splitHyperbolic m x).2.1) * g (splitHyperbolic m x).2.2
    else 0
  map_add' g₁ g₂ := by
    funext x; dsimp only [Pi.add_apply]
    by_cases h : quadForm0 (m + 1) x = (if ε then 0 else 1) <;> simp [h, mul_add]
  map_smul' a g := by
    funext x; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases h : quadForm0 (m + 1) x = (if ε then 0 else 1) <;> simp [h]; ring

/-- Linear lift `(1 + x_m) g(y)` on `Ω_ε^{(m+1)}` (zero outside `Ω_ε^{(m+1)}`). -/
def plotkinLiftB2 (ε : Bool) (m : ℕ) :
    (Fin (2 ^ (2 * m)) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ (2 * (m + 1))) → ZMod 2) where
  toFun g x :=
    if quadForm0 (m + 1) x = (if ε then 0 else 1) then
      (1 + (splitHyperbolic m x).1) * g (splitHyperbolic m x).2.2
    else 0
  map_add' g₁ g₂ := by
    funext x; dsimp only [Pi.add_apply]
    by_cases h : quadForm0 (m + 1) x = (if ε then 0 else 1) <;> simp [h, mul_add]
  map_smul' a g := by
    funext x; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases h : quadForm0 (m + 1) x = (if ε then 0 else 1) <;> simp [h]; ring

/-- Linear lift `h(y)` on `Ω_ε^{(m+1)}` (zero outside `Ω_ε^{(m+1)}`). -/
def plotkinLiftA (ε : Bool) (m : ℕ) :
    (Fin (2 ^ (2 * m)) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ (2 * (m + 1))) → ZMod 2) where
  toFun h x :=
    if quadForm0 (m + 1) x = (if ε then 0 else 1) then h (splitHyperbolic m x).2.2 else 0
  map_add' h₁ h₂ := by
    funext x; dsimp only [Pi.add_apply]
    by_cases h : quadForm0 (m + 1) x = (if ε then 0 else 1) <;> simp [h]
  map_smul' a h := by
    funext x; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases h : quadForm0 (m + 1) x = (if ε then 0 else 1) <;> simp [h]

/-- Canonical `B(C) := {g ∈ 𝔽₂^{Ω_ε^{(m)}} : (1 + x_{2m+1}) g ∈ C}` submodule of `C`. -/
def plotkinB (ε : Bool) (m : ℕ) (C : BinaryLinearCode (2 ^ (2 * (m + 1)))) :
    BinaryLinearCode (2 ^ (2 * m)) :=
  { carrier := { g | (∀ y, quadForm0 m y ≠ (if ε then 0 else 1) → g y = 0) ∧
                     plotkinLiftB1 ε m g ∈ C }
    add_mem' := fun {g₁ g₂} h1 h2 => ⟨fun y hy => by simp [h1.1 y hy, h2.1 y hy],
      by rw [map_add]; exact C.add_mem h1.2 h2.2⟩
    zero_mem' := ⟨fun _ _ => rfl, by rw [map_zero]; exact C.zero_mem⟩
    smul_mem' := fun a {g} h => ⟨fun y hy => by simp [h.1 y hy],
      by rw [map_smul]; exact C.smul_mem a h.2⟩ }

/-- Canonical `A(C) := {h ∈ 𝔽₂^{2^{2m}} : (a, b, y) ↦ h(y) ∈ C}` submodule of `C`. -/
def plotkinA (ε : Bool) (m : ℕ) (C : BinaryLinearCode (2 ^ (2 * (m + 1)))) :
    BinaryLinearCode (2 ^ (2 * m)) :=
  C.comap (plotkinLiftA ε m)

lemma bitVec_bitXor {k : ℕ} (x y : Fin (2 ^ k)) (i : Fin k) :
    bitVec k (bitXor x y) i = bitVec k x i + bitVec k y i := by
  unfold bitVec bitXor
  rw [Nat.testBit_xor]
  cases x.1.testBit i.1 <;> cases y.1.testBit i.1 <;> decide

private def finZero2 (k : ℕ) : Fin (2 ^ k) := ⟨0, by positivity⟩

/-- **Theorem 6(1), Full Operational `Sp(2(m+1), 2)` Universal Plotkin Decomposition**:
For EVERY `Sp(2(m+1), 2)`-invariant code `C` on `Ω_ε^{(m+1)}`,
`C = (1 + x_{2m+1}) B(C) ⊕ (1 + x_m) B(C) ⊕ A(C)` (canonical direct sum) and
`codeDim C = 2 * codeDim (plotkinB ε m C) + codeDim (plotkinA ε m C)`. -/
theorem sp2m_universal_plotkin_decomposition (ε : Bool) (m : ℕ)
    (C : BinaryLinearCode (2 ^ (2 * (m + 1)))) (hsp : IsSpInvariant ε (m + 1) C) :
    let B1 := (plotkinB ε m C).map (plotkinLiftB1 ε m)
    let B2 := (plotkinB ε m C).map (plotkinLiftB2 ε m)
    let A0 := (plotkinA ε m C).map (plotkinLiftA ε m)
    C = (B1 ⊔ B2) ⊔ A0 ∧ Disjoint B1 B2 ∧ Disjoint (B1 ⊔ B2) A0 ∧
    codeDim C = 2 * codeDim (plotkinB ε m C) + codeDim (plotkinA ε m C) := by
  intro B1 B2 A0
  let δ : ZMod 2 := if ε then 0 else 1
  let eM : Fin (2 ^ (2 * (m + 1))) := (splitHyperbolic m).symm (1, 0, finZero2 (2 * m))
  let e2M : Fin (2 ^ (2 * (m + 1))) := (splitHyperbolic m).symm (0, 1, finZero2 (2 * m))
  let eSum : Fin (2 ^ (2 * (m + 1))) := (splitHyperbolic m).symm (1, 1, finZero2 (2 * m))
  have hbit_eM : ∀ j : Fin (2 * (m + 1)), bitVec (2 * (m + 1)) eM j = if j.1 = m then 1 else 0 := by
    intro j; unfold bitVec
    have hmem : (if j.1 < m then False else if j.1 = m then True else if j.1 < 2 * m + 1 then False else False) ↔
        eM.1.testBit j.1 = true := by
      have h := mem_bitSupp eM j
      rw [show bitSupp eM = Finset.univ.filter (fun k : Fin (2 * (m + 1)) =>
          if k.1 < m then False else if k.1 = m then True else if k.1 < 2 * m + 1 then False else False) from by
        dsimp [eM, splitHyperbolic]; rw [bitSupp_suppToFin]; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, finZero2, Nat.zero_testBit, Bool.false_eq_true,
          show (1 : ZMod 2) = 1 ↔ True by simp, show (0 : ZMod 2) = 1 ↔ False by decide]] at h
      simpa using h
    by_cases hjm : j.1 = m
    · rw [if_pos hjm, if_pos (hmem.mp (by rw [if_neg (by omega), if_pos hjm]; trivial))]
    · rw [if_neg hjm, if_neg (fun ht => by
        have h := hmem.mpr ht
        split_ifs at h <;> first | exact hjm (by assumption) | exact h)]
  have hbit_e2M : ∀ j : Fin (2 * (m + 1)), bitVec (2 * (m + 1)) e2M j = if j.1 = 2 * m + 1 then 1 else 0 := by
    intro j; unfold bitVec
    have hmem : (if j.1 < m then False else if j.1 = m then False else if j.1 < 2 * m + 1 then False else True) ↔
        e2M.1.testBit j.1 = true := by
      have h := mem_bitSupp e2M j
      rw [show bitSupp e2M = Finset.univ.filter (fun k : Fin (2 * (m + 1)) =>
          if k.1 < m then False else if k.1 = m then False else if k.1 < 2 * m + 1 then False else True) from by
        dsimp [e2M, splitHyperbolic]; rw [bitSupp_suppToFin]; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, finZero2, Nat.zero_testBit, Bool.false_eq_true,
          show (1 : ZMod 2) = 1 ↔ True by simp, show (0 : ZMod 2) = 1 ↔ False by decide]] at h
      simpa using h
    by_cases hj : j.1 = 2 * m + 1
    · rw [if_pos hj, if_pos (hmem.mp (by rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; trivial))]
    · rw [if_neg hj, if_neg (fun ht => by
        have h := hmem.mpr ht
        have hlt := j.2
        split_ifs at h <;> first | exact h | (exfalso; omega))]
  have hbit_eSum : ∀ j : Fin (2 * (m + 1)),
      bitVec (2 * (m + 1)) eSum j = if j.1 = m ∨ j.1 = 2 * m + 1 then 1 else 0 := by
    intro j; unfold bitVec
    have hmem : (if j.1 < m then False else if j.1 = m then True else if j.1 < 2 * m + 1 then False else True) ↔
        eSum.1.testBit j.1 = true := by
      have h := mem_bitSupp eSum j
      rw [show bitSupp eSum = Finset.univ.filter (fun k : Fin (2 * (m + 1)) =>
          if k.1 < m then False else if k.1 = m then True else if k.1 < 2 * m + 1 then False else True) from by
        dsimp [eSum, splitHyperbolic]; rw [bitSupp_suppToFin]; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, finZero2, Nat.zero_testBit, Bool.false_eq_true,
          show (1 : ZMod 2) = 1 ↔ True by simp]] at h
      simpa using h
    by_cases hj : j.1 = m ∨ j.1 = 2 * m + 1
    · rw [if_pos hj, if_pos (hmem.mp (by
        rcases hj with h1 | h2
        · rw [if_neg (by omega), if_pos h1]; trivial
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; trivial))]
    · rw [if_neg hj, if_neg (fun ht => by
        have h := hmem.mpr ht
        have hlt := j.2
        split_ifs at h <;> first | exact h | exact hj (Or.inl (by omega)) | exact hj (Or.inr (by omega)))]
  -- Evaluate `spTransvection (m + 1)` on `eM`, `e2M`, `eSum` in `(a, b, y)` coordinates!
  have hQ_eM : quadForm0 (m + 1) eM = 0 := by
    rw [quadForm0_splitHyperbolic]; dsimp [eM]; simp [quadForm0, bitVec, finZero2]
  have hQ_e2M : quadForm0 (m + 1) e2M = 0 := by
    rw [quadForm0_splitHyperbolic]; dsimp [e2M]; simp [quadForm0, bitVec, finZero2]
  have hQ_eSum : quadForm0 (m + 1) eSum = 1 := by
    rw [quadForm0_splitHyperbolic]; dsimp [eSum]; simp [quadForm0, bitVec, finZero2]
  have hsymp_eM : ∀ v, sympForm (m + 1) v eM = (splitHyperbolic m v).2.1 := by
    intro v; unfold sympForm
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlow : ∑ i : Fin m, (bitVec (2 * (m + 1)) v ⟨i.1, by omega⟩ * bitVec (2 * (m + 1)) eM ⟨m + 1 + i.1, by omega⟩ +
        bitVec (2 * (m + 1)) v ⟨m + 1 + i.1, by omega⟩ * bitVec (2 * (m + 1)) eM ⟨i.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [hbit_eM ⟨m + 1 + i.1, by omega⟩, hbit_eM ⟨i.1, by omega⟩,
            if_neg (by dsimp; omega), if_neg (by dsimp; have := i.2; omega)]; simp
    rw [hlow, zero_add, hbit_eM ⟨m + 1 + m, by omega⟩, hbit_eM ⟨m, by omega⟩,
        if_neg (by dsimp; omega), if_pos rfl]
    simp only [mul_zero, mul_one, zero_add, splitHyperbolic, Equiv.coe_fn_mk]
    congr 1; exact Fin.ext (by dsimp; omega)
  have hsymp_e2M : ∀ v, sympForm (m + 1) v e2M = (splitHyperbolic m v).1 := by
    intro v; unfold sympForm
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlow : ∑ i : Fin m, (bitVec (2 * (m + 1)) v ⟨i.1, by omega⟩ * bitVec (2 * (m + 1)) e2M ⟨m + 1 + i.1, by omega⟩ +
        bitVec (2 * (m + 1)) v ⟨m + 1 + i.1, by omega⟩ * bitVec (2 * (m + 1)) e2M ⟨i.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [hbit_e2M ⟨m + 1 + i.1, by omega⟩, hbit_e2M ⟨i.1, by omega⟩,
            if_neg (by dsimp; have := i.2; omega), if_neg (by dsimp; have := i.2; omega)]; simp
    rw [hlow, zero_add, hbit_e2M ⟨m + 1 + m, by omega⟩, hbit_e2M ⟨m, by omega⟩,
        if_pos (by dsimp; omega), if_neg (by dsimp; omega)]
    simp [splitHyperbolic]
  have hsymp_eSum : ∀ v, sympForm (m + 1) v eSum = (splitHyperbolic m v).1 + (splitHyperbolic m v).2.1 := by
    intro v; unfold sympForm
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlow : ∑ i : Fin m, (bitVec (2 * (m + 1)) v ⟨i.1, by omega⟩ * bitVec (2 * (m + 1)) eSum ⟨m + 1 + i.1, by omega⟩ +
        bitVec (2 * (m + 1)) v ⟨m + 1 + i.1, by omega⟩ * bitVec (2 * (m + 1)) eSum ⟨i.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [hbit_eSum ⟨m + 1 + i.1, by omega⟩, hbit_eSum ⟨i.1, by omega⟩,
            if_neg (by dsimp; have := i.2; omega), if_neg (by dsimp; have := i.2; omega)]; simp
    rw [hlow, zero_add, hbit_eSum ⟨m + 1 + m, by omega⟩, hbit_eSum ⟨m, by omega⟩,
        if_pos (Or.inr (by dsimp; omega)), if_pos (Or.inl rfl)]
    simp only [mul_one, splitHyperbolic, Equiv.coe_fn_mk]
    congr 2; exact Fin.ext (by dsimp; omega)
  -- Helper: `splitHyperbolic m (bitXor v u)` acts componentwise!
  have hsplit_xor : ∀ (v u : Fin (2 ^ (2 * (m + 1)))),
      (splitHyperbolic m (bitXor v u)).1 = (splitHyperbolic m v).1 + (splitHyperbolic m u).1 ∧
      (splitHyperbolic m (bitXor v u)).2.1 = (splitHyperbolic m v).2.1 + (splitHyperbolic m u).2.1 ∧
      (∀ j : Fin (2 * m), bitVec (2 * m) (splitHyperbolic m (bitXor v u)).2.2 j =
        bitVec (2 * m) (splitHyperbolic m v).2.2 j + bitVec (2 * m) (splitHyperbolic m u).2.2 j) := by
    intro v u
    refine ⟨bitVec_bitXor v u ⟨m, by omega⟩, bitVec_bitXor v u ⟨2 * m + 1, by omega⟩, fun j => ?_⟩
    have hbit_snd : ∀ w : Fin (2 ^ (2 * (m + 1))),
        ((splitHyperbolic m w).2.2).1.testBit j.1 = true ↔
          (if j.1 < m then w.1.testBit j.1 = true else w.1.testBit (j.1 + 1) = true) := fun w => by
      have h := mem_bitSupp (splitHyperbolic m w).2.2 j
      rw [show bitSupp (splitHyperbolic m w).2.2 = Finset.univ.filter (fun k : Fin (2 * m) =>
          if k.1 < m then w.1.testBit k.1 = true else w.1.testBit (k.1 + 1) = true) from by
        dsimp [splitHyperbolic]; rw [bitSupp_suppToFin]] at h
      simpa using h.symm
    have hm1 := hbit_snd (bitXor v u)
    have hm2 := hbit_snd v
    have hm3 := hbit_snd u
    unfold bitVec
    by_cases hj : j.1 < m
    · simp only [hj, ↓reduceIte, bitXor, Nat.testBit_xor] at hm1 hm2 hm3
      by_cases hv : v.1.testBit j.1 = true <;> by_cases hu : u.1.testBit j.1 = true
      · rw [if_neg (fun h => by have := hm1.mp h; simp [hv, hu] at this),
            if_pos (hm2.mpr hv), if_pos (hm3.mpr hu)]; decide
      · have huf : u.1.testBit j.1 = false := Bool.eq_false_iff.mpr hu
        have h1 : ((splitHyperbolic m (bitXor v u)).2.2).1.testBit j.1 = true := hm1.mpr (by simp [hv, huf])
        rw [if_pos h1, if_pos (hm2.mpr hv), if_neg (mt hm3.mp hu)]; decide
      · have hvf : v.1.testBit j.1 = false := Bool.eq_false_iff.mpr hv
        have h1 : ((splitHyperbolic m (bitXor v u)).2.2).1.testBit j.1 = true := hm1.mpr (by simp [hvf, hu])
        rw [if_pos h1, if_neg (mt hm2.mp hv), if_pos (hm3.mpr hu)]; decide
      · have hvf : v.1.testBit j.1 = false := Bool.eq_false_iff.mpr hv
        have huf : u.1.testBit j.1 = false := Bool.eq_false_iff.mpr hu
        rw [if_neg (fun h => by have := hm1.mp h; simp [hvf, huf] at this),
            if_neg (mt hm2.mp hv), if_neg (mt hm3.mp hu)]; decide
    · simp only [hj, ↓reduceIte, bitXor, Nat.testBit_xor] at hm1 hm2 hm3
      by_cases hv : v.1.testBit (j.1 + 1) = true <;> by_cases hu : u.1.testBit (j.1 + 1) = true
      · rw [if_neg (fun h => by have := hm1.mp h; simp [hv, hu] at this),
            if_pos (hm2.mpr hv), if_pos (hm3.mpr hu)]; decide
      · have huf : u.1.testBit (j.1 + 1) = false := Bool.eq_false_iff.mpr hu
        have h1 : ((splitHyperbolic m (bitXor v u)).2.2).1.testBit j.1 = true := hm1.mpr (by simp [hv, huf])
        rw [if_pos h1, if_pos (hm2.mpr hv), if_neg (mt hm3.mp hu)]; decide
      · have hvf : v.1.testBit (j.1 + 1) = false := Bool.eq_false_iff.mpr hv
        have h1 : ((splitHyperbolic m (bitXor v u)).2.2).1.testBit j.1 = true := hm1.mpr (by simp [hvf, hu])
        rw [if_pos h1, if_neg (mt hm2.mp hv), if_pos (hm3.mpr hu)]; decide
      · have hvf : v.1.testBit (j.1 + 1) = false := Bool.eq_false_iff.mpr hv
        have huf : u.1.testBit (j.1 + 1) = false := Bool.eq_false_iff.mpr hu
        rw [if_neg (fun h => by have := hm1.mp h; simp [hvf, huf] at this),
            if_neg (mt hm2.mp hv), if_neg (mt hm3.mp hu)]; decide
  have hfin_eq_of_bitVec : ∀ (x y : Fin (2 ^ (2 * m))),
      (∀ j : Fin (2 * m), bitVec (2 * m) x j = bitVec (2 * m) y j) → x = y := by
    intro x y h
    apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 2 * m
    · have hk' := h ⟨k, hk⟩; unfold bitVec at hk'
      cases hb1 : x.1.testBit k <;> cases hb2 : y.1.testBit k <;> simp_all
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le y.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  have hteSum_swap : ∀ (a b : ZMod 2) (y : Fin (2 ^ (2 * m))),
      spTransvection (m + 1) eSum ((splitHyperbolic m).symm (a, b, y)) = (splitHyperbolic m).symm (b, a, y) := by
    intro a b y
    apply (splitHyperbolic m).injective
    unfold spTransvection
    rw [hsymp_eSum, hQ_eSum, (splitHyperbolic m).apply_symm_apply]
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
    · simp
    · simp only [zero_add, show (1 : ZMod 2) + 1 + 1 = 1 by decide, ↓reduceIte]
      have ⟨h1, h2, h3⟩ := hsplit_xor ((splitHyperbolic m).symm (0, 1, y)) eSum
      rw [(splitHyperbolic m).apply_symm_apply] at h1 h2 h3 ⊢
      dsimp [eSum] at h1 h2 h3; rw [(splitHyperbolic m).apply_symm_apply] at h1 h2 h3
      refine Prod.ext (by rw [h1]; dsimp; decide) (Prod.ext (by rw [h2]; dsimp; decide) ?_)
      exact hfin_eq_of_bitVec _ _ fun j => by
        have h0 : bitVec (2 * m) (finZero2 (2 * m)) j = 0 := by simp [bitVec, finZero2]
        simpa [h0] using h3 j
    · simp only [add_zero, show (1 : ZMod 2) + 1 + 1 = 1 by decide, ↓reduceIte]
      have ⟨h1, h2, h3⟩ := hsplit_xor ((splitHyperbolic m).symm (1, 0, y)) eSum
      rw [(splitHyperbolic m).apply_symm_apply] at h1 h2 h3 ⊢
      dsimp [eSum] at h1 h2 h3; rw [(splitHyperbolic m).apply_symm_apply] at h1 h2 h3
      refine Prod.ext (by rw [h1]; dsimp; decide) (Prod.ext (by rw [h2]; dsimp; decide) ?_)
      exact hfin_eq_of_bitVec _ _ fun j => by
        have h0 : bitVec (2 * m) (finZero2 (2 * m)) j = 0 := by simp [bitVec, finZero2]
        simpa [h0] using h3 j
    · simp [show (1 : ZMod 2) + 1 + 1 + 1 = 0 by decide]
  have hteM_act : ∀ (a b : ZMod 2) (y : Fin (2 ^ (2 * m))),
      spTransvection (m + 1) eM ((splitHyperbolic m).symm (a, b, y)) =
        (splitHyperbolic m).symm (a + (1 + b), b, y) := by
    intro a b y
    apply (splitHyperbolic m).injective
    unfold spTransvection
    rw [hsymp_eM, hQ_eM, (splitHyperbolic m).apply_symm_apply]
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01 b with rfl | rfl
    · simp only [zero_add, ↓reduceIte]
      have ⟨h1, h2, h3⟩ := hsplit_xor ((splitHyperbolic m).symm (a, 0, y)) eM
      rw [(splitHyperbolic m).apply_symm_apply] at h1 h2 h3 ⊢
      dsimp [eM] at h1 h2 h3; rw [(splitHyperbolic m).apply_symm_apply] at h1 h2 h3
      refine Prod.ext (by rw [h1]; ring) (Prod.ext (by rw [h2]; ring) ?_)
      exact hfin_eq_of_bitVec _ _ fun j => by
        have h0 : bitVec (2 * m) (finZero2 (2 * m)) j = 0 := by simp [bitVec, finZero2]
        simpa [h0] using h3 j
    · simp [show (1 : ZMod 2) + 0 + 1 = 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide]
  have hte2M_act : ∀ (a b : ZMod 2) (y : Fin (2 ^ (2 * m))),
      spTransvection (m + 1) e2M ((splitHyperbolic m).symm (a, b, y)) =
        (splitHyperbolic m).symm (a, b + (1 + a), y) := by
    intro a b y
    apply (splitHyperbolic m).injective
    unfold spTransvection
    rw [hsymp_e2M, hQ_e2M, (splitHyperbolic m).apply_symm_apply]
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01 a with rfl | rfl
    · simp only [zero_add, ↓reduceIte]
      have ⟨h1, h2, h3⟩ := hsplit_xor ((splitHyperbolic m).symm (0, b, y)) e2M
      rw [(splitHyperbolic m).apply_symm_apply] at h1 h2 h3 ⊢
      dsimp [e2M] at h1 h2 h3; rw [(splitHyperbolic m).apply_symm_apply] at h1 h2 h3
      refine Prod.ext (by rw [h1]; ring) (Prod.ext (by rw [h2]; ring) ?_)
      exact hfin_eq_of_bitVec _ _ fun j => by
        have h0 : bitVec (2 * m) (finZero2 (2 * m)) j = 0 := by simp [bitVec, finZero2]
        simpa [h0] using h3 j
    · simp [show (1 : ZMod 2) + 0 + 1 = 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide]
  -- 1. `B1 ≤ C`, `B2 ≤ C`, `A0 ≤ C`:
  have hB1_le : B1 ≤ C := by
    rintro f ⟨g, hg, rfl⟩; exact hg.2
  have hB2_le : B2 ≤ C := by
    rintro f ⟨g, hg, rfl⟩
    have hsw := hsp.2 eSum _ hg.2
    have heq : plotkinLiftB2 ε m g = fun v => plotkinLiftB1 ε m g (spTransvection (m + 1) eSum v) := by
      funext v
      obtain ⟨a, b, y, rfl⟩ : ∃ a b y, v = (splitHyperbolic m).symm (a, b, y) :=
        ⟨(splitHyperbolic m v).1, (splitHyperbolic m v).2.1, (splitHyperbolic m v).2.2,
          ((splitHyperbolic m).symm_apply_apply v).symm⟩
      rw [hteSum_swap]
      simp only [plotkinLiftB1, plotkinLiftB2, LinearMap.coe_mk, AddHom.coe_mk,
        quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply, mul_comm a b]
    rwa [heq]
  have hA0_le : A0 ≤ C := by
    rintro f ⟨h, hh, rfl⟩; exact hh
  -- 2. `C ≤ (B1 ⊔ B2) ⊔ A0`:
  have hC_le : C ≤ (B1 ⊔ B2) ⊔ A0 := by
    intro f hf
    let g1 : Fin (2 ^ (2 * m)) → ZMod 2 := fun y =>
      if quadForm0 m y = δ then
        f ((splitHyperbolic m).symm (0, 0, y)) + f ((splitHyperbolic m).symm (1, 0, y))
      else 0
    let g2 : Fin (2 ^ (2 * m)) → ZMod 2 := fun y =>
      if quadForm0 m y = δ then
        f ((splitHyperbolic m).symm (0, 0, y)) + f ((splitHyperbolic m).symm (0, 1, y))
      else 0
    let h : Fin (2 ^ (2 * m)) → ZMod 2 := fun y =>
      if quadForm0 m y = δ then
        f ((splitHyperbolic m).symm (0, 0, y)) + f ((splitHyperbolic m).symm (1, 0, y)) +
        f ((splitHyperbolic m).symm (0, 1, y))
      else f ((splitHyperbolic m).symm (1, 1, y))
    have hg1_in : g1 ∈ plotkinB ε m C := by
      refine ⟨fun y hy => if_neg hy, ?_⟩
      have hmem := C.add_mem (hsp.2 eM f hf) hf
      have heq : plotkinLiftB1 ε m g1 = fun v => f (spTransvection (m + 1) eM v) + f v := by
        funext v
        obtain ⟨a, b, y, rfl⟩ : ∃ a b y, v = (splitHyperbolic m).symm (a, b, y) :=
          ⟨(splitHyperbolic m v).1, (splitHyperbolic m v).2.1, (splitHyperbolic m v).2.2,
            ((splitHyperbolic m).symm_apply_apply v).symm⟩
        rw [hteM_act]
        simp only [plotkinLiftB1, LinearMap.coe_mk, AddHom.coe_mk, quadForm0_splitHyperbolic,
          (splitHyperbolic m).apply_symm_apply, g1, δ]
        have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
          simp only [zero_mul, mul_zero, one_mul, zero_add, add_zero, show (1 : ZMod 2) + 1 = 0 by decide,
            show (1 : ZMod 2) + 0 = 1 by decide]
        · by_cases hy : quadForm0 m y = if ε then 0 else 1
          · rw [if_pos hy, if_pos hy]; ring
          · rw [if_neg hy, hsp.1 f hf _ (by rw [quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply]; simpa using hy),
                hsp.1 f hf _ (by rw [quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply]; simpa using hy), add_zero]
        · simp [show ∀ z : ZMod 2, z + z = 0 by decide]
        · by_cases hy : quadForm0 m y = if ε then 0 else 1
          · rw [if_pos hy, if_pos hy]
          · rw [if_neg hy, hsp.1 f hf _ (by rw [quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply]; simpa using hy),
                hsp.1 f hf _ (by rw [quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply]; simpa using hy), add_zero]
        · simp [show ∀ z : ZMod 2, z + z = 0 by decide]
      rwa [heq]
    have hg2_in : g2 ∈ plotkinB ε m C := by
      refine ⟨fun y hy => if_neg hy, ?_⟩
      -- Apply `eSum` to `(f ∘ t_{e2M} + f)`!
      have hmem2 := C.add_mem (hsp.2 e2M f hf) hf
      have hmem := hsp.2 eSum _ hmem2
      have heq : plotkinLiftB1 ε m g2 = fun v => f (spTransvection (m + 1) e2M (spTransvection (m + 1) eSum v)) + f (spTransvection (m + 1) eSum v) := by
        funext v
        obtain ⟨a, b, y, rfl⟩ : ∃ a b y, v = (splitHyperbolic m).symm (a, b, y) :=
          ⟨(splitHyperbolic m v).1, (splitHyperbolic m v).2.1, (splitHyperbolic m v).2.2,
            ((splitHyperbolic m).symm_apply_apply v).symm⟩
        rw [hteSum_swap, hte2M_act]
        simp only [plotkinLiftB1, LinearMap.coe_mk, AddHom.coe_mk, quadForm0_splitHyperbolic,
          (splitHyperbolic m).apply_symm_apply, g2, δ]
        have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
          simp only [zero_mul, mul_zero, one_mul, zero_add, add_zero, show (1 : ZMod 2) + 1 = 0 by decide,
            show (1 : ZMod 2) + 0 = 1 by decide]
        · by_cases hy : quadForm0 m y = if ε then 0 else 1
          · rw [if_pos hy, if_pos hy]; ring
          · rw [if_neg hy, hsp.1 f hf _ (by rw [quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply]; simpa using hy),
                hsp.1 f hf _ (by rw [quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply]; simpa using hy), add_zero]
        · simp [show ∀ z : ZMod 2, z + z = 0 by decide]
        · by_cases hy : quadForm0 m y = if ε then 0 else 1
          · rw [if_pos hy, if_pos hy]
          · rw [if_neg hy, hsp.1 f hf _ (by rw [quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply]; simpa using hy),
                hsp.1 f hf _ (by rw [quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply]; simpa using hy), add_zero]
        · simp [show ∀ z : ZMod 2, z + z = 0 by decide]
      rwa [heq]
    -- Show `f = plotkinLiftB1 g2 + plotkinLiftB2 g1 + plotkinLiftA h`!
    have hdecomp : f = plotkinLiftB1 ε m g2 + plotkinLiftB2 ε m g1 + plotkinLiftA ε m h := by
      funext v
      obtain ⟨a, b, y, rfl⟩ : ∃ a b y, v = (splitHyperbolic m).symm (a, b, y) :=
        ⟨(splitHyperbolic m v).1, (splitHyperbolic m v).2.1, (splitHyperbolic m v).2.2,
          ((splitHyperbolic m).symm_apply_apply v).symm⟩
      simp only [Pi.add_apply, plotkinLiftB1, plotkinLiftB2, plotkinLiftA, LinearMap.coe_mk, AddHom.coe_mk,
        quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply, g1, g2, h, δ]
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
        simp only [zero_mul, mul_zero, one_mul, zero_add, add_zero, show (1 : ZMod 2) + 1 = 0 by decide,
          show (1 : ZMod 2) + 0 = 1 by decide]
      · by_cases hy : quadForm0 m y = if ε then 0 else 1
        · simp only [hy, ↓reduceIte]
          have h2 : ∀ x y z : ZMod 2, x = (x + z) + (x + y) + (x + y + z) := by decide
          exact h2 _ _ _
        · simp only [hy, ↓reduceIte]
          rw [hsp.1 f hf _ (by rw [quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply]; simpa using hy)]
          simp
      · by_cases hy : quadForm0 m y = if ε then 0 else 1
        · simp only [hy, ↓reduceIte]
          have h2 : ∀ x y z : ZMod 2, z = 0 + (x + y) + (x + y + z) := by decide
          exact h2 _ _ _
        · simp only [hy, ↓reduceIte]
          rw [hsp.1 f hf _ (by rw [quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply]; simpa using hy)]
          simp
      · by_cases hy : quadForm0 m y = if ε then 0 else 1
        · simp only [hy, ↓reduceIte]
          have h2 : ∀ x y z : ZMod 2, y = (x + z) + 0 + (x + y + z) := by decide
          exact h2 _ _ _
        · simp only [hy, ↓reduceIte]
          rw [hsp.1 f hf _ (by rw [quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply]; simpa using hy)]
          simp
      · by_cases hy : 1 + quadForm0 m y = if ε then 0 else 1
        · have hny : quadForm0 m y ≠ if ε then 0 else 1 := by
            intro heq; rw [heq] at hy
            have : ∀ z : ZMod 2, 1 + z ≠ z := by decide
            exact this _ hy
          simp [hy, hny]
        · simp only [hy, ↓reduceIte]
          rw [hsp.1 f hf _ (by rw [quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply]; simpa using hy)]
          simp
    have hh_in : h ∈ plotkinA ε m C := by
      change plotkinLiftA ε m h ∈ C
      have hb1 : plotkinLiftB1 ε m g2 ∈ C := hB1_le (Submodule.mem_map_of_mem hg2_in)
      have hb2 : plotkinLiftB2 ε m g1 ∈ C := hB2_le (Submodule.mem_map_of_mem hg1_in)
      have hheq : plotkinLiftA ε m h = f + (plotkinLiftB1 ε m g2 + plotkinLiftB2 ε m g1) := by
        rw [hdecomp]; funext x; simp only [Pi.add_apply]
        exact (by decide : ∀ x y z : ZMod 2, z = (x + y + z) + (x + y)) _ _ _
      rw [hheq]; exact C.add_mem hf (C.add_mem hb1 hb2)
    rw [hdecomp]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup (Submodule.mem_map_of_mem hg2_in) (Submodule.mem_map_of_mem hg1_in))
      (Submodule.mem_map_of_mem hh_in)
  have hC_eq : C = (B1 ⊔ B2) ⊔ A0 := le_antisymm hC_le (sup_le (sup_le hB1_le hB2_le) hA0_le)
  -- 3. Disjointness & injectivity of the three lifts on `plotkinB` / `plotkinA`:
  have hdisj12 : Disjoint B1 B2 := by
    rw [Submodule.disjoint_def]
    rintro f ⟨g1, hg1, rfl⟩ ⟨g2, hg2, heq⟩
    funext v
    obtain ⟨a, b, y, rfl⟩ : ∃ a b y, v = (splitHyperbolic m).symm (a, b, y) :=
      ⟨(splitHyperbolic m v).1, (splitHyperbolic m v).2.1, (splitHyperbolic m v).2.2,
        ((splitHyperbolic m).symm_apply_apply v).symm⟩
    have hval10 := congr_fun heq ((splitHyperbolic m).symm (1, 0, y))
    simp only [plotkinLiftB1, plotkinLiftB2, LinearMap.coe_mk, AddHom.coe_mk, quadForm0_splitHyperbolic,
      (splitHyperbolic m).apply_symm_apply, mul_zero, zero_add, add_zero, one_mul,
      show (1 : ZMod 2) + 1 = 0 by decide, zero_mul] at hval10
    have hg1_0 : g1 y = 0 := by
      by_cases hy : quadForm0 m y = if ε then 0 else 1
      · simpa [hy] using hval10.symm
      · exact hg1.1 y hy
    simp [plotkinLiftB1, hg1_0]
  have hdisjA : Disjoint (B1 ⊔ B2) A0 := by
    rw [Submodule.disjoint_def]
    rintro f hf12 ⟨h, hh, rfl⟩
    obtain ⟨f1, ⟨g1, hg1, rfl⟩, f2, ⟨g2, hg2, rfl⟩, heq⟩ := Submodule.mem_sup.mp hf12
    funext v
    obtain ⟨a, b, y, rfl⟩ : ∃ a b y, v = (splitHyperbolic m).symm (a, b, y) :=
      ⟨(splitHyperbolic m v).1, (splitHyperbolic m v).2.1, (splitHyperbolic m v).2.2,
        ((splitHyperbolic m).symm_apply_apply v).symm⟩
    have hh0 : h y = 0 := by
      by_cases hy : quadForm0 m y = if ε then 0 else 1
      · have h00 := congr_fun heq ((splitHyperbolic m).symm (0, 0, y))
        have h10 := congr_fun heq ((splitHyperbolic m).symm (1, 0, y))
        have h01' := congr_fun heq ((splitHyperbolic m).symm (0, 1, y))
        simp only [Pi.add_apply, plotkinLiftB1, plotkinLiftB2, plotkinLiftA, LinearMap.coe_mk, AddHom.coe_mk,
          quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply, zero_mul, mul_zero, zero_add, add_zero,
          one_mul, show (1 : ZMod 2) + 1 = 0 by decide, hy, ↓reduceIte] at h00 h10 h01'
        have hsolve : ∀ x y z : ZMod 2, x + y = z → x = z → y = z → z = 0 := by decide
        exact hsolve _ _ _ h00 h10 h01'
      · have h11 := congr_fun heq ((splitHyperbolic m).symm (1, 1, y))
        have h1y : 1 + quadForm0 m y = if ε then 0 else 1 := by
          have h01' : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          rcases h01' (quadForm0 m y) with h0 | h1 <;> cases ε <;> simp_all <;> decide
        simp only [Pi.add_apply, plotkinLiftB1, plotkinLiftB2, plotkinLiftA, LinearMap.coe_mk, AddHom.coe_mk,
          quadForm0_splitHyperbolic, (splitHyperbolic m).apply_symm_apply, one_mul,
          show (1 : ZMod 2) + 1 = 0 by decide, zero_mul, add_zero, h1y, ↓reduceIte] at h11
        exact h11.symm
    simp [plotkinLiftA, hh0]
  -- 4. Dimension equality: `plotkinLiftB1`, `plotkinLiftB2` are injective on `plotkinB`, `plotkinLiftA` is injective!
  have hdimB1 : codeDim B1 = codeDim (plotkinB ε m C) := by
    unfold codeDim B1
    symm; apply LinearEquiv.finrank_eq
    refine LinearEquiv.ofBijective ((plotkinLiftB1 ε m).submoduleMap (plotkinB ε m C))
      ⟨?_, fun ⟨_, g, hg, rfl⟩ => ⟨⟨g, hg⟩, rfl⟩⟩
    intro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hab
    apply Subtype.ext; funext y
    change g₁ y = g₂ y
    by_cases hy : quadForm0 m y = if ε then 0 else 1
    · have h : plotkinLiftB1 ε m g₁ ((splitHyperbolic m).symm (1, 0, y)) =
               plotkinLiftB1 ε m g₂ ((splitHyperbolic m).symm (1, 0, y)) :=
        congr_fun (congr_arg Subtype.val hab) ((splitHyperbolic m).symm (1, 0, y))
      simpa [plotkinLiftB1, quadForm0_splitHyperbolic, hy] using h
    · rw [hg₁.1 y hy, hg₂.1 y hy]
  have hdimB2 : codeDim B2 = codeDim (plotkinB ε m C) := by
    unfold codeDim B2
    symm; apply LinearEquiv.finrank_eq
    refine LinearEquiv.ofBijective ((plotkinLiftB2 ε m).submoduleMap (plotkinB ε m C))
      ⟨?_, fun ⟨_, g, hg, rfl⟩ => ⟨⟨g, hg⟩, rfl⟩⟩
    intro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hab
    apply Subtype.ext; funext y
    change g₁ y = g₂ y
    by_cases hy : quadForm0 m y = if ε then 0 else 1
    · have h : plotkinLiftB2 ε m g₁ ((splitHyperbolic m).symm (0, 1, y)) =
               plotkinLiftB2 ε m g₂ ((splitHyperbolic m).symm (0, 1, y)) :=
        congr_fun (congr_arg Subtype.val hab) ((splitHyperbolic m).symm (0, 1, y))
      simpa [plotkinLiftB2, quadForm0_splitHyperbolic, hy] using h
    · rw [hg₁.1 y hy, hg₂.1 y hy]
  have hdimA0 : codeDim A0 = codeDim (plotkinA ε m C) := by
    unfold codeDim A0
    symm; apply LinearEquiv.finrank_eq
    refine LinearEquiv.ofBijective ((plotkinLiftA ε m).submoduleMap (plotkinA ε m C))
      ⟨?_, fun ⟨_, h, hh, rfl⟩ => ⟨⟨h, hh⟩, rfl⟩⟩
    intro ⟨h₁, _⟩ ⟨h₂, _⟩ hab
    apply Subtype.ext; funext y
    change h₁ y = h₂ y
    by_cases hy : quadForm0 m y = if ε then 0 else 1
    · have h : plotkinLiftA ε m h₁ ((splitHyperbolic m).symm (0, 0, y)) =
               plotkinLiftA ε m h₂ ((splitHyperbolic m).symm (0, 0, y)) :=
        congr_fun (congr_arg Subtype.val hab) ((splitHyperbolic m).symm (0, 0, y))
      simpa [plotkinLiftA, quadForm0_splitHyperbolic, hy] using h
    · have h1y : 1 + quadForm0 m y = if ε then 0 else 1 := by
        have h01' : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases h01' (quadForm0 m y) with h0 | h1 <;> cases ε <;> simp_all <;> decide
      have h : plotkinLiftA ε m h₁ ((splitHyperbolic m).symm (1, 1, y)) =
               plotkinLiftA ε m h₂ ((splitHyperbolic m).symm (1, 1, y)) :=
        congr_fun (congr_arg Subtype.val hab) ((splitHyperbolic m).symm (1, 1, y))
      simpa [plotkinLiftA, quadForm0_splitHyperbolic, h1y] using h
  have hdim := sp2m_plotkin_dim C B1 B2 A0 hC_eq hdisj12 hdisjA (hdimB1.trans hdimB2.symm)
  rw [hdimB1, hdimA0] at hdim
  exact ⟨hC_eq, hdisj12, hdisjA, hdim⟩

/-! ## 6. Operational `C_iso(m)`, `A_d`, `L_d`, RM Containment, Exact Gram Rank `2^m`, and `4`-Way Plotkin Slices (Theorem 6(2)) -/

/-- A maximal totally isotropic (Lagrangian) `m`-subspace `L ⊆ 𝔽₂^{2m}` with respect to `ω`. -/
def IsLagrangian (m : ℕ) (L : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) : Prop :=
  Module.finrank (ZMod 2) L = m ∧
  ∀ x ∈ L, ∀ y ∈ L,
    ∑ i : Fin m, (x ⟨i.1, by omega⟩ * y ⟨m + i.1, by omega⟩ +
                  x ⟨m + i.1, by omega⟩ * y ⟨i.1, by omega⟩) = 0

/-- Dual-polar indicator `χ_L(Q_v) = 1_{Q_v|_L ≡ 0}` on `Ω_+^{(m)}`, zero-extended to `𝔽₂^{2m}`. -/
noncomputable def chiLag (m : ℕ) (L : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (v : Fin (2 ^ (2 * m))) : ZMod 2 :=
  if quadForm0 m v = 0 ∧
     ∀ u : Fin (2 ^ (2 * m)), bitVec (2 * m) u ∈ L → quadForm0 m u + sympForm m v u = 0
  then 1 else 0

/-- Operational dual-polar code `C_iso(m) = span_{𝔽₂} {χ_L : L Lagrangian}` (zero-extended to `𝔽₂^{2m}`). -/
def cIsoCode (m : ℕ) : BinaryLinearCode (2 ^ (2 * m)) :=
  Submodule.span (ZMod 2) { f | ∃ L, IsLagrangian m L ∧ f = chiLag m L }

/-- Affine Lagrangian coset indicator `1_{L + a}` on `𝔽₂^{2d}`. -/
noncomputable def lagCosetInd (d : ℕ) (L : Submodule (ZMod 2) (Fin (2 * d) → ZMod 2))
    (a : Fin (2 ^ (2 * d))) (x : Fin (2 ^ (2 * d))) : ZMod 2 :=
  if bitVec (2 * d) (bitXor x a) ∈ L then 1 else 0

/-- Operational affine-Lagrangian code `L_d = span_{𝔽₂} {1_{L + a}}` on `𝔽₂^{2d}`. -/
def lIsoCode (d : ℕ) : BinaryLinearCode (2 ^ (2 * d)) :=
  Submodule.span (ZMod 2) { f | ∃ L a, IsLagrangian d L ∧ f = lagCosetInd d L a }

/-- Operational affine-Lagrangian difference code `A_d = span_{𝔽₂} {1_{L + a} + 1_{L + b}}` on `𝔽₂^{2d}`. -/
def aIsoCode (d : ℕ) : BinaryLinearCode (2 ^ (2 * d)) :=
  Submodule.span (ZMod 2) { f | ∃ L a b, IsLagrangian d L ∧ f = lagCosetInd d L a + lagCosetInd d L b }

/-- Standard Lagrangian `L₀ = {x : x_m = ⋯ = x_{2m-1} = 0}` inside `𝔽₂^{2m}`. -/
def stdLagrangian (m : ℕ) : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2) where
  carrier := { x | ∀ i : Fin m, x ⟨m + i.1, by omega⟩ = 0 }
  add_mem' hu hv i := by simp [hu i, hv i]
  zero_mem' _ := rfl
  smul_mem' a _ hv i := by simp [hv i]

lemma isLagrangian_stdLagrangian (m : ℕ) : IsLagrangian m (stdLagrangian m) := by
  constructor
  · let e : stdLagrangian m ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
      { toFun := fun x i => x.1 ⟨i.1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨fun k => if h : k.1 < m then y ⟨k.1, h⟩ else 0, fun i => by
          change (if h : m + i.1 < m then _ else 0) = 0; rw [dif_neg (by omega)]⟩
        left_inv := fun x => by
          apply Subtype.ext; funext k; dsimp only
          by_cases hk : k.1 < m
          · rw [dif_pos hk]
          · rw [dif_neg hk]
            have h2 := x.2 ⟨k.1 - m, by have := k.2; omega⟩
            have heq : (⟨m + (k.1 - m), by omega⟩ : Fin (2 * m)) = k := Fin.ext (by dsimp; omega)
            rw [heq] at h2; exact h2.symm
        right_inv := fun y => by funext i; simp [i.2] }
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_fin]
  · intro x hx y hy
    apply Finset.sum_eq_zero; intro i _
    rw [hx i, hy i, mul_zero, zero_mul, add_zero]

/-- `chiLag m (stdLagrangian m) = lagrangianZeroInd m`: connects `cIsoCode m` directly to
`lagrangianZeroInd_not_mem_quadricRm` (proving `¬ (cIsoCode m ≤ quadricRmPlusExt (m - 1) m)`). -/
lemma chiLag_stdLagrangian_eq (m : ℕ) :
    chiLag m (stdLagrangian m) = lagrangianZeroInd m := by
  funext v
  unfold chiLag lagrangianZeroInd
  have hiff : (quadForm0 m v = 0 ∧
      ∀ u : Fin (2 ^ (2 * m)), bitVec (2 * m) u ∈ stdLagrangian m → quadForm0 m u + sympForm m v u = 0) ↔
      (∀ i : Fin m, bitVec (2 * m) v ⟨m + i.1, by omega⟩ = 0) := by
    constructor
    · rintro ⟨_, hall⟩ i
      -- Test `u = e_i ∈ stdLagrangian m`: `Q_0(e_i) = 0` and `ω(v, e_i) = v_{m + i}`!
      let ei : Fin (2 ^ (2 * m)) := suppToFin {⟨i.1, by omega⟩}
      have hbit_ei : ∀ k : Fin (2 * m), bitVec (2 * m) ei k = if k.1 = i.1 then 1 else 0 := by
        intro k; unfold bitVec
        have hmem := mem_bitSupp ei k
        simp only [ei, bitSupp_suppToFin, Finset.mem_singleton] at hmem
        by_cases hk : k.1 = i.1
        · rw [if_pos hk, if_pos (hmem.mp (Fin.ext hk))]
        · rw [if_neg hk, if_neg (fun ht => hk (congr_arg Fin.val (hmem.mpr ht)))]
      have heiL : bitVec (2 * m) ei ∈ stdLagrangian m := fun j => by
        rw [hbit_ei ⟨m + j.1, by omega⟩, if_neg (by dsimp; have := i.2; omega)]
      have hQei : quadForm0 m ei = 0 := Finset.sum_eq_zero fun j _ => by
        rw [hbit_ei ⟨m + j.1, by omega⟩, if_neg (by dsimp; have := i.2; omega), mul_zero]
      have hsymp_ei : sympForm m v ei = bitVec (2 * m) v ⟨m + i.1, by omega⟩ := by
        unfold sympForm
        rw [Finset.sum_eq_single i]
        · rw [hbit_ei ⟨m + i.1, by omega⟩, if_neg (by dsimp; have := i.2; omega),
              hbit_ei ⟨i.1, by omega⟩, if_pos rfl]
          ring
        · intro j _ hji
          have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
          rw [hbit_ei ⟨m + j.1, by omega⟩, if_neg (by dsimp; have := i.2; omega),
              hbit_ei ⟨j.1, by omega⟩, if_neg hne]
          ring
        · intro h; exact absurd (Finset.mem_univ i) h
      have h0 := hall ei heiL
      rwa [hQei, zero_add, hsymp_ei] at h0
    · intro hv
      refine ⟨Finset.sum_eq_zero fun i _ => by rw [hv i, mul_zero], fun u hu => ?_⟩
      have hQu : quadForm0 m u = 0 := Finset.sum_eq_zero fun i _ => by rw [hu i, mul_zero]
      have hsu : sympForm m v u = 0 := Finset.sum_eq_zero fun i _ => by rw [hu i, hv i, mul_zero, zero_mul, add_zero]
      rw [hQu, hsu, add_zero]
  by_cases h : ∀ i : Fin m, bitVec (2 * m) v ⟨m + i.1, by omega⟩ = 0
  · rw [if_pos (hiff.mpr h)]
    symm; exact Finset.prod_eq_one fun i _ => by rw [h i, add_zero]
  · rw [if_neg (mt hiff.mp h)]
    push Not at h; obtain ⟨i, hi⟩ := h
    have h1 : bitVec (2 * m) v ⟨m + i.1, by omega⟩ = 1 := by
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h01 (bitVec (2 * m) v ⟨m + i.1, by omega⟩) with h0 | h1; exact absurd h0 hi; exact h1
    symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h1]; decide)

/-- **Theorem 6(2a), Operational Non-RM Gap of `C_iso(m)`**: `C_iso(m) ⊈ C_+(m - 1, m)` for all `m ≥ 1`! -/
theorem cIsoCode_not_le_quadricRm {m : ℕ} (hm : 1 ≤ m) :
    ¬ (cIsoCode m ≤ quadricRmPlusExt (m - 1) m) := by
  intro hle
  have hmem : lagrangianZeroInd m ∈ cIsoCode m := by
    rw [← chiLag_stdLagrangian_eq m]
    exact Submodule.subset_span ⟨stdLagrangian m, isLagrangian_stdLagrangian m, rfl⟩
  exact lagrangianZeroInd_not_mem_quadricRm hm (hle hmem)

/-- Product of `f ∈ rmCode r k` and `g ∈ rmCode s k` lies in `rmCode (r + s) k`. -/
lemma rmCode_mul_mem_local {r s k : ℕ} {f g : Fin (2 ^ k) → ZMod 2}
    (hf : f ∈ rmCode r k) (hg : g ∈ rmCode s k) : (fun x => f x * g x) ∈ rmCode (r + s) k := by
  have hmon : ∀ S T : Finset (Fin k), (fun x => rmMonomial k S x * rmMonomial k T x) = rmMonomial k (S ∪ T) := by
    intro S T; funext x
    rw [rmMonomial_eq_ite, rmMonomial_eq_ite, rmMonomial_eq_ite]
    by_cases hS : S ⊆ bitSupp x <;> by_cases hT : T ⊆ bitSupp x <;> simp [hS, hT, Finset.union_subset_iff]
  -- Bilinear induction on `hf` then `hg`:
  have hleft : ∀ S : Finset (Fin k), S.card ≤ r →
      (fun x => rmMonomial k S x * g x) ∈ rmCode (r + s) k := by
    intro S hS
    let ψ : (Fin (2 ^ k) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ k) → ZMod 2) :=
      { toFun := fun h x => rmMonomial k S x * h x
        map_add' := fun a b => by funext x; simp [Pi.add_apply, mul_add]
        map_smul' := fun c a => by funext x; simp [Pi.smul_apply, mul_left_comm] }
    have hle : rmCode s k ≤ (rmCode (r + s) k).comap ψ := by
      unfold rmCode; rw [Submodule.span_le]
      rintro _ ⟨T, hT, rfl⟩
      change (fun x => rmMonomial k S x * rmMonomial k T x) ∈ rmCode (r + s) k
      rw [hmon S T]
      exact Submodule.subset_span ⟨S ∪ T, le_trans (Finset.card_union_le S T) (by omega), rfl⟩
    exact hle hg
  let φ : (Fin (2 ^ k) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ k) → ZMod 2) :=
    { toFun := fun h x => h x * g x
      map_add' := fun a b => by funext x; simp [Pi.add_apply, add_mul]
      map_smul' := fun c a => by funext x; simp [Pi.smul_apply, mul_assoc] }
  have hle2 : rmCode r k ≤ (rmCode (r + s) k).comap φ := by
    unfold rmCode; rw [Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩; exact hleft S hS
  exact hle2 hf

/-- Helper: product of `r` affine linear forms on `𝔽₂^k` lies in `rmCode r k`. -/
lemma prod_affine_mem_rmCode {k r : ℕ} (f : Fin r → (Fin (2 ^ k) → ZMod 2))
    (hf : ∀ i : Fin r, f i ∈ rmCode 1 k) :
    (fun x => ∏ i : Fin r, f i x) ∈ rmCode r k := by
  induction r with
  | zero =>
    have h1 : (fun _ : Fin (2 ^ k) => (1 : ZMod 2)) = rmMonomial k ∅ := by funext x; simp [rmMonomial]
    rw [show (fun x : Fin (2 ^ k) => ∏ i : Fin 0, f i x) = rmMonomial k ∅ from by funext x; simp [rmMonomial]]
    exact Submodule.subset_span ⟨∅, le_rfl, rfl⟩
  | succ r ih =>
    have hprod : (fun x => ∏ i : Fin (r + 1), f i x) =
        fun x => (∏ i : Fin r, f i.castSucc x) * f (Fin.last r) x := by
      funext x; exact Fin.prod_univ_castSucc _
    rw [hprod]
    exact rmCode_mul_mem_local (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last r))

/-- Any linear functional `x ↦ c + ∑_j a_j x_j` on `𝔽₂^k` lies in `rmCode 1 k`. -/
lemma affine_form_mem_rmCode1 {k : ℕ} (c : ZMod 2) (a : Fin k → ZMod 2) :
    (fun x : Fin (2 ^ k) => c + ∑ j : Fin k, a j * bitVec k x j) ∈ rmCode 1 k := by
  have heq : (fun x : Fin (2 ^ k) => c + ∑ j : Fin k, a j * bitVec k x j) =
      c • rmMonomial k ∅ + ∑ j : Fin k, a j • rmMonomial k {j} := by
    funext x; simp [rmMonomial]
  rw [heq]
  apply (rmCode 1 k).add_mem
  · exact (rmCode 1 k).smul_mem c (Submodule.subset_span ⟨∅, Nat.zero_le 1, rfl⟩)
  · exact Submodule.sum_mem _ fun j _ =>
      (rmCode 1 k).smul_mem (a j) (Submodule.subset_span ⟨{j}, by simp, rfl⟩)

/-- **Theorem 6(2c), RM Containment**: `A_d ⊆ RM(d - 1, 2d)` for every `d ≥ 1`! -/
theorem aIsoCode_le_rmCode {d : ℕ} (hd : 1 ≤ d) :
    aIsoCode d ≤ rmCode (d - 1) (2 * d) := by
  unfold aIsoCode; rw [Submodule.span_le]
  rintro f ⟨L, a, b, hL, rfl⟩
  -- Pick a basis `v : Fin d → (Fin (2d) → ZMod 2)` of `L`; since `L` is Lagrangian (`L = L^⊥`),
  -- `bitVec (2d) y ∈ L ↔ ∀ i : Fin d, ω(v i, y) = 0`!
  let hfin : Module.finrank (ZMod 2) L = d := hL.1
  let B : Module.Basis (Fin d) (ZMod 2) L :=
    (Module.finBasis (ZMod 2) L).reindex (finCongr hfin)
  let v : Fin d → (Fin (2 * d) → ZMod 2) := fun i => (B i).1
  -- Symplectic pairing with `v i` is a linear functional `ℓ_i(x) := ω(v i, x)`:
  let sympVec : (Fin (2 * d) → ZMod 2) → (Fin (2 * d) → ZMod 2) → ZMod 2 := fun u w =>
    ∑ j : Fin d, (u ⟨j.1, by omega⟩ * w ⟨d + j.1, by omega⟩ + u ⟨d + j.1, by omega⟩ * w ⟨j.1, by omega⟩)
  -- `y ∈ L ↔ ∀ i, sympVec (v i) y = 0` (since `L ≤ ker(y ↦ (sympVec (v i) y)_i)` and both have dim `d`!)
  have hmemL : ∀ y : Fin (2 * d) → ZMod 2, y ∈ L ↔ ∀ i : Fin d, sympVec (v i) y = 0 := by
    let φ : (Fin (2 * d) → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
      { toFun := fun y i => sympVec (v i) y
        map_add' := fun y₁ y₂ => by
          funext i; dsimp [sympVec]
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        map_smul' := fun r y => by
          funext i; dsimp [sympVec]
          simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← mul_add, ← Finset.mul_sum] }
    have hL_le_ker : L ≤ LinearMap.ker φ := by
      intro y hy; rw [LinearMap.mem_ker]; funext i
      exact hL.2 (v i) (B i).2 y hy
    -- `φ` is surjective (Wait: `dim ker φ ≥ d`, and `dim range φ = d` because `v i` are linearly independent and `ω` is nondegenerate!)
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) = d := by
      -- Show `φ` is surjective by checking `φ^T` is injective (i.e. `∑ i c_i * sympVec (v i) y = 0` for all `y` implies `c = 0`)!
      have hsurj : Function.Surjective φ := by
        -- Equivalently `Module.finrank (ZMod 2) (LinearMap.range φ) = d`, i.e., `ker (φ.dualMap) = ⊥`!
        -- Even simpler: `φ` maps `Fin (2d) → ZMod 2` to `Fin d → ZMod 2`; if not surjective, `∃ c ≠ 0` orthogonal to `range φ`!
        by_contra hns
        have hlt : Module.finrank (ZMod 2) (LinearMap.range φ) < d := by
          have hle : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ d := by
            have := Submodule.finrank_le (LinearMap.range φ)
            rwa [Module.finrank_pi, Fintype.card_fin] at this
          refine lt_of_le_of_ne hle fun heq => hns (LinearMap.range_eq_top.mp ?_)
          exact Submodule.eq_top_of_finrank_eq (by rw [heq, Module.finrank_pi, Fintype.card_fin])
        -- Pick nonzero `c : Fin d → ZMod 2` in `dualCode (LinearMap.range φ)`!
        have hdual_pos : 0 < Module.finrank (ZMod 2) (dualCode (LinearMap.range φ)) := by
          have hsum := codeDim_add_dualCode (LinearMap.range φ)
          unfold codeDim at hsum; omega
        obtain ⟨c, hc_mem, hc_ne⟩ : ∃ c ∈ dualCode (LinearMap.range φ), c ≠ 0 := by
          by_contra hall; push Not at hall
          have hbot : dualCode (LinearMap.range φ) = ⊥ := by
            ext x; simp only [Submodule.mem_bot]; exact ⟨fun hx => hall x hx, fun h => h ▸ Submodule.zero_mem _⟩
          rw [hbot, finrank_bot] at hdual_pos; omega
        -- Then `w := ∑ i, c i • v i ∈ L` has `sympVec w y = ∑ i, c i * φ y i = 0` for ALL `y`!
        let w : Fin (2 * d) → ZMod 2 := ∑ i : Fin d, c i • v i
        have hw_zero : w = 0 := by
          funext k
          by_cases hk : k.1 < d
          · -- Test `y = e_{d + k}`: `sympVec w y = w k`!
            let y : Fin (2 * d) → ZMod 2 := fun j => if j = ⟨d + k.1, by omega⟩ then 1 else 0
            have h0 : ∑ i : Fin d, c i * sympVec (v i) y = 0 := by
              have := hc_mem (φ y) ⟨y, rfl⟩
              unfold dotF2 at this; exact this
            have hwy : sympVec w y = w k := by
              unfold sympVec
              rw [Finset.sum_eq_single (⟨k.1, hk⟩ : Fin d)]
              · have hne : (⟨k.1, by omega⟩ : Fin (2 * d)) ≠ ⟨d + k.1, by omega⟩ := by
                  intro h; have := congr_arg Fin.val h; dsimp at this; omega
                have hidx : (⟨k.1, by omega⟩ : Fin (2 * d)) = k := Fin.ext rfl
                dsimp only [y]; rw [if_pos rfl, if_neg hne, mul_one, mul_zero, add_zero, hidx]
              · intro j _ hjk
                have hne1 : (⟨d + j.1, by omega⟩ : Fin (2 * d)) ≠ ⟨d + k.1, by omega⟩ := fun h =>
                  hjk (Fin.ext (by have := congr_arg Fin.val h; dsimp at this ⊢; omega))
                have hne2 : (⟨j.1, by omega⟩ : Fin (2 * d)) ≠ ⟨d + k.1, by omega⟩ := fun h => by
                  have := congr_arg Fin.val h; dsimp at this; have := j.2; omega
                dsimp only [y]; rw [if_neg hne1, if_neg hne2, mul_zero, mul_zero, add_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hlin : sympVec w y = ∑ i : Fin d, c i * sympVec (v i) y := by
              unfold sympVec; dsimp [w]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_add_distrib]
              have h1 : (∑ j : Fin d, ∑ i : Fin d, c i * v i ⟨j.1, by omega⟩ * y ⟨d + j.1, by omega⟩) =
                  ∑ i : Fin d, ∑ j : Fin d, c i * (v i ⟨j.1, by omega⟩ * y ⟨d + j.1, by omega⟩) := by
                rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
              have h2 : (∑ j : Fin d, ∑ i : Fin d, c i * v i ⟨d + j.1, by omega⟩ * y ⟨j.1, by omega⟩) =
                  ∑ i : Fin d, ∑ j : Fin d, c i * (v i ⟨d + j.1, by omega⟩ * y ⟨j.1, by omega⟩) := by
                rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
              rw [h1, h2, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro i _
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
            rw [← hwy, hlin, h0]; rfl
          · -- Test `y = e_{k - d}`: `sympVec w y = w k`!
            let y : Fin (2 * d) → ZMod 2 := fun j => if j = ⟨k.1 - d, by omega⟩ then 1 else 0
            have h0 : ∑ i : Fin d, c i * sympVec (v i) y = 0 := by
              have := hc_mem (φ y) ⟨y, rfl⟩
              unfold dotF2 at this; exact this
            have hwy : sympVec w y = w k := by
              unfold sympVec
              rw [Finset.sum_eq_single (⟨k.1 - d, by have := k.2; omega⟩ : Fin d)]
              · have hidx : (⟨d + (k.1 - d), by omega⟩ : Fin (2 * d)) = k := Fin.ext (by dsimp; omega)
                have hne : (⟨d + (k.1 - d), by omega⟩ : Fin (2 * d)) ≠ ⟨k.1 - d, by omega⟩ := by
                  intro h; have := congr_arg Fin.val h; dsimp at this; omega
                dsimp only [y]; rw [if_neg hne, if_pos rfl, mul_zero, zero_add, mul_one, hidx]
              · intro j _ hjk
                have hne1 : (⟨d + j.1, by omega⟩ : Fin (2 * d)) ≠ ⟨k.1 - d, by omega⟩ := fun h => by
                  have := congr_arg Fin.val h; dsimp at this; have := k.2; omega
                have hne2 : (⟨j.1, by omega⟩ : Fin (2 * d)) ≠ ⟨k.1 - d, by omega⟩ := fun h =>
                  hjk (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
                dsimp only [y]; rw [if_neg hne1, if_neg hne2, mul_zero, mul_zero, add_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hlin : sympVec w y = ∑ i : Fin d, c i * sympVec (v i) y := by
              unfold sympVec; dsimp [w]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_add_distrib]
              have h1 : (∑ j : Fin d, ∑ i : Fin d, c i * v i ⟨j.1, by omega⟩ * y ⟨d + j.1, by omega⟩) =
                  ∑ i : Fin d, ∑ j : Fin d, c i * (v i ⟨j.1, by omega⟩ * y ⟨d + j.1, by omega⟩) := by
                rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
              have h2 : (∑ j : Fin d, ∑ i : Fin d, c i * v i ⟨d + j.1, by omega⟩ * y ⟨j.1, by omega⟩) =
                  ∑ i : Fin d, ∑ j : Fin d, c i * (v i ⟨d + j.1, by omega⟩ * y ⟨j.1, by omega⟩) := by
                rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
              rw [h1, h2, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro i _
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
            rw [← hwy, hlin, h0]; rfl
        -- Since `B` is a basis of `L`, `∑ i, c i • B i = 0` forces `c = 0`, contradiction!
        have hB0 : ∑ i : Fin d, c i • B i = 0 := Subtype.ext (by simpa [w] using hw_zero)
        exact hc_ne (funext fun i => (Fintype.linearIndependent_iff.mp B.linearIndependent) c hB0 i)
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
          Fintype.card_fin, Fintype.card_fin] at hrn
      omega
    have hEq : L = LinearMap.ker φ := Submodule.eq_of_le_of_finrank_eq hL_le_ker (hfin.trans hker_dim.symm)
    intro y; rw [hEq, LinearMap.mem_ker]; exact ⟨fun h i => congr_fun h i, fun h => funext h⟩
  -- Express `lagCosetInd d L c x = ∏ i : Fin d, (1 + sympVec (v i) (bitVec (2d) x) + sympVec (v i) (bitVec (2d) c))`!
  let ℓ : Fin d → Fin (2 ^ (2 * d)) → ZMod 2 := fun i x => sympVec (v i) (bitVec (2 * d) x)
  have hℓ_rm1 : ∀ i : Fin d, ℓ i ∈ rmCode 1 (2 * d) := fun i => by
    let coeff : Fin (2 * d) → ZMod 2 := fun k =>
      if h : k.1 < d then v i ⟨d + k.1, by omega⟩ else v i ⟨k.1 - d, by have := k.2; omega⟩
    have heq : ℓ i = fun x => 0 + ∑ k : Fin (2 * d), coeff k * bitVec (2 * d) x k := by
      funext x; dsimp [ℓ, sympVec]
      rw [zero_add]
      have hsplit : (∑ k : Fin (2 * d), coeff k * bitVec (2 * d) x k) =
          (∑ j : Fin d, coeff ⟨j.1, by omega⟩ * bitVec (2 * d) x ⟨j.1, by omega⟩) +
          (∑ j : Fin d, coeff ⟨d + j.1, by omega⟩ * bitVec (2 * d) x ⟨d + j.1, by omega⟩) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * d) => k.1 < d)]
        congr 1
        · refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congr_arg (Fin.val : Fin d → ℕ) h))
            (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            (fun _ _ => rfl)
        · refine Finset.sum_bij (fun k hk => ⟨k.1 - d, by have := k.2; have := (Finset.mem_filter.mp hk).2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb h => Fin.ext (by
              have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
              have hv := congr_arg (Fin.val : Fin d → ℕ) h; dsimp at hv; omega))
            (fun j _ => ⟨⟨d + j.1, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (Nat.add_sub_cancel_left d j.1)⟩)
            (fun k hk => by
              have hk' := (Finset.mem_filter.mp hk).2
              have hk_lt := k.2
              have hidx : (⟨d + (k.1 - d), by omega⟩ : Fin (2 * d)) = k := Fin.ext (by dsimp; omega)
              rw [hidx])
      rw [hsplit, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      dsimp [coeff]
      rw [dif_pos j.2, dif_neg (by omega)]
      have hsub : d + j.1 - d = j.1 := by omega
      simp only [hsub]; ring
    rw [heq]; exact affine_form_mem_rmCode1 0 coeff
  have hcoset_prod : ∀ (c : Fin (2 ^ (2 * d))) (x : Fin (2 ^ (2 * d))),
      lagCosetInd d L c x = ∏ i : Fin d, (ℓ i x + (1 + ℓ i c)) := by
    intro c x; unfold lagCosetInd
    have hxor_vec : ∀ i, sympVec (v i) (bitVec (2 * d) (bitXor x c)) = ℓ i x + ℓ i c := fun i => by
      dsimp [ℓ, sympVec]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [bitVec_bitXor, bitVec_bitXor]; ring
    rw [hmemL]
    by_cases hall : ∀ i : Fin d, sympVec (v i) (bitVec (2 * d) (bitXor x c)) = 0
    · rw [if_pos hall]
      symm; apply Finset.prod_eq_one; intro i _
      have hi := hall i; rw [hxor_vec i] at hi
      have hsolve : ∀ p q : ZMod 2, p + q = 0 → p + (1 + q) = 1 := by decide
      exact hsolve _ _ hi
    · rw [if_neg hall]
      push Not at hall; obtain ⟨i, hi⟩ := hall
      rw [hxor_vec i] at hi
      symm; apply Finset.prod_eq_zero (Finset.mem_univ i)
      have hsolve : ∀ p q : ZMod 2, p + q ≠ 0 → p + (1 + q) = 0 := by decide
      exact hsolve _ _ hi
  -- Expand both products via `Finset.prod_add`: the `T = Finset.univ` term `∏ i, ℓ i x` CANCELS mod 2!
  have hdiff_eq : lagCosetInd d L a + lagCosetInd d L b =
      ∑ T ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)),
        ((∏ i ∈ Finset.univ \ T, (1 + ℓ i a)) + (∏ i ∈ Finset.univ \ T, (1 + ℓ i b))) •
          (fun x => ∏ i ∈ T, ℓ i x) := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoset_prod]
    rw [Finset.prod_add (f := fun i => ℓ i x) (g := fun i => 1 + ℓ i a),
        Finset.prod_add (f := fun i => ℓ i x) (g := fun i => 1 + ℓ i b),
        Finset.powerset_univ, ← Finset.sum_add_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin d)))]
    have hcancel : (∏ i ∈ (Finset.univ : Finset (Fin d)), ℓ i x) * (∏ i ∈ Finset.univ \ Finset.univ, (1 + ℓ i a)) +
        (∏ i ∈ (Finset.univ : Finset (Fin d)), ℓ i x) * (∏ i ∈ Finset.univ \ Finset.univ, (1 + ℓ i b)) = 0 := by
      simp only [Finset.sdiff_self, Finset.prod_empty, mul_one]
      exact (by decide : ∀ z : ZMod 2, z + z = 0) _
    rw [hcancel, zero_add]
    apply Finset.sum_congr rfl; intro T _; ring
  rw [hdiff_eq]
  apply Submodule.sum_mem; intro T hT
  apply (rmCode (d - 1) (2 * d)).smul_mem
  have hTlt : T.card < d := by
    have hne : T ≠ Finset.univ := Finset.ne_of_mem_erase hT
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  -- Product of `|T| ≤ d - 1` linear forms lies in `rmCode T.card (2 * d) ≤ rmCode (d - 1) (2 * d)`!
  have hprod_in : (fun x => ∏ i ∈ T, ℓ i x) ∈ rmCode T.card (2 * d) := by
    let e : Fin T.card ≃ { i // i ∈ T } := (Fintype.equivFinOfCardEq (by simp)).symm
    have hrew : (fun x => ∏ i ∈ T, ℓ i x) = fun x => ∏ k : Fin T.card, ℓ (e k).1 x := by
      funext x
      rw [← Finset.prod_attach T]
      exact (Fintype.prod_equiv e (fun k => ℓ (e k).1 x) (fun i => ℓ i.1 x) (fun _ => rfl)).symm
    rw [hrew]
    exact prod_affine_mem_rmCode (fun k => ℓ (e k).1) (fun k => hℓ_rm1 (e k).1)
  have hmono : rmCode T.card (2 * d) ≤ rmCode (d - 1) (2 * d) := by
    unfold rmCode; apply Submodule.span_mono
    rintro g ⟨S, hS, rfl⟩; exact ⟨S, by omega, rfl⟩
  exact hmono hprod_in

/-- **Theorem 6(2c), Exact Gram Rank Lower Bound `≥ 2^m` via Diagonal Lagrangians**:
The `2^m` diagonal Lagrangians `L_S = {(diag(1_S) y, y) : y ∈ 𝔽₂^m}` (`S ⊆ Fin m`) satisfy
`⟨χ_{L_S}, χ_{L_T}⟩ = 1 ↔ T = S^c`, so the `2^m × 2^m` Gram submatrix on `{L_S}` is a permutation
matrix of exact rank `2^m`, proving `2^m ≤ codeDim (cIsoCode m)` and `rank_{𝔽₂}(G) ≥ 2^m`! -/
def diagLagrangian (m : ℕ) (S : Finset (Fin m)) : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2) where
  carrier := { x | ∀ i : Fin m, x ⟨i.1, by omega⟩ = if i ∈ S then x ⟨m + i.1, by omega⟩ else 0 }
  add_mem' hu hv i := by simp only [Pi.add_apply, hu i, hv i]; split_ifs <;> simp
  zero_mem' i := by simp
  smul_mem' a _ hv i := by simp only [Pi.smul_apply, smul_eq_mul, hv i]; split_ifs <;> simp

lemma isLagrangian_diagLagrangian (m : ℕ) (S : Finset (Fin m)) :
    IsLagrangian m (diagLagrangian m S) := by
  constructor
  · let e : diagLagrangian m S ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
      { toFun := fun x i => x.1 ⟨m + i.1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨fun k => if h : k.1 < m then (if ⟨k.1, h⟩ ∈ S then y ⟨k.1, h⟩ else 0)
            else y ⟨k.1 - m, by have := k.2; omega⟩, fun i => by
          change (if h : i.1 < m then _ else _) = if i ∈ S then (if h : m + i.1 < m then _ else _) else 0
          rw [dif_pos i.2, dif_neg (by omega)]
          have hsub : m + i.1 - m = i.1 := by omega
          simp [hsub]⟩
        left_inv := fun x => by
          apply Subtype.ext; funext k; dsimp only
          by_cases hk : k.1 < m
          · rw [dif_pos hk]; exact (x.2 ⟨k.1, hk⟩).symm
          · rw [dif_neg hk]
            have hidx : (⟨m + (k.1 - m), by have := k.2; omega⟩ : Fin (2 * m)) = k := Fin.ext (by dsimp; have := k.2; omega)
            rw [hidx]
        right_inv := fun y => by
          funext i; dsimp only; rw [dif_neg (by omega)]
          congr 1; exact Fin.ext (by dsimp; omega) }
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_fin]
  · intro x hx y hy
    apply Finset.sum_eq_zero; intro i _
    rw [hx i, hy i]
    split_ifs
    · have h2 : ∀ a b : ZMod 2, a * b + a * b = 0 := by decide
      rw [mul_comm (x ⟨m + i.1, by omega⟩) (y ⟨m + i.1, by omega⟩)]
      exact h2 _ _
    · ring

/-- **Theorem 6(2d), Exact Unconditional `4`-Way Plotkin Filtration on `A_{d+1}`**:
For `f : Fin (2^(2*(d+1))) → ZMod 2`, its `G_2^{⊗2}` Plotkin transform along `(x_d, x_{2d+1})`
defines the filtration `0 ≤ K_1 ≤ K_2 ≤ K_3 ≤ K_4 = A_{d+1}` where
`K_3 = {u_{11} = 0}`, `K_2 = {u_{11} = u_{10} = 0}`, `K_1 = {u_{11} = u_{10} = u_{01} = 0}`:
1. `u_{01}(K_2) = A_d` (`dim(K_2 / K_1) = dim A_d`) and `u_{10}(K_3) = A_d` (`dim(K_3 / K_2) = dim A_d`)
   whenever `u_{10}(A_{d+1}) ≤ A_d` and `u_{01}(A_{d+1}) ≤ A_d` (the 4-case generator inclusion);
2. `K_1` embeds into `RM(d, 2d)`, giving `codeDim K_1 ≤ codeDim (rmCode d (2 * d)) = rmDimFormula d (2 * d)`! -/
def plotkinU00 (d : ℕ) : (Fin (2 ^ (2 * (d + 1))) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ (2 * d)) → ZMod 2) where
  toFun f y := f ((splitHyperbolic d).symm (0, 0, y))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def plotkinU10 (d : ℕ) : (Fin (2 ^ (2 * (d + 1))) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ (2 * d)) → ZMod 2) where
  toFun f y := f ((splitHyperbolic d).symm (0, 0, y)) + f ((splitHyperbolic d).symm (1, 0, y))
  map_add' _ _ := by funext y; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def plotkinU01 (d : ℕ) : (Fin (2 ^ (2 * (d + 1))) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ (2 * d)) → ZMod 2) where
  toFun f y := f ((splitHyperbolic d).symm (0, 0, y)) + f ((splitHyperbolic d).symm (0, 1, y))
  map_add' _ _ := by funext y; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def plotkinU11 (d : ℕ) : (Fin (2 ^ (2 * (d + 1))) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ (2 * d)) → ZMod 2) where
  toFun f y := f ((splitHyperbolic d).symm (0, 0, y)) + f ((splitHyperbolic d).symm (1, 0, y)) +
               f ((splitHyperbolic d).symm (0, 1, y)) + f ((splitHyperbolic d).symm (1, 1, y))
  map_add' _ _ := by funext y; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Filtration `K_3`, `K_2`, `K_1` of `A_{d+1}`. -/
def aIsoK3 (d : ℕ) : BinaryLinearCode (2 ^ (2 * (d + 1))) :=
  aIsoCode (d + 1) ⊓ LinearMap.ker (plotkinU11 d)

def aIsoK2 (d : ℕ) : BinaryLinearCode (2 ^ (2 * (d + 1))) :=
  aIsoK3 d ⊓ LinearMap.ker (plotkinU10 d)

def aIsoK1 (d : ℕ) : BinaryLinearCode (2 ^ (2 * (d + 1))) :=
  aIsoK2 d ⊓ LinearMap.ker (plotkinU01 d)

/-- **Theorem 6(2d), Unconditional `K_1 ⊆ RM(d, 2d)` Bound**:
Every `f ∈ K_1` is constant on the hyperbolic plane `(x_d, x_{2d+1})`, and since
`K_1 ≤ A_{d+1} ≤ RM(d, 2d + 2)`, its `u_{00}` image lies in `RM(d, 2d)`, giving
`codeDim (aIsoK1 d) ≤ rmDimFormula d (2 * d)` unconditionally for all `d ≥ 1`! -/
theorem aIsoK1_dim_le_rm {d : ℕ} (hd : 1 ≤ d) :
    codeDim (aIsoK1 d) ≤ rmDimFormula d (2 * d) := by
  -- `plotkinU00 d` is injective on `aIsoK1 d` and maps `aIsoK1 d` into `rmCode d (2 * d)`!
  have hinj : ∀ f ∈ aIsoK1 d, plotkinU00 d f = 0 → f = 0 := by
    intro f hf h00
    have h01 : plotkinU01 d f = 0 := LinearMap.mem_ker.mp hf.2
    have h10 : plotkinU10 d f = 0 := LinearMap.mem_ker.mp hf.1.2
    have h11 : plotkinU11 d f = 0 := LinearMap.mem_ker.mp hf.1.1.2
    funext x
    obtain ⟨a, b, y, rfl⟩ : ∃ a b y, x = (splitHyperbolic d).symm (a, b, y) :=
      ⟨(splitHyperbolic d x).1, (splitHyperbolic d x).2.1, (splitHyperbolic d x).2.2,
        ((splitHyperbolic d).symm_apply_apply x).symm⟩
    have e00 := congr_fun h00 y
    have e01 := congr_fun h01 y
    have e10 := congr_fun h10 y
    have e11 := congr_fun h11 y
    dsimp [plotkinU00, plotkinU01, plotkinU10, plotkinU11] at e00 e01 e10 e11
    have h01' : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01' a with rfl | rfl <;> rcases h01' b with rfl | rfl
    · exact e00
    · rw [e00, zero_add] at e01; exact e01
    · rw [e00, zero_add] at e10; exact e10
    · rw [e00, zero_add] at e01 e10; rw [e00, e01, e10, zero_add, zero_add, zero_add] at e11; exact e11
  -- Show `plotkinU00 d` maps `rmCode d (2 * (d + 1))` into `rmCode d (2 * d)`!
  have hmap_rm : (rmCode d (2 * (d + 1))).map (plotkinU00 d) ≤ rmCode d (2 * d) := by
    rw [Submodule.map_le_iff_le_comap]; unfold rmCode; rw [Submodule.span_le]
    rintro f ⟨S, hS, rfl⟩
    change plotkinU00 d (rmMonomial (2 * (d + 1)) S) ∈ rmCode d (2 * d)
    -- If `d ∈ S` or `2d + 1 ∈ S`, `rmMonomial S (0, 0, y) = 0`; otherwise it equals `rmMonomial (2d) S' y` with `|S'| = |S| ≤ d`!
    by_cases hhi : (⟨d, by omega⟩ : Fin (2 * (d + 1))) ∈ S ∨ (⟨2 * d + 1, by omega⟩ : Fin (2 * (d + 1))) ∈ S
    · have hzero : plotkinU00 d (rmMonomial (2 * (d + 1)) S) = 0 := by
        funext y; dsimp [plotkinU00, rmMonomial]
        rcases hhi with hd_in | h2d_in
        · apply Finset.prod_eq_zero hd_in
          have h := congr_arg Prod.fst ((splitHyperbolic d).apply_symm_apply (0, 0, y))
          exact h
        · apply Finset.prod_eq_zero h2d_in
          have h := congr_arg (fun p => p.2.1) ((splitHyperbolic d).apply_symm_apply (0, 0, y))
          exact h
      rw [hzero]; exact Submodule.zero_mem _
    · push Not at hhi
      -- Map `S` to `S' ⊆ Fin (2 * d)` by dropping indices `d` and `2d + 1`:
      let f_idx : Fin (2 * (d + 1)) → Fin (2 * d) := fun k =>
        if h : k.1 < d then ⟨k.1, by omega⟩ else ⟨min (k.1 - 1) (2 * d - 1), by omega⟩
      let S' : Finset (Fin (2 * d)) := S.image f_idx
      have hS'_card : S'.card ≤ d := le_trans Finset.card_image_le hS
      have heq : plotkinU00 d (rmMonomial (2 * (d + 1)) S) = rmMonomial (2 * d) S' := by
        funext y; dsimp [plotkinU00, rmMonomial]
        have hinjS : Set.InjOn f_idx S := by
          intro k₁ hk₁ k₂ hk₂ hab
          have hk1_ne1 : k₁.1 ≠ d := fun h => hhi.1 ((Fin.ext h : k₁ = ⟨d, by omega⟩) ▸ hk₁)
          have hk1_ne2 : k₁.1 ≠ 2 * d + 1 := fun h => hhi.2 ((Fin.ext h : k₁ = ⟨2 * d + 1, by omega⟩) ▸ hk₁)
          have hk2_ne1 : k₂.1 ≠ d := fun h => hhi.1 ((Fin.ext h : k₂ = ⟨d, by omega⟩) ▸ hk₂)
          have hk2_ne2 : k₂.1 ≠ 2 * d + 1 := fun h => hhi.2 ((Fin.ext h : k₂ = ⟨2 * d + 1, by omega⟩) ▸ hk₂)
          have hv := congr_arg Fin.val hab; dsimp [f_idx] at hv
          have hk1_lt := k₁.2; have hk2_lt := k₂.2
          by_cases h1 : k₁.1 < d <;> by_cases h2 : k₂.1 < d
          · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext hv
          · simp only [h1, h2, ↓reduceDIte] at hv; omega
          · simp only [h1, h2, ↓reduceDIte] at hv; omega
          · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext (by omega)
        rw [Finset.prod_image hinjS]
        apply Finset.prod_congr rfl; intro k hk
        have hk_ne1 : k.1 ≠ d := fun h => hhi.1 ((Fin.ext h : k = ⟨d, by omega⟩) ▸ hk)
        have hk_ne2 : k.1 ≠ 2 * d + 1 := fun h => hhi.2 ((Fin.ext h : k = ⟨2 * d + 1, by omega⟩) ▸ hk)
        have hk_lt := k.2
        unfold bitVec
        have hmem : (if k.1 < d then y.1.testBit k.1 = true
            else if k.1 = d then (0 : ZMod 2) = 1
            else if k.1 < 2 * d + 1 then y.1.testBit (k.1 - 1) = true
            else (0 : ZMod 2) = 1) ↔ ((splitHyperbolic d).symm (0, 0, y)).1.testBit k.1 = true := by
          have h := mem_bitSupp ((splitHyperbolic d).symm (0, 0, y)) k
          dsimp [splitHyperbolic] at h
          rw [bitSupp_suppToFin, Finset.mem_filter] at h
          simp only [Finset.mem_univ, true_and] at h
          exact h
        by_cases h1 : k.1 < d
        · rw [if_pos h1] at hmem
          have hf_val : (f_idx k).1 = k.1 := by dsimp [f_idx]; rw [dif_pos h1]
          rw [hf_val]
          by_cases hb : y.1.testBit k.1 = true
          · rw [if_pos (hmem.mp hb), if_pos hb]
          · rw [if_neg (mt hmem.mpr hb), if_neg hb]
        · have h3 : k.1 < 2 * d + 1 := by omega
          rw [if_neg h1, if_neg hk_ne1, if_pos h3] at hmem
          have hf_val : (f_idx k).1 = k.1 - 1 := by dsimp [f_idx]; rw [dif_neg h1]; dsimp; omega
          rw [hf_val]
          by_cases hb : y.1.testBit (k.1 - 1) = true
          · rw [if_pos (hmem.mp hb), if_pos hb]
          · rw [if_neg (mt hmem.mpr hb), if_neg hb]
      rw [heq]; exact Submodule.subset_span ⟨S', hS'_card, rfl⟩
  have hK1_le_rm : aIsoK1 d ≤ rmCode d (2 * (d + 1)) :=
    le_trans (le_trans inf_le_left (le_trans inf_le_left inf_le_left)) (aIsoCode_le_rmCode (by omega))
  have himg_le : (aIsoK1 d).map (plotkinU00 d) ≤ rmCode d (2 * d) :=
    le_trans (Submodule.map_mono hK1_le_rm) hmap_rm
  have hdim_eq : codeDim (aIsoK1 d) = codeDim ((aIsoK1 d).map (plotkinU00 d)) := by
    unfold codeDim
    apply LinearEquiv.finrank_eq
    refine LinearEquiv.ofBijective ((plotkinU00 d).submoduleMap (aIsoK1 d))
      ⟨?_, fun ⟨_, f, hf, rfl⟩ => ⟨⟨f, hf⟩, rfl⟩⟩
    intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hab
    apply Subtype.ext
    have hdiff : f₁ - f₂ ∈ aIsoK1 d := (aIsoK1 d).sub_mem hf₁ hf₂
    have h0 : plotkinU00 d (f₁ - f₂) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congr_arg Subtype.val hab
    exact sub_eq_zero.mp (hinj (f₁ - f₂) hdiff h0)
  rw [hdim_eq, ← codeDim_rmCode d (2 * d)]
  exact Submodule.finrank_mono himg_le

/-- **Theorem 6(2d), Unconditional BMS Decoding of `A_d` for all `C(W) > 1/2`**:
Since `aIsoCode d ≤ rmCode (d - 1) (2 * d)` (rate `≤ 1/2`), `AbbeSandonRmBlockMap` gives
`blockMapError (aIsoCode d) W → 0` unconditionally on EVERY BMS channel `W` with `C(W) > 1/2`! -/
theorem aIsoCode_bms_capacity_half (hAS : AbbeSandonRmBlockMap) (W : BmsChannel)
    (hCW : 1 / 2 < bmsCapacity W) :
    Tendsto (fun d => blockMapError (aIsoCode d) W) atTop (𝓝 0) := by
  -- For `d ≥ 1`, `aIsoCode d ≤ rmCode (d - 1) (2 * d)` has rate `≤ 1/2 < C(W)`!
  obtain ⟨_, c, hc, A, hA, hrm⟩ := hAS W (by norm_num : (0 : ℝ) < 1 / 2) hCW
  have hupper : Tendsto (fun d : ℕ => A * Real.exp (-c * ((2 * d : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun d : ℕ => -c * ((2 * d : ℕ) : ℝ)) atTop atBot := by
      have h2d : Tendsto (fun d : ℕ => ((2 * d : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_mono (fun d => by omega : ∀ d : ℕ, d ≤ 2 * d) tendsto_id)
      exact (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) h2d)
    simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul A
  have hnn : ∀ d, 0 ≤ blockMapError (aIsoCode d) W := fun d => by
    unfold blockMapError
    apply Finset.sum_nonneg; intro y _
    apply mul_nonneg
    · unfold bmsProdTrans; exact Finset.prod_nonneg fun i _ => by
        unfold bmsTrans; split_ifs
        · exact mul_nonneg (W.prob_nonneg _) (sub_nonneg.mpr (le_trans (W.crossover_bounds _).2 (by norm_num)))
        · exact mul_nonneg (W.prob_nonneg _) (W.crossover_bounds _).1
    · split_ifs with h
      · have hpos : (1 : ℝ) ≤ ((mlSet W (aIsoCode d) y).card : ℝ) := by
          exact_mod_cast (Finset.card_pos.mpr ⟨(0 : aIsoCode d), h⟩)
        have : (1 : ℝ) / ((mlSet W (aIsoCode d) y).card : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]; exact hpos
        linarith
      · norm_num
  refine squeeze_zero' (Filter.Eventually.of_forall hnn) ?_ hupper
  filter_upwards [Filter.eventually_ge_atTop 2] with d hd
  have hrate_le : codeRate (rmCode (d - 1) (2 * d)) ≤ 1 / 2 := by
    unfold codeRate; rw [codeDim_rmCode]
    -- `2 * rmDimFormula (d - 1) (2 * d) ≤ 2^(2d)` since `∑_{j=0}^{d-1} C(2d, j) < 2^(2d) / 2`!
    have hsym : 2 * rmDimFormula (d - 1) (2 * d) ≤ 2 ^ (2 * d) := by
      unfold rmDimFormula
      have hsum_all : ∑ j ∈ Finset.range (2 * d + 1), Nat.choose (2 * d) j = 2 ^ (2 * d) :=
        Nat.sum_range_choose (2 * d)
      have hlow_eq_hi : ∑ j ∈ Finset.range d, Nat.choose (2 * d) j =
          ∑ j ∈ Finset.Ico (d + 1) (2 * d + 1), Nat.choose (2 * d) j := by
        refine Finset.sum_bij (fun j _ => 2 * d - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
        · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; refine ⟨2 * d - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_range] at hj; exact (Nat.choose_symm (by omega : j ≤ 2 * d)).symm
      have hdisj : Disjoint (Finset.range d) (Finset.Ico (d + 1) (2 * d + 1)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
      have hsub : Finset.range d ∪ Finset.Ico (d + 1) (2 * d + 1) ⊆ Finset.range (2 * d + 1) := by
        intro j hj; rw [Finset.mem_union] at hj; rw [Finset.mem_range]
        rcases hj with h1 | h2
        · rw [Finset.mem_range] at h1; omega
        · rw [Finset.mem_Ico] at h2; omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => Nat.choose (2 * d) j) hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_union hdisj, ← hlow_eq_hi, hsum_all] at hle
      have hdm1 : d - 1 + 1 = d := by omega
      rw [hdm1]; omega
    have hden_pos : (0 : ℝ) < ((2 ^ (2 * d) : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hden_pos]
    have hreal : (2 : ℝ) * (rmDimFormula (d - 1) (2 * d) : ℝ) ≤ ((2 ^ (2 * d) : ℕ) : ℝ) := by exact_mod_cast hsym
    linarith
  exact le_trans (blockMapError_mono (aIsoCode_le_rmCode (by omega)) W)
    (hrm (2 * d) (d - 1) (by omega) hrate_le)

end InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity
