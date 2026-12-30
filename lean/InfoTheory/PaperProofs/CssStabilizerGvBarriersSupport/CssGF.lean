import InfoTheory.PaperProofs.CssStabilizerGvBarriersSupport.StabilizerGF
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Finite-Length Coset-Leader Generating-Function Bounds for Binary CSS Codes

Formalizes Theorem 4 (`thm:css-gf`) of `css-stabilizer-gv-barriers`:
- Binary Hamming weight `|x|_H`, Euclidean dual `U^⊥`, binary weight enumerator `W_U(z)`,
  binary MacWilliams identity `W_{U^⊥}(z) = 2^{-dim U} (1 + z)^n W_U((1-z)/(1+z))`,
  and CSS coset-leader generating functions `L_X(z)`, `L_Z(z)`.
- **Theorem 4(1)** (`thm:css-gf` Part 1): Cross-paired binary Cauchy–Schwarz bounds
  `L_X(z) ≥ 2^{-r_Z} (1+z)^n W_{S_Z}(t_bin) / W_{S_X}(b_bin)`,
  `L_Z(z) ≥ 2^{-r_X} (1+z)^n W_{S_X}(t_bin) / W_{S_Z}(b_bin)`,
  `L_X(z) L_Z(z) ≥ 2^{k-n} (1+z)^{2n} W_{S_X}(t_bin) W_{S_Z}(t_bin) / (W_{S_X}(b_bin) W_{S_Z}(b_bin))`,
  and crossover `t_bin ≥ b_bin ↔ z ≤ 3 - 2√2`.
- **Theorem 4(2)** (`thm:css-gf` Part 2): Full CSS Pivot-Fourier bounds
  `L_X(z) ≥ 2^{-r_Z} (1+z)^{n-r_X} W_{S_Z}(t_bin)`,
  `L_Z(z) ≥ 2^{-r_X} (1+z)^{n-r_Z} W_{S_X}(t_bin)`,
  `L_X(z) L_Z(z) ≥ 2^{k-n} (1+z)^{n+k} W_{S_X}(t_bin) W_{S_Z}(t_bin)`,
  plus exact equality on disjoint single-qubit CSS stabilizers `S_X = ⟨e_1,…,e_{r_X}⟩`,
  `S_Z = ⟨e_{r_X+1},…,e_{r_X+r_Z}⟩`.
-/

open scoped BigOperators Classical
open Real Finset

namespace InfoTheory.PaperProofs.CssStabilizerGvBarriers

/-- Binary vector `𝔽₂ᵐ`. -/
abbrev BitVector (m : ℕ) := Fin m → ZMod 2

/-- Binary linear subspace of `𝔽₂ᵐ`. -/
abbrev BitSubspace (m : ℕ) := Submodule (ZMod 2) (BitVector m)

/-- Standard Euclidean bilinear form on `𝔽₂ᵐ`. -/
def dotForm (m : ℕ) : LinearMap.BilinForm (ZMod 2) (BitVector m) :=
  dotProductBilin (ZMod 2) (ZMod 2)

lemma dotForm_nondegenerate (m : ℕ) : (dotForm m).Nondegenerate := by
  constructor
  · intro x hx
    ext i
    have h := hx (Pi.single i 1)
    change x ⬝ᵥ Pi.single i 1 = 0 at h
    simpa using h
  · intro x hx
    ext i
    have h := hx (Pi.single i 1)
    change Pi.single i 1 ⬝ᵥ x = 0 at h
    simpa using h

lemma dotForm_refl (m : ℕ) : (dotForm m).IsRefl := by
  intro x y h
  change x ⬝ᵥ y = 0 at h
  change y ⬝ᵥ x = 0
  rwa [dotProduct_comm]

/-- Orthogonality with respect to the standard dot product over `𝔽₂`. -/
def bitDual {m : ℕ} (U : BitSubspace m) : BitSubspace m :=
  (dotForm m).orthogonal U

lemma mem_bitDual_iff {m : ℕ} {U : BitSubspace m} {x : BitVector m} :
    x ∈ bitDual U ↔ ∀ u ∈ U, u ⬝ᵥ x = 0 := Iff.rfl

lemma bitDual_dim {m : ℕ} (U : BitSubspace m) :
    Module.finrank (ZMod 2) (bitDual U) = m - Module.finrank (ZMod 2) U := by
  rw [bitDual, LinearMap.BilinForm.finrank_orthogonal (dotForm_nondegenerate m)]
  simp

lemma bitDual_bitDual {m : ℕ} (U : BitSubspace m) : bitDual (bitDual U) = U :=
  LinearMap.BilinForm.orthogonal_orthogonal (dotForm_nondegenerate m) (dotForm_refl m) U

lemma bitSubspace_card {m : ℕ} (U : BitSubspace m) :
    Nat.card U = 2 ^ Module.finrank (ZMod 2) U := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- Single-bit Hamming weight. -/
def bitWt1 (b : ZMod 2) : ℕ := if b = 0 then 0 else 1

/-- Binary Hamming weight `|x|_H = ∑_j bitWt1 (x j)`. -/
def bitWeight {n : ℕ} (x : BitVector n) : ℕ := ∑ j : Fin n, bitWt1 (x j)

lemma bitWeight_zero {n : ℕ} : bitWeight (0 : BitVector n) = 0 := by
  simp [bitWeight, bitWt1]

lemma bitWeight_le {n : ℕ} (x : BitVector n) : bitWeight x ≤ n := by
  calc bitWeight x = ∑ j : Fin n, bitWt1 (x j) := rfl
    _ ≤ ∑ _j : Fin n, 1 := Finset.sum_le_sum fun j _ => by unfold bitWt1; split_ifs <;> omega
    _ = n := by simp

/-- Character indicator of the Euclidean dual `U^⊥`. -/
lemma sum_signChar_dot {n : ℕ} (U : BitSubspace n) (x : BitVector n) :
    ∑ u : U, signChar (u.1 ⬝ᵥ x) = if x ∈ bitDual U then (Fintype.card U : ℝ) else 0 := by
  classical
  split_ifs with hx
  · have h1 : ∀ u : U, signChar (u.1 ⬝ᵥ x) = 1 := fun u => by
      rw [mem_bitDual_iff] at hx; rw [hx u.1 u.2, signChar_zero]
    simp [h1]
  · rw [mem_bitDual_iff] at hx
    push_neg at hx
    obtain ⟨u0, hu0, hne⟩ := hx
    have h1 : u0 ⬝ᵥ x = 1 := by
      rcases zmod2_cases (u0 ⬝ᵥ x) with h | h
      · exact absurd h hne
      · exact h
    let e : U ≃ U := Equiv.addLeft ⟨u0, hu0⟩
    have hneg : ∑ u : U, signChar (u.1 ⬝ᵥ x) = - ∑ u : U, signChar (u.1 ⬝ᵥ x) := by
      conv_lhs => rw [← Equiv.sum_comp e]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      change signChar ((u0 + u.1) ⬝ᵥ x) = - signChar (u.1 ⬝ᵥ x)
      rw [add_dotProduct, h1, signChar_add, signChar_one]; ring
    linarith

/-- Binary Hamming weight enumerator `W_U(z) = ∑_{x ∈ U} z^{|x|_H}`. -/
noncomputable def binWeightEnum {n : ℕ} (U : BitSubspace n) (z : ℝ) : ℝ :=
  ∑ x : U, z ^ bitWeight x.1

lemma binWeightEnum_ge_one {n : ℕ} (U : BitSubspace n) {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ binWeightEnum U z := by
  classical
  unfold binWeightEnum
  calc (1 : ℝ) = z ^ bitWeight (0 : BitVector n) := by simp [bitWeight_zero]
    _ ≤ ∑ x : U, z ^ bitWeight x.1 :=
      Finset.single_le_sum (f := fun x : U => z ^ bitWeight x.1)
        (fun x _ => pow_nonneg hz _) (Finset.mem_univ ⟨0, U.zero_mem⟩)

lemma binWeightEnum_mono_z {n : ℕ} (U : BitSubspace n) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hle : z₁ ≤ z₂) :
    binWeightEnum U z₁ ≤ binWeightEnum U z₂ := by
  unfold binWeightEnum
  exact Finset.sum_le_sum fun x _ => pow_le_pow_left₀ hz₁ hle _

/-- Binary CSS parameters `t_bin`, `b_bin`, and `z_cut = 3 - 2 √2` (`eq:tbin-bbin`). -/
noncomputable def cssT (z : ℝ) : ℝ := (1 - z) / (1 + z)
noncomputable def cssB (z : ℝ) : ℝ := 2 * sqrt z / (1 + z)
noncomputable def cssZCut : ℝ := 3 - 2 * sqrt 2

/-- Crossover `t_bin ≥ b_bin ↔ z ≤ 3 - 2 √2` on `(0, 1]`. -/
lemma cssT_ge_cssB_iff {z : ℝ} (hz0 : 0 < z) :
    cssB z ≤ cssT z ↔ z ≤ cssZCut := by
  unfold cssT cssB cssZCut
  have h1z : 0 < 1 + z := by linarith
  rw [div_le_div_iff_of_pos_right h1z]
  have hsq : sqrt z ^ 2 = z := sq_sqrt hz0.le
  have hs0 : 0 < sqrt z := sqrt_pos.mpr hz0
  have hsq2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs2 : 0 < sqrt 2 := sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have h1 : (sqrt z + 1) ^ 2 ≤ 2 := by nlinarith
    have h2 : sqrt z + 1 ≤ sqrt 2 := by nlinarith
    have h3 : sqrt z ≤ sqrt 2 - 1 := by linarith
    have h4 : (sqrt 2 - 1) ^ 2 = 3 - 2 * sqrt 2 := by nlinarith
    nlinarith [sq_nonneg (sqrt 2 - 1 - sqrt z)]
  · intro h
    have h4 : (sqrt 2 - 1) ^ 2 = 3 - 2 * sqrt 2 := by nlinarith
    have h21 : 0 < sqrt 2 - 1 := by nlinarith
    have h3 : sqrt z ≤ sqrt 2 - 1 := by nlinarith
    nlinarith

/-- Single-bit binary Fourier transform. -/
lemma singleBit_fourier (u : ZMod 2) {z : ℝ} (hz : 0 < z) :
    ∑ x : ZMod 2, signChar (u * x) * z ^ bitWt1 x = (1 + z) * (cssT z) ^ bitWt1 u := by
  have h1z : 1 + z ≠ 0 := by linarith
  unfold cssT
  rcases zmod2_cases u with rfl | rfl <;>
  · rw [sum_zmod2]
    simp [signChar, bitWt1, zmod2_one_ne_zero]
    try field_simp [h1z]
    try ring

/-- Product factorization over `BitVector n`. -/
lemma sum_bitVec_prod {n : ℕ} (f : Fin n → ZMod 2 → ℝ) :
    ∑ x : BitVector n, ∏ j : Fin n, f j (x j) = ∏ j : Fin n, ∑ b : ZMod 2, f j b :=
  (Fintype.prod_sum f).symm

/-- **Binary MacWilliams Identity (`eq:macwilliams-bin`):**
for any binary subspace `U ⊆ 𝔽₂ⁿ` and `z > 0`,
`W_{U^⊥}(z) = 2^{-dim U} (1 + z)^n W_U((1 - z)/(1 + z))`. -/
theorem macwilliams_bin {n : ℕ} (U : BitSubspace n) {z : ℝ} (hz : 0 < z) :
    binWeightEnum (bitDual U) z =
      ((2 : ℝ) ^ Module.finrank (ZMod 2) U)⁻¹ * (1 + z) ^ n * binWeightEnum U (cssT z) := by
  classical
  have hcardU : (Fintype.card U : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) U := by
    have hc : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by
      rw [← Nat.card_eq_fintype_card, bitSubspace_card]
    exact_mod_cast hc
  have h1 : (Fintype.card U : ℝ) * binWeightEnum (bitDual U) z =
      ∑ x : BitVector n, (∑ u : U, signChar (u.1 ⬝ᵥ x)) * z ^ bitWeight x := by
    simp_rw [sum_signChar_dot, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    unfold binWeightEnum
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => x.1) (fun x _ => by simp [x.2])
      (fun a b _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ => rfl)
  have h2 : ∑ x : BitVector n, (∑ u : U, signChar (u.1 ⬝ᵥ x)) * z ^ bitWeight x =
      ∑ u : U, ∑ x : BitVector n, signChar (u.1 ⬝ᵥ x) * z ^ bitWeight x := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  have h3 : ∀ u : BitVector n,
      ∑ x : BitVector n, signChar (u ⬝ᵥ x) * z ^ bitWeight x =
      (1 + z) ^ n * (cssT z) ^ bitWeight u := by
    intro u
    have hprod : ∀ x : BitVector n,
        signChar (u ⬝ᵥ x) * z ^ bitWeight x =
        ∏ j : Fin n, (signChar (u j * x j) * z ^ bitWt1 (x j)) := by
      intro x
      unfold bitWeight
      rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
      congr 1
      unfold dotProduct
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp [signChar_zero]
      | @insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.prod_insert hat, signChar_add, ih]
    simp_rw [hprod]
    rw [show (∑ x : BitVector n, ∏ j : Fin n, (signChar (u j * x j) * z ^ bitWt1 (x j))) =
        ∏ j : Fin n, ∑ b : ZMod 2, (signChar (u j * b) * z ^ bitWt1 b) from
      (Fintype.prod_sum (fun j b => signChar (u j * b) * z ^ bitWt1 b)).symm]
    simp_rw [singleBit_fourier _ hz]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum]
    rfl
  rw [h2] at h1
  simp_rw [h3] at h1
  rw [← Finset.mul_sum] at h1
  have heq : (2 : ℝ) ^ Module.finrank (ZMod 2) U * binWeightEnum (bitDual U) z =
      (1 + z) ^ n * binWeightEnum U (cssT z) := by
    rw [← hcardU]; exact h1
  have h2ne : ((2 : ℝ) ^ Module.finrank (ZMod 2) U) ≠ 0 := by positivity
  calc binWeightEnum (bitDual U) z
      = ((2 : ℝ) ^ Module.finrank (ZMod 2) U)⁻¹ *
          ((2 : ℝ) ^ Module.finrank (ZMod 2) U * binWeightEnum (bitDual U) z) := by field_simp [h2ne]
    _ = ((2 : ℝ) ^ Module.finrank (ZMod 2) U)⁻¹ * ((1 + z) ^ n * binWeightEnum U (cssT z)) := by rw [heq]
    _ = ((2 : ℝ) ^ Module.finrank (ZMod 2) U)⁻¹ * (1 + z) ^ n * binWeightEnum U (cssT z) := by ring

/-- Subspace `S_X` viewed inside `S_Z^⊥` for a CSS pair `S_X ≤ bitDual S_Z`. -/
def cssInDual {n : ℕ} (SX SZ : BitSubspace n) : Submodule (ZMod 2) (bitDual SZ) :=
  SX.comap (bitDual SZ).subtype

/-- Coset space `S_Z^⊥ / S_X` for a CSS pair `(S_X, S_Z)`. -/
abbrev CssCoset {n : ℕ} (SX SZ : BitSubspace n) := (bitDual SZ) ⧸ cssInDual SX SZ

noncomputable def cssCosetElems {n : ℕ} (SX SZ : BitSubspace n) (C : CssCoset SX SZ) :
    Finset (bitDual SZ) := by
  classical
  exact Finset.univ.filter fun x => Submodule.Quotient.mk x = C

lemma cssCosetElems_nonempty {n : ℕ} (SX SZ : BitSubspace n) (C : CssCoset SX SZ) :
    (cssCosetElems SX SZ C).Nonempty := by
  classical
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ C
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Coset-leader Hamming weight `w_H(C) = min_{x ∈ C} |x|_H`. -/
noncomputable def cssCosetWeight {n : ℕ} (SX SZ : BitSubspace n) (C : CssCoset SX SZ) : ℕ :=
  (cssCosetElems SX SZ C).inf' (cssCosetElems_nonempty SX SZ C) (fun x => bitWeight x.1)

lemma cssCosetWeight_le {n : ℕ} (SX SZ : BitSubspace n) (x : bitDual SZ) :
    cssCosetWeight SX SZ (Submodule.Quotient.mk x) ≤ bitWeight x.1 := by
  classical
  exact Finset.inf'_le (s := cssCosetElems SX SZ (Submodule.Quotient.mk x))
    (f := fun y : bitDual SZ => bitWeight y.1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)

lemma cssCosetWeight_zero {n : ℕ} (SX SZ : BitSubspace n) :
    cssCosetWeight SX SZ (0 : CssCoset SX SZ) = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa [bitWeight_zero] using cssCosetWeight_le SX SZ 0

/-- CSS coset-leader generating function `L_X(z) = ∑_{C ∈ S_Z^⊥ / S_X} z^{w_H(C)}`
(and `L_Z(z) = cssCosetGF SZ SX z`). -/
noncomputable def cssCosetGF {n : ℕ} (SX SZ : BitSubspace n) (z : ℝ) : ℝ :=
  ∑ C : CssCoset SX SZ, z ^ cssCosetWeight SX SZ C

lemma cssCosetGF_ge_one {n : ℕ} (SX SZ : BitSubspace n) {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ cssCosetGF SX SZ z := by
  classical
  unfold cssCosetGF
  calc (1 : ℝ) = z ^ cssCosetWeight SX SZ (0 : CssCoset SX SZ) := by simp [cssCosetWeight_zero]
    _ ≤ ∑ C : CssCoset SX SZ, z ^ cssCosetWeight SX SZ C :=
      Finset.single_le_sum (f := fun C : CssCoset SX SZ => z ^ cssCosetWeight SX SZ C)
        (fun C _ => pow_nonneg hz _) (Finset.mem_univ _)

lemma cssCosetGF_mono {n : ℕ} (SX SZ : BitSubspace n) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hle : z₁ ≤ z₂) :
    cssCosetGF SX SZ z₁ ≤ cssCosetGF SX SZ z₂ := by
  unfold cssCosetGF
  exact Finset.sum_le_sum fun C _ => pow_le_pow_left₀ hz₁ hle _

/-- Single-bit shifted binary Fourier kernel `ψ_bin(s, u) = ∑_{x ∈ 𝔽₂} (-1)^{u x} z^{(x + (x+s))/2}`. -/
noncomputable def binShiftedKernel1 (z : ℝ) (s u : ZMod 2) : ℝ :=
  ∑ x : ZMod 2, signChar (u * x) * (sqrt z) ^ (bitWt1 x + bitWt1 (x + s))

lemma binShiftedKernel1_bounds (s u : ZMod 2) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ binShiftedKernel1 z s u ∧
    binShiftedKernel1 z s u ≤ (1 + z) * (cssB z) ^ bitWt1 s * (cssT z) ^ bitWt1 u := by
  have h1z : 0 < 1 + z := by linarith
  have hs0 : 0 < sqrt z := sqrt_pos.mpr hz0
  have hsq : sqrt z ^ 2 = z := sq_sqrt hz0.le
  unfold binShiftedKernel1 cssB cssT
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases u with rfl | rfl <;>
  · constructor <;>
    · rw [sum_zmod2]
      simp [signChar, bitWt1, zmod2_one_add_one, zmod2_one_ne_zero, abs_of_pos hs0]
      try field_simp [h1z.ne']
      try nlinarith [hsq]

/-- **Theorem 4(1) (`thm:css-gf` Part 1), Individual Bound (`eq:css-indiv-ratio`):**
for any CSS pair `S_X ≤ S_Z^⊥` with `r_Z = dim S_Z` and `z ∈ (0, 1]`,
`L_X(z) ≥ 2^{-r_Z} (1 + z)^n W_{S_Z}(t_bin) / W_{S_X}(b_bin)`. -/
theorem css_indiv_ratio {n : ℕ} (SX SZ : BitSubspace n) (hcss : SX ≤ bitDual SZ)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    ((2 : ℝ) ^ Module.finrank (ZMod 2) SZ)⁻¹ * (1 + z) ^ n *
        (binWeightEnum SZ (cssT z) / binWeightEnum SX (cssB z)) ≤
      cssCosetGF SX SZ z := by
  classical
  have hD_ge1 : 1 ≤ binWeightEnum (bitDual SZ) z := binWeightEnum_ge_one _ hz0.le
  have hSX_b_ge1 : 1 ≤ binWeightEnum SX (cssB z) := by
    apply binWeightEnum_ge_one; unfold cssB; positivity
  -- Cauchy-Schwarz across cosets of `S_Z^⊥ / S_X`:
  have hcs : binWeightEnum (bitDual SZ) z ^ 2 ≤
      cssCosetGF SX SZ z *
        ∑ C : CssCoset SX SZ, (∑ x ∈ cssCosetElems SX SZ C, (sqrt z) ^ bitWeight x.1) ^ 2 := by
    have hsplit : binWeightEnum (bitDual SZ) z =
        ∑ C : CssCoset SX SZ, ∑ x ∈ cssCosetElems SX SZ C, z ^ bitWeight x.1 := by
      unfold binWeightEnum cssCosetElems
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun x : bitDual SZ => (Submodule.Quotient.mk x : CssCoset SX SZ))
        (fun _ _ => Finset.mem_univ _)]
    have hbound_C : ∀ C : CssCoset SX SZ,
        ∑ x ∈ cssCosetElems SX SZ C, z ^ bitWeight x.1 ≤
          sqrt (z ^ cssCosetWeight SX SZ C) * ∑ x ∈ cssCosetElems SX SZ C, (sqrt z) ^ bitWeight x.1 := by
      intro C
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hwx : cssCosetWeight SX SZ C ≤ bitWeight x.1 := by
        have hmk : Submodule.Quotient.mk x = C := (Finset.mem_filter.mp hx).2
        rw [← hmk]; exact cssCosetWeight_le SX SZ x
      have hpow : z ^ bitWeight x.1 ≤ z ^ cssCosetWeight SX SZ C :=
        pow_le_pow_of_le_one hz0.le hz1 hwx
      have hsqx : (sqrt z) ^ bitWeight x.1 = sqrt (z ^ bitWeight x.1) := by
        induction bitWeight x.1 with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, ih, Real.sqrt_mul (pow_nonneg hz0.le m)]
      rw [hsqx]
      have hmul := mul_le_mul_of_nonneg_right (sqrt_le_sqrt hpow) (sqrt_nonneg (z ^ bitWeight x.1))
      rwa [mul_self_sqrt (pow_nonneg hz0.le _)] at hmul
    have hWD_le : binWeightEnum (bitDual SZ) z ≤
        ∑ C : CssCoset SX SZ, sqrt (z ^ cssCosetWeight SX SZ C) *
          ∑ x ∈ cssCosetElems SX SZ C, (sqrt z) ^ bitWeight x.1 := by
      rw [hsplit]; exact Finset.sum_le_sum fun C _ => hbound_C C
    have hsq_le := pow_le_pow_left₀ (by linarith) hWD_le 2
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (CssCoset SX SZ))
      (fun C => sqrt (z ^ cssCosetWeight SX SZ C))
      (fun C => ∑ x ∈ cssCosetElems SX SZ C, (sqrt z) ^ bitWeight x.1)
    have hsq_z : ∑ C : CssCoset SX SZ, sqrt (z ^ cssCosetWeight SX SZ C) ^ 2 = cssCosetGF SX SZ z := by
      unfold cssCosetGF
      exact Finset.sum_congr rfl fun C _ => sq_sqrt (pow_nonneg hz0.le _)
    rw [hsq_z] at hCS
    exact hsq_le.trans hCS
  -- Expand double sum:
  have hexpand : ∑ C : CssCoset SX SZ, (∑ x ∈ cssCosetElems SX SZ C, (sqrt z) ^ bitWeight x.1) ^ 2 =
      ∑ s : SX, ∑ x : bitDual SZ, (sqrt z) ^ (bitWeight x.1 + bitWeight (x.1 + s.1)) := by
    have hcoset_sq : ∀ C : CssCoset SX SZ,
        (∑ x ∈ cssCosetElems SX SZ C, (sqrt z) ^ bitWeight x.1) ^ 2 =
        ∑ x ∈ cssCosetElems SX SZ C, ∑ s : SX, (sqrt z) ^ (bitWeight x.1 + bitWeight (x.1 + s.1)) := by
      intro C
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum]
      have hmkx : Submodule.Quotient.mk x = C := (Finset.mem_filter.mp hx).2
      refine Finset.sum_bij (fun y hy => ⟨y.1 - x.1, by
        have hmky : Submodule.Quotient.mk y = C := (Finset.mem_filter.mp hy).2
        have hq : (Submodule.Quotient.mk (y - x) : CssCoset SX SZ) = 0 := by
          change Submodule.mkQ (cssInDual SX SZ) (y - x) = 0
          rw [map_sub]; exact sub_eq_zero.mpr (hmky.trans hmkx.symm)
        exact (Submodule.Quotient.mk_eq_zero (cssInDual SX SZ)).mp hq⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))
        (fun s _ => ⟨⟨x.1 + s.1, (bitDual SZ).add_mem x.2 (hcss s.2)⟩, by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hs0 : (Submodule.Quotient.mk (⟨s.1, hcss s.2⟩ : bitDual SZ) : CssCoset SX SZ) = 0 :=
            (Submodule.Quotient.mk_eq_zero (cssInDual SX SZ)).mpr s.2
          have hadd : (⟨x.1 + s.1, (bitDual SZ).add_mem x.2 (hcss s.2)⟩ : bitDual SZ) =
              x + ⟨s.1, hcss s.2⟩ := rfl
          rw [hadd, Submodule.Quotient.mk_add, hmkx, hs0, add_zero],
          Subtype.ext (add_sub_cancel_left x.1 s.1)⟩)
        (fun y _ => by simp only [← pow_add, add_sub_cancel])
    simp_rw [hcoset_sq]
    unfold cssCosetElems
    rw [Finset.sum_fiberwise_of_maps_to
      (g := fun x : bitDual SZ => (Submodule.Quotient.mk x : CssCoset SX SZ))
      (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_comm
  -- Bound each shift sum using `binShiftedKernel1_bounds`:
  have hshift_le : ∀ s : SX,
      ∑ x : bitDual SZ, (sqrt z) ^ (bitWeight x.1 + bitWeight (x.1 + s.1)) ≤
      (cssB z) ^ bitWeight s.1 * binWeightEnum (bitDual SZ) z := by
    intro s
    have hcardSZ : (Fintype.card SZ : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) SZ := by
      have hc : Fintype.card SZ = 2 ^ Module.finrank (ZMod 2) SZ := by
        rw [← Nat.card_eq_fintype_card, bitSubspace_card]
      exact_mod_cast hc
    have h1 : (Fintype.card SZ : ℝ) *
        ∑ x : bitDual SZ, (sqrt z) ^ (bitWeight x.1 + bitWeight (x.1 + s.1)) =
        ∑ u : SZ, ∏ j : Fin n, binShiftedKernel1 z (s.1 j) (u.1 j) := by
      have hA : (Fintype.card SZ : ℝ) *
          ∑ x : bitDual SZ, (sqrt z) ^ (bitWeight x.1 + bitWeight (x.1 + s.1)) =
          ∑ x : BitVector n, (∑ u : SZ, signChar (u.1 ⬝ᵥ x)) *
            (sqrt z) ^ (bitWeight x + bitWeight (x + s.1)) := by
        simp_rw [sum_signChar_dot, ite_mul, zero_mul]
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun x _ => x.1) (fun x _ => by simp [x.2])
          (fun a b _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
          (fun x _ => rfl)
      rw [hA]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hprod : ∀ x : BitVector n,
          signChar (u.1 ⬝ᵥ x) * (sqrt z) ^ (bitWeight x + bitWeight (x + s.1)) =
          ∏ j : Fin n, (signChar (u.1 j * x j) * (sqrt z) ^ (bitWt1 (x j) + bitWt1 (x j + s.1 j))) := by
        intro x
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        congr 1
        · unfold dotProduct
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => simp [signChar_zero]
          | @insert a t hat ih =>
            rw [Finset.sum_insert hat, Finset.prod_insert hat, signChar_add, ih]
        · unfold bitWeight; rw [← Finset.sum_add_distrib]; rfl
      simp_rw [hprod]
      exact (Fintype.prod_sum (fun j b => signChar (u.1 j * b) * (sqrt z) ^ (bitWt1 b + bitWt1 (b + s.1 j)))).symm
    have h2 : ∑ u : SZ, ∏ j : Fin n, binShiftedKernel1 z (s.1 j) (u.1 j) ≤
        (1 + z) ^ n * (cssB z) ^ bitWeight s.1 * binWeightEnum SZ (cssT z) := by
      calc ∑ u : SZ, ∏ j : Fin n, binShiftedKernel1 z (s.1 j) (u.1 j)
          ≤ ∑ u : SZ, ∏ j : Fin n, ((1 + z) * (cssB z) ^ bitWt1 (s.1 j) * (cssT z) ^ bitWt1 (u.1 j)) := by
            refine Finset.sum_le_sum fun u _ => ?_
            gcongr with j _
            · intro j _; exact (binShiftedKernel1_bounds _ _ hz0 hz1).1
            · exact (binShiftedKernel1_bounds _ _ hz0 hz1).2
        _ = (1 + z) ^ n * (cssB z) ^ bitWeight s.1 * binWeightEnum SZ (cssT z) := by
            unfold binWeightEnum bitWeight
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    have hmac := macwilliams_bin SZ hz0
    have hmac' : (1 + z) ^ n * binWeightEnum SZ (cssT z) =
        (2 : ℝ) ^ Module.finrank (ZMod 2) SZ * binWeightEnum (bitDual SZ) z := by
      rw [hmac]; field_simp [(by positivity : ((2 : ℝ) ^ Module.finrank (ZMod 2) SZ) ≠ 0)]
    have hmul : (2 : ℝ) ^ Module.finrank (ZMod 2) SZ *
        ∑ x : bitDual SZ, (sqrt z) ^ (bitWeight x.1 + bitWeight (x.1 + s.1)) ≤
        (2 : ℝ) ^ Module.finrank (ZMod 2) SZ * ((cssB z) ^ bitWeight s.1 * binWeightEnum (bitDual SZ) z) := by
      calc (2 : ℝ) ^ Module.finrank (ZMod 2) SZ *
            ∑ x : bitDual SZ, (sqrt z) ^ (bitWeight x.1 + bitWeight (x.1 + s.1))
          = (Fintype.card SZ : ℝ) *
            ∑ x : bitDual SZ, (sqrt z) ^ (bitWeight x.1 + bitWeight (x.1 + s.1)) := by rw [hcardSZ]
        _ = ∑ u : SZ, ∏ j : Fin n, binShiftedKernel1 z (s.1 j) (u.1 j) := h1
        _ ≤ (1 + z) ^ n * (cssB z) ^ bitWeight s.1 * binWeightEnum SZ (cssT z) := h2
        _ = (cssB z) ^ bitWeight s.1 * ((1 + z) ^ n * binWeightEnum SZ (cssT z)) := by ring
        _ = (cssB z) ^ bitWeight s.1 * ((2 : ℝ) ^ Module.finrank (ZMod 2) SZ * binWeightEnum (bitDual SZ) z) := by rw [hmac']
        _ = (2 : ℝ) ^ Module.finrank (ZMod 2) SZ * ((cssB z) ^ bitWeight s.1 * binWeightEnum (bitDual SZ) z) := by ring
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hsum_shift : ∑ s : SX, ∑ x : bitDual SZ, (sqrt z) ^ (bitWeight x.1 + bitWeight (x.1 + s.1)) ≤
      binWeightEnum SX (cssB z) * binWeightEnum (bitDual SZ) z := by
    calc _ ≤ ∑ s : SX, (cssB z) ^ bitWeight s.1 * binWeightEnum (bitDual SZ) z :=
          Finset.sum_le_sum fun s _ => hshift_le s
      _ = binWeightEnum SX (cssB z) * binWeightEnum (bitDual SZ) z := by
          unfold binWeightEnum; rw [Finset.sum_mul]
  rw [hexpand] at hcs
  have hcs2 := hcs.trans (mul_le_mul_of_nonneg_left hsum_shift (by linarith [cssCosetGF_ge_one SX SZ hz0.le]))
  have hWD_le : binWeightEnum (bitDual SZ) z ≤ cssCosetGF SX SZ z * binWeightEnum SX (cssB z) := by nlinarith
  rw [macwilliams_bin SZ hz0] at hWD_le
  have hSX_pos : 0 < binWeightEnum SX (cssB z) := by linarith
  calc ((2 : ℝ) ^ Module.finrank (ZMod 2) SZ)⁻¹ * (1 + z) ^ n *
          (binWeightEnum SZ (cssT z) / binWeightEnum SX (cssB z))
      = (((2 : ℝ) ^ Module.finrank (ZMod 2) SZ)⁻¹ * (1 + z) ^ n * binWeightEnum SZ (cssT z)) /
          binWeightEnum SX (cssB z) := by ring
    _ ≤ (cssCosetGF SX SZ z * binWeightEnum SX (cssB z)) / binWeightEnum SX (cssB z) :=
        div_le_div_of_nonneg_right hWD_le hSX_pos.le
    _ = cssCosetGF SX SZ z := mul_div_cancel_right₀ _ hSX_pos.ne'

/-- **Theorem 4(1) (`thm:css-gf` Part 1), Cross-Paired Product Bound (`eq:css-cross-ratio`):**
for any binary `[[n, k]]` CSS code `(S_X, S_Z)` with `r_X + r_Z = n - k` and `z ∈ (0, 1]`,
`L_X(z) L_Z(z) ≥ 2^{k-n} (1 + z)^{2n} (W_{S_X}(t_bin) W_{S_Z}(t_bin)) / (W_{S_X}(b_bin) W_{S_Z}(b_bin))`. -/
theorem css_cross_paired_ratio {n k : ℕ} (SX SZ : BitSubspace n) (hcss : SX ≤ bitDual SZ)
    (hsum : Module.finrank (ZMod 2) SX + Module.finrank (ZMod 2) SZ = n - k)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (2 * n) *
        ((binWeightEnum SX (cssT z) * binWeightEnum SZ (cssT z)) /
          (binWeightEnum SX (cssB z) * binWeightEnum SZ (cssB z))) ≤
      cssCosetGF SX SZ z * cssCosetGF SZ SX z := by
  have hcss' : SZ ≤ bitDual SX := by
    have h := (dotForm n).orthogonal_le hcss
    change bitDual (bitDual SZ) ≤ bitDual SX at h
    rwa [bitDual_bitDual] at h
  have hX := css_indiv_ratio SX SZ hcss hz0 hz1
  have hZ := css_indiv_ratio SZ SX hcss' hz0 hz1
  have hnnX : 0 ≤ ((2 : ℝ) ^ Module.finrank (ZMod 2) SZ)⁻¹ * (1 + z) ^ n *
      (binWeightEnum SZ (cssT z) / binWeightEnum SX (cssB z)) := by
    have ht0 : 0 ≤ cssT z := div_nonneg (by linarith) (by linarith)
    have hb0 : 0 ≤ cssB z := by unfold cssB; positivity
    have h1 := binWeightEnum_ge_one SZ ht0
    have h2 := binWeightEnum_ge_one SX hb0
    positivity
  have hnnZ : 0 ≤ ((2 : ℝ) ^ Module.finrank (ZMod 2) SX)⁻¹ * (1 + z) ^ n *
      (binWeightEnum SX (cssT z) / binWeightEnum SZ (cssB z)) := by
    have ht0 : 0 ≤ cssT z := div_nonneg (by linarith) (by linarith)
    have hb0 : 0 ≤ cssB z := by unfold cssB; positivity
    have h1 := binWeightEnum_ge_one SX ht0
    have h2 := binWeightEnum_ge_one SZ hb0
    positivity
  have hmul := mul_le_mul hX hZ hnnZ (hnnX.trans hX)
  have heq : (((2 : ℝ) ^ Module.finrank (ZMod 2) SZ)⁻¹ * (1 + z) ^ n *
        (binWeightEnum SZ (cssT z) / binWeightEnum SX (cssB z))) *
      (((2 : ℝ) ^ Module.finrank (ZMod 2) SX)⁻¹ * (1 + z) ^ n *
        (binWeightEnum SX (cssT z) / binWeightEnum SZ (cssB z))) =
      ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (2 * n) *
        ((binWeightEnum SX (cssT z) * binWeightEnum SZ (cssT z)) /
          (binWeightEnum SX (cssB z) * binWeightEnum SZ (cssB z))) := by
    rw [← hsum, pow_add, mul_inv, show 2 * n = n + n by omega, pow_add]
    ring
  linarith

/-- Binary coordinate subspace `V(P) = {x : ∀ j ∈ P, x j = 0}` for a pivot set `P ⊆ Fin n`. -/
def binPivotSubspace {n : ℕ} (P : Finset (Fin n)) : BitSubspace n where
  carrier := {x | ∀ j ∈ P, x j = 0}
  add_mem' {x y} hx hy j hj := by simp [hx j hj, hy j hj]
  zero_mem' j _ := rfl
  smul_mem' c {x} hx j hj := by simp [hx j hj]

/-- Existence of a complementary coordinate pivot set `P ⊆ Fin n` of size `dim U` for every `U : BitSubspace n`. -/
theorem exists_bin_pivot_set {n : ℕ} (U : BitSubspace n) :
    ∃ P : Finset (Fin n), P.card = Module.finrank (ZMod 2) U ∧ U ⊓ binPivotSubspace P = ⊥ := by
  classical
  let eval (j : Fin n) : Module.Dual (ZMod 2) U :=
    { toFun := fun x => x.1 j
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hspan : Submodule.span (ZMod 2) (Set.range eval) = ⊤ := by
    rw [eq_top_iff]
    let evMap : U →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := fun x j => eval j x
        map_add' := fun x y => by ext j; exact map_add (eval j) x y
        map_smul' := fun c x => by ext j; exact map_smul (eval j) c x }
    have hev_inj : Function.Injective evMap := fun x y hxy => Subtype.ext (funext fun j => congrFun hxy j)
    have hdual_surj : Function.Surjective evMap.dualMap :=
      LinearMap.dualMap_surjective_iff.mpr hev_inj
    intro f _
    obtain ⟨g, rfl⟩ := hdual_surj f
    have hg_eq : evMap.dualMap g = ∑ j : Fin n, g (Pi.single j 1) • eval j := by
      ext x
      simp only [LinearMap.dualMap_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      have hx_eq : evMap x = ∑ j : Fin n, eval j x • Pi.single j (1 : ZMod 2) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply, evMap]
      conv_lhs => rw [hx_eq, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hg_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨I, hI_sub, hI_span, hI_ind⟩ := exists_linearIndependent (ZMod 2) (Set.range eval)
  have hI_fin : I.Finite := (Set.finite_range eval).subset hI_sub
  let pick : I → Fin n := fun i => Classical.choose (hI_sub i.2)
  have hpick : ∀ i : I, eval (pick i) = i.1 := fun i => Classical.choose_spec (hI_sub i.2)
  have hpick_inj : Function.Injective pick := fun a b hab => Subtype.ext (by rw [← hpick a, ← hpick b, hab])
  let P : Finset (Fin n) := hI_fin.toFinset.attach.image (fun i => pick ⟨i.1, hI_fin.mem_toFinset.mp i.2⟩)
  refine ⟨P, ?_, ?_⟩
  · have hcard_P : P.card = hI_fin.toFinset.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro a b hab
        exact Subtype.ext (congrArg (Subtype.val : I → Module.Dual (ZMod 2) U) (hpick_inj hab))
    have hbasis : Module.Basis I (ZMod 2) (Module.Dual (ZMod 2) U) :=
      Module.Basis.mk hI_ind (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hI_span, hspan])
    have hfin : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) U) = Nat.card I :=
      Module.finrank_eq_nat_card_basis hbasis
    have hdual_dim : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) U) = Module.finrank (ZMod 2) U :=
      Subspace.dual_finrank_eq
    rw [hcard_P, ← hdual_dim, hfin]
    have hnc : I.ncard = hI_fin.toFinset.card := Set.ncard_eq_toFinset_card I hI_fin
    rw [← hnc, Nat.card_coe_set_eq]
  · rw [eq_bot_iff]
    intro x hx
    have hkill : ∀ i : I, i.1 ⟨x, hx.1⟩ = 0 := by
      intro i
      rw [← hpick i]
      have hpP : pick i ∈ P := Finset.mem_image.mpr
        ⟨⟨i.1, hI_fin.mem_toFinset.mpr i.2⟩, Finset.mem_attach _ _, rfl⟩
      exact hx.2 (pick i) hpP
    have hall : ∀ f : Module.Dual (ZMod 2) U, f ⟨x, hx.1⟩ = 0 := by
      intro f
      have hf : f ∈ Submodule.span (ZMod 2) I := by rw [hI_span, hspan]; trivial
      induction hf using Submodule.span_induction with
      | mem y hy => exact hkill ⟨y, hy⟩
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul c a _ ha => simp [ha]
    exact congrArg Subtype.val (show (⟨x, hx.1⟩ : U) = 0 from Subtype.ext (funext fun j => hall (eval j)))

/-- **Theorem 4(2) (`thm:css-gf` Part 2), Individual Full CSS Pivot-Fourier Bound (`eq:css-indiv-pivot`):**
for any CSS pair `S_X ≤ S_Z^⊥` and `z ∈ (0, 1]`,
`L_X(z) ≥ 2^{-dim S_Z} (1 + z)^{n - dim S_X} W_{S_Z}(t_bin)`. -/
theorem css_indiv_pivot_fourier {n : ℕ} (SX SZ : BitSubspace n) (hcss : SX ≤ bitDual SZ)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    ((2 : ℝ) ^ Module.finrank (ZMod 2) SZ)⁻¹ * (1 + z) ^ (n - Module.finrank (ZMod 2) SX) *
        binWeightEnum SZ (cssT z) ≤
      cssCosetGF SX SZ z := by
  classical
  obtain ⟨P, hPcard, hcompl⟩ := exists_bin_pivot_set SX
  set V := binPivotSubspace P
  have hL_ge : binWeightEnum (bitDual SZ ⊓ V) z ≤ cssCosetGF SX SZ z := by
    unfold binWeightEnum cssCosetGF
    let f : (bitDual SZ ⊓ V : BitSubspace n) ↪ CssCoset SX SZ :=
      ⟨fun x => Submodule.Quotient.mk ⟨x.1, x.2.1⟩, fun x y hxy => by
        dsimp at hxy
        have hsub : (⟨x.1, x.2.1⟩ - ⟨y.1, y.2.1⟩ : bitDual SZ) ∈ cssInDual SX SZ :=
          (Submodule.Quotient.mk_eq_zero (cssInDual SX SZ)).mp (by
            change Submodule.mkQ (cssInDual SX SZ) (⟨x.1, x.2.1⟩ - ⟨y.1, y.2.1⟩) = 0
            rw [map_sub]; exact sub_eq_zero.mpr hxy)
        have hsubV : x.1 - y.1 ∈ V := V.sub_mem x.2.2 y.2.2
        have hbot : x.1 - y.1 ∈ (⊥ : BitSubspace n) := hcompl ▸ ⟨hsub, hsubV⟩
        exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot (ZMod 2)).mp hbot))⟩
    calc ∑ x : (bitDual SZ ⊓ V : BitSubspace n), z ^ bitWeight x.1
        ≤ ∑ x : (bitDual SZ ⊓ V : BitSubspace n), z ^ cssCosetWeight SX SZ (f x) :=
          Finset.sum_le_sum fun x _ => pow_le_pow_of_le_one hz0.le hz1 (cssCosetWeight_le SX SZ ⟨x.1, x.2.1⟩)
      _ = ∑ C ∈ Finset.univ.map f, z ^ cssCosetWeight SX SZ C := by rw [Finset.sum_map]
      _ ≤ ∑ C : CssCoset SX SZ, z ^ cssCosetWeight SX SZ C :=
          Finset.sum_le_univ_sum_of_nonneg fun C => pow_nonneg hz0.le _
  let localV (j : Fin n) : Finset (ZMod 2) := Finset.univ.filter fun b : ZMod 2 => j ∈ P → b = 0
  let phi (j : Fin n) (u : ZMod 2) : ℝ := ∑ b ∈ localV j, signChar (u * b) * z ^ bitWt1 b
  have hcardSZ : (Fintype.card SZ : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) SZ := by
    have hc : Fintype.card SZ = 2 ^ Module.finrank (ZMod 2) SZ := by
      rw [← Nat.card_eq_fintype_card, bitSubspace_card]
    exact_mod_cast hc
  have hDV_expand : (2 : ℝ) ^ Module.finrank (ZMod 2) SZ * binWeightEnum (bitDual SZ ⊓ V) z =
      ∑ u : SZ, ∏ j : Fin n, phi j (u.1 j) := by
    rw [← hcardSZ]
    have h1 : (Fintype.card SZ : ℝ) * binWeightEnum (bitDual SZ ⊓ V) z =
        ∑ x : BitVector n, (if x ∈ V then (∑ u : SZ, signChar (u.1 ⬝ᵥ x)) * z ^ bitWeight x else 0) := by
      simp_rw [sum_signChar_dot, ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      unfold binWeightEnum
      rw [Finset.mul_sum]
      have hfilt : ∑ x ∈ Finset.univ.filter (fun x : BitVector n => x ∈ V),
            (if x ∈ bitDual SZ then (Fintype.card SZ : ℝ) * z ^ bitWeight x else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : BitVector n => x ∈ bitDual SZ ⊓ V),
            (Fintype.card SZ : ℝ) * z ^ bitWeight x := by
        rw [← Finset.sum_filter, Finset.filter_filter]
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_inf]
        exact and_comm
      rw [hfilt]
      refine Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun a _ b _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ => rfl)
    rw [h1]
    have hswap : ∑ x : BitVector n, (if x ∈ V then (∑ u : SZ, signChar (u.1 ⬝ᵥ x)) * z ^ bitWeight x else 0) =
        ∑ u : SZ, ∑ x : BitVector n,
          ∏ j : Fin n, (if x j ∈ localV j then signChar (u.1 j * x j) * z ^ bitWt1 (x j) else 0) := by
      have hmul : ∀ x : BitVector n,
          (if x ∈ V then (∑ u : SZ, signChar (u.1 ⬝ᵥ x)) * z ^ bitWeight x else 0) =
          ∑ u : SZ, ∏ j : Fin n, (if x j ∈ localV j then signChar (u.1 j * x j) * z ^ bitWt1 (x j) else 0) := by
        intro x
        by_cases hxV : x ∈ V
        · rw [if_pos hxV, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hmem : ∀ j, x j ∈ localV j := fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxV j⟩
          simp_rw [hmem, ite_true]
          unfold bitWeight
          rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
          congr 1
          unfold dotProduct
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => simp [signChar_zero]
          | @insert a t hat ih =>
            rw [Finset.sum_insert hat, Finset.prod_insert hat, signChar_add, ih]
        · rw [if_neg hxV]
          have hex : ∃ j, x j ∉ localV j := by
            by_contra hall; push_neg at hall
            exact hxV fun j hj => (Finset.mem_filter.mp (hall j)).2 hj
          obtain ⟨j0, hj0⟩ := hex
          symm; refine Finset.sum_eq_zero fun u _ => ?_
          exact Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hj0)
      simp_rw [hmul]; exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show (∑ x : BitVector n, ∏ j : Fin n,
          (if x j ∈ localV j then signChar (u.1 j * x j) * z ^ bitWt1 (x j) else 0)) =
        ∏ j : Fin n, ∑ b : ZMod 2,
          (if b ∈ localV j then signChar (u.1 j * b) * z ^ bitWt1 b else 0) from
      (Fintype.prod_sum (fun j b => if b ∈ localV j then signChar (u.1 j * b) * z ^ bitWt1 b else 0)).symm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [phi]
  have hlocal : ∀ (j : Fin n) (u : ZMod 2),
      (if j ∈ P then (1 : ℝ) else 1 + z) * (cssT z) ^ bitWt1 u ≤ phi j u := by
    intro j u
    have h1z : 0 < 1 + z := by linarith
    have ht0 : 0 ≤ cssT z := div_nonneg (by linarith) h1z.le
    have ht1 : cssT z ≤ 1 := (div_le_one h1z).mpr (by linarith)
    unfold phi localV cssT
    by_cases hj : j ∈ P <;> rcases zmod2_cases u with rfl | rfl <;>
    · simp only [hj, ite_true, ite_false, true_implies, false_implies, Finset.sum_filter]
      rw [sum_zmod2]
      simp [signChar, bitWt1, zmod2_one_ne_zero]
      try field_simp [h1z.ne']
      try nlinarith
  have hlocal_nn : ∀ (j : Fin n) (u : ZMod 2),
      0 ≤ (if j ∈ P then (1 : ℝ) else 1 + z) * (cssT z) ^ bitWt1 u := by
    intro j u
    have ht0 : 0 ≤ cssT z := div_nonneg (by linarith) (by linarith)
    split_ifs <;> positivity
  have hprod_factor : ∏ j : Fin n, (if j ∈ P then (1 : ℝ) else 1 + z) =
      (1 + z) ^ (n - Module.finrank (ZMod 2) SX) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hcard : (Finset.univ.filter fun j : Fin n => j ∉ P).card = n - Module.finrank (ZMod 2) SX := by
      have hcompl_card : (Finset.univ \ P).card = n - P.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [← hPcard, ← hcompl_card]
      congr 1; ext j; simp
    rw [hcard]
  have hmain : (1 + z) ^ (n - Module.finrank (ZMod 2) SX) * binWeightEnum SZ (cssT z) ≤
      (2 : ℝ) ^ Module.finrank (ZMod 2) SZ * binWeightEnum (bitDual SZ ⊓ V) z := by
    rw [hDV_expand]
    unfold binWeightEnum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    calc (1 + z) ^ (n - Module.finrank (ZMod 2) SX) * (cssT z) ^ bitWeight u.1
        = ∏ j : Fin n, ((if j ∈ P then (1 : ℝ) else 1 + z) * (cssT z) ^ bitWt1 (u.1 j)) := by
          unfold bitWeight
          rw [Finset.prod_mul_distrib, hprod_factor, ← Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ j : Fin n, phi j (u.1 j) := by
          gcongr with j _
          · intro j _; exact hlocal_nn j (u.1 j)
          · exact hlocal j (u.1 j)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Module.finrank (ZMod 2) SZ := by positivity
  have hstep := (inv_mul_le_iff₀ h2pos).mpr hmain
  have hstep' : ((2 : ℝ) ^ Module.finrank (ZMod 2) SZ)⁻¹ * (1 + z) ^ (n - Module.finrank (ZMod 2) SX) *
      binWeightEnum SZ (cssT z) ≤ binWeightEnum (bitDual SZ ⊓ V) z := by linarith
  exact hstep'.trans hL_ge

/-- **Theorem 4(2) (`thm:css-gf` Part 2), Full CSS Pivot-Fourier Product Bound (`eq:css-full-pivot`):**
for any binary `[[n, k]]` CSS code `(S_X, S_Z)` with `r_X + r_Z = n - k`, `k ≤ n`, and `z ∈ (0, 1]`,
`L_X(z) L_Z(z) ≥ 2^{k-n} (1 + z)^{n + k} W_{S_X}(t_bin) W_{S_Z}(t_bin)`. -/
theorem css_full_pivot_fourier {n k : ℕ} (SX SZ : BitSubspace n) (hcss : SX ≤ bitDual SZ)
    (hsum : Module.finrank (ZMod 2) SX + Module.finrank (ZMod 2) SZ = n - k) (hk : k ≤ n)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n + k) *
        (binWeightEnum SX (cssT z) * binWeightEnum SZ (cssT z)) ≤
      cssCosetGF SX SZ z * cssCosetGF SZ SX z := by
  have hcss' : SZ ≤ bitDual SX := by
    have h := (dotForm n).orthogonal_le hcss
    change bitDual (bitDual SZ) ≤ bitDual SX at h
    rwa [bitDual_bitDual] at h
  have hX := css_indiv_pivot_fourier SX SZ hcss hz0 hz1
  have hZ := css_indiv_pivot_fourier SZ SX hcss' hz0 hz1
  have ht0 : 0 ≤ cssT z := div_nonneg (by linarith) (by linarith)
  have hnnX : 0 ≤ ((2 : ℝ) ^ Module.finrank (ZMod 2) SZ)⁻¹ *
      (1 + z) ^ (n - Module.finrank (ZMod 2) SX) * binWeightEnum SZ (cssT z) := by
    have := binWeightEnum_ge_one SZ ht0; positivity
  have hnnZ : 0 ≤ ((2 : ℝ) ^ Module.finrank (ZMod 2) SX)⁻¹ *
      (1 + z) ^ (n - Module.finrank (ZMod 2) SZ) * binWeightEnum SX (cssT z) := by
    have := binWeightEnum_ge_one SX ht0; positivity
  have hmul := mul_le_mul hX hZ hnnZ (hnnX.trans hX)
  have hleX : Module.finrank (ZMod 2) SX ≤ n := by omega
  have hleZ : Module.finrank (ZMod 2) SZ ≤ n := by omega
  have hexp : (n - Module.finrank (ZMod 2) SX) + (n - Module.finrank (ZMod 2) SZ) = n + k := by omega
  have heq : (((2 : ℝ) ^ Module.finrank (ZMod 2) SZ)⁻¹ * (1 + z) ^ (n - Module.finrank (ZMod 2) SX) *
        binWeightEnum SZ (cssT z)) *
      (((2 : ℝ) ^ Module.finrank (ZMod 2) SX)⁻¹ * (1 + z) ^ (n - Module.finrank (ZMod 2) SZ) *
        binWeightEnum SX (cssT z)) =
      ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n + k) *
        (binWeightEnum SX (cssT z) * binWeightEnum SZ (cssT z)) := by
    rw [← hsum, pow_add, mul_inv, ← hexp, pow_add]; ring
  linarith

/-- Disjoint single-qubit CSS stabilizer subspace spanned by coordinates in `I ⊆ Fin n`. -/
def coordSubspace {n : ℕ} (I : Finset (Fin n)) : BitSubspace n where
  carrier := {x | ∀ j, j ∉ I → x j = 0}
  add_mem' {x y} hx hy j hj := by simp [hx j hj, hy j hj]
  zero_mem' j _ := rfl
  smul_mem' c {x} hx j hj := by simp [hx j hj]

/-- **Theorem 4(2) Exact Equality Case:**
on disjoint single-qubit CSS stabilizers `S_X = coordSubspace IX`, `S_Z = coordSubspace IZ`
(`Disjoint IX IZ`, `r_X = |IX|`, `r_Z = |IZ|`, `r_X + r_Z = n - k`),
both sides of the individual and product Full CSS Pivot-Fourier bounds equal `(1 + z)^k` and `(1 + z)^{2k}`. -/
theorem css_disjoint_single_qubit_eq {n k : ℕ} (IX IZ : Finset (Fin n)) (hdisj : Disjoint IX IZ)
    (hsum : IX.card + IZ.card = n - k) (hk : k ≤ n) {z : ℝ} (hz0 : 0 < z) :
    cssCosetGF (coordSubspace IX) (coordSubspace IZ) z = (1 + z) ^ k ∧
    ((2 : ℝ) ^ IZ.card)⁻¹ * (1 + z) ^ (n - IX.card) * binWeightEnum (coordSubspace IZ) (cssT z) =
      (1 + z) ^ k := by
  classical
  set SX := coordSubspace IX
  set SZ := coordSubspace IZ
  -- Compute `W_{SZ}(t_bin) = (1 + t_bin)^{|IZ|} = (2 / (1 + z))^{|IZ|}`:
  have hWSZ : binWeightEnum SZ (cssT z) = (2 / (1 + z)) ^ IZ.card := by
    unfold binWeightEnum
    have h1 : ∑ x : SZ, (cssT z) ^ bitWeight x.1 =
        ∑ x : BitVector n, ∏ j : Fin n, (if j ∈ IZ then (cssT z) ^ bitWt1 (x j) else if x j = 0 then 1 else 0) := by
      have hfilt : ∑ x : SZ, (cssT z) ^ bitWeight x.1 =
          ∑ x ∈ Finset.univ.filter (fun x : BitVector n => x ∈ SZ), (cssT z) ^ bitWeight x :=
        Finset.sum_bij (fun x _ => x.1) (fun x _ => by simp [x.2])
          (fun a b _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ SZ
      · rw [if_pos hx]
        have hprod : ∏ j : Fin n, (if j ∈ IZ then (cssT z) ^ bitWt1 (x j) else if x j = 0 then 1 else 0) =
            ∏ j : Fin n, (cssT z) ^ bitWt1 (x j) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : j ∈ IZ
          · simp [hj]
          · have hx0 : x j = 0 := hx j hj
            simp [hj, hx0, bitWt1]
        rw [hprod, Finset.prod_pow_eq_pow_sum]; rfl
      · rw [if_neg hx]
        have hex : ∃ j, j ∉ IZ ∧ x j ≠ 0 := by
          by_contra hall; push_neg at hall; exact hx hall
        obtain ⟨j0, hj0, hxj0⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0, hxj0])
    rw [h1]
    rw [show (∑ x : BitVector n, ∏ j : Fin n, (if j ∈ IZ then (cssT z) ^ bitWt1 (x j) else if x j = 0 then 1 else 0)) =
        ∏ j : Fin n, ∑ b : ZMod 2, (if j ∈ IZ then (cssT z) ^ bitWt1 b else if b = 0 then 1 else 0) from
      (Fintype.prod_sum (fun j b => if j ∈ IZ then (cssT z) ^ bitWt1 b else if b = 0 then 1 else 0)).symm]
    have hterm : ∀ j : Fin n,
        ∑ b : ZMod 2, (if j ∈ IZ then (cssT z) ^ bitWt1 b else if b = 0 then 1 else 0) =
        if j ∈ IZ then 2 / (1 + z) else 1 := by
      intro j
      by_cases hj : j ∈ IZ
      · rw [sum_zmod2]; simp [hj, bitWt1, cssT, zmod2_one_ne_zero]
        have h1z : 1 + z ≠ 0 := by linarith
        field_simp [h1z]; ring
      · rw [sum_zmod2]; simp [hj, zmod2_one_ne_zero]
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1; simp
  -- RHS equals `(1 + z)^k`:
  have hrhs : ((2 : ℝ) ^ IZ.card)⁻¹ * (1 + z) ^ (n - IX.card) * binWeightEnum SZ (cssT z) = (1 + z) ^ k := by
    rw [hWSZ, div_pow]
    have h1z : (1 + z) ≠ 0 := by linarith
    have h2ne : ((2 : ℝ) ^ IZ.card) ≠ 0 := by positivity
    have hexp : n - IX.card = k + IZ.card := by omega
    rw [hexp, pow_add]
    field_simp [h1z, h2ne]
  -- Compute `L_X(z) = (1 + z)^k` directly using the free coordinates `K = univ \ (IX ∪ IZ)`:
  set Kset := Finset.univ \ (IX ∪ IZ)
  have hKcard : Kset.card = k := by
    have hu : (IX ∪ IZ).card = IX.card + IZ.card := Finset.card_union_of_disjoint hdisj
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hu]; omega
  have hdualZ : bitDual SZ = coordSubspace (Finset.univ \ IZ) := by
    ext x
    simp only [mem_bitDual_iff, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_setOf_eq, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    constructor
    · intro hx j hj
      have hej : Pi.single j (1 : ZMod 2) ∈ SZ := fun i hi => by
        by_cases hij : i = j
        · subst hij; exact absurd hj hi
        · exact Pi.single_eq_of_ne hij _
      have hdot := hx (Pi.single j 1) hej
      simpa using hdot
    · intro hx u hu
      unfold dotProduct
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ IZ
      · rw [hx j hj, mul_zero]
      · rw [hu j hj, zero_mul]
  have hLX : cssCosetGF SX SZ z = (1 + z) ^ k := by
    have hKsub : coordSubspace Kset ≤ bitDual SZ := by
      rw [hdualZ]
      intro x hx j hj
      apply hx j
      simp only [Kset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
      intro ⟨_, hjZ⟩
      exact hjZ (by simpa using hj)
    let toCoset : coordSubspace Kset → CssCoset SX SZ :=
      fun y => Submodule.Quotient.mk ⟨y.1, hKsub y.2⟩
    have hbij : Function.Bijective toCoset := by
      constructor
      · intro y₁ y₂ h
        have hsub : (⟨y₁.1, hKsub y₁.2⟩ - ⟨y₂.1, hKsub y₂.2⟩ : bitDual SZ) ∈ cssInDual SX SZ :=
          (Submodule.Quotient.mk_eq_zero (cssInDual SX SZ)).mp (by
            change Submodule.mkQ (cssInDual SX SZ) (⟨y₁.1, hKsub y₁.2⟩ - ⟨y₂.1, hKsub y₂.2⟩) = 0
            rw [map_sub]; exact sub_eq_zero.mpr h)
        apply Subtype.ext; ext j
        by_cases hjK : j ∈ Kset
        · have hjX : j ∉ IX := by
            intro hX; exact (Finset.mem_sdiff.mp hjK).2 (Finset.mem_union_left _ hX)
          exact sub_eq_zero.mp (hsub j hjX)
        · rw [y₁.2 j hjK, y₂.2 j hjK]
      · intro C
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ C
        let y : BitVector n := fun j => if j ∈ Kset then x.1 j else 0
        have hyK : y ∈ coordSubspace Kset := fun j hj => if_neg hj
        refine ⟨⟨y, hyK⟩, ?_⟩
        symm
        rw [Submodule.Quotient.eq]
        change x.1 - y ∈ SX
        intro j hjX
        simp only [Pi.sub_apply, y]
        by_cases hjZ : j ∈ IZ
        · have hx0 : x.1 j = 0 := by
            have hx' : x.1 ∈ coordSubspace (Finset.univ \ IZ) := hdualZ ▸ x.2
            exact hx' j (by simp [hjZ])
          have hjK : j ∉ Kset := by simp [Kset, hjZ]
          simp [hx0, hjK]
        · have hjK : j ∈ Kset := by simp [Kset, hjX, hjZ]
          simp [hjK]
    have hwt_eq : ∀ y : coordSubspace Kset, cssCosetWeight SX SZ (toCoset y) = bitWeight y.1 := by
      intro y
      apply le_antisymm (cssCosetWeight_le SX SZ ⟨y.1, hKsub y.2⟩)
      apply Finset.le_inf'
      intro x hx
      have hmk : Submodule.Quotient.mk x = toCoset y := (Finset.mem_filter.mp hx).2
      have hsub : (x - ⟨y.1, hKsub y.2⟩ : bitDual SZ) ∈ cssInDual SX SZ :=
        (Submodule.Quotient.mk_eq_zero (cssInDual SX SZ)).mp (by
          change Submodule.mkQ (cssInDual SX SZ) (x - ⟨y.1, hKsub y.2⟩) = 0
          rw [map_sub]; exact sub_eq_zero.mpr hmk)
      unfold bitWeight
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hjK : j ∈ Kset
      · have hjX : j ∉ IX := fun hX => (Finset.mem_sdiff.mp hjK).2 (Finset.mem_union_left _ hX)
        have heq : x.1 j = y.1 j := sub_eq_zero.mp (hsub j hjX)
        rw [heq]
      · rw [y.2 j hjK, bitWt1]; simp
    unfold cssCosetGF
    rw [← Equiv.sum_comp (Equiv.ofBijective toCoset hbij)]
    simp only [Equiv.ofBijective_apply, hwt_eq]
    have hsumK : ∑ y : coordSubspace Kset, z ^ bitWeight y.1 = (1 + z) ^ Kset.card := by
      have h1 : ∑ y : coordSubspace Kset, z ^ bitWeight y.1 =
          ∑ x : BitVector n, ∏ j : Fin n, (if j ∈ Kset then z ^ bitWt1 (x j) else if x j = 0 then 1 else 0) := by
        have hfilt : ∑ y : coordSubspace Kset, z ^ bitWeight y.1 =
            ∑ x ∈ Finset.univ.filter (fun x : BitVector n => x ∈ coordSubspace Kset), z ^ bitWeight x :=
          Finset.sum_bij (fun y _ => y.1) (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
            (fun a _ b _ h => Subtype.ext h)
            (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ coordSubspace Kset
        · rw [if_pos hx]
          have hprod : ∏ j : Fin n, (if j ∈ Kset then z ^ bitWt1 (x j) else if x j = 0 then 1 else 0) =
              ∏ j : Fin n, z ^ bitWt1 (x j) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hj : j ∈ Kset
            · simp [hj]
            · simp [hj, hx j hj, bitWt1]
          rw [hprod, Finset.prod_pow_eq_pow_sum]; rfl
        · rw [if_neg hx]
          have hex : ∃ j, j ∉ Kset ∧ x j ≠ 0 := by by_contra hall; push_neg at hall; exact hx hall
          obtain ⟨j0, hj0, hxj0⟩ := hex
          symm; exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0, hxj0])
      rw [h1]
      rw [show (∑ x : BitVector n, ∏ j : Fin n, (if j ∈ Kset then z ^ bitWt1 (x j) else if x j = 0 then 1 else 0)) =
          ∏ j : Fin n, ∑ b : ZMod 2, (if j ∈ Kset then z ^ bitWt1 b else if b = 0 then 1 else 0) from
        (Fintype.prod_sum (fun j b => if j ∈ Kset then z ^ bitWt1 b else if b = 0 then 1 else 0)).symm]
      have hterm : ∀ j : Fin n,
          ∑ b : ZMod 2, (if j ∈ Kset then z ^ bitWt1 b else if b = 0 then 1 else 0) =
          if j ∈ Kset then 1 + z else 1 := by
        intro j; by_cases hj : j ∈ Kset <;> rw [sum_zmod2] <;> simp [hj, bitWt1, zmod2_one_ne_zero]
      simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1; simp
    rw [hsumK, hKcard]
  exact ⟨hLX, hrhs⟩

end InfoTheory.PaperProofs.CssStabilizerGvBarriers
