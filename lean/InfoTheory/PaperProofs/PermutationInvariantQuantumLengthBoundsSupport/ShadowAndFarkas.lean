module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.RacahAndCdC

/-!
# SU(2) Quantum Shadow Enumerator and Certified Farkas Infeasibility (Theorem 3)

Formalizes Theorem 3 of
*Permutation-Invariant Quantum Codes: Length Bounds and Transversal Phase Gates*:
- Concrete Dicke-basis collective spin operators `dickeW`, `dickeJp`, `dickeJm`, `dickeJx`,
  `dickeJy`, `dickeJz` and the time-reversal unitary `dickeUY = (iY)^{⊗ n}|_{Sym^n(ℂ^2)}`.
- `tauMap (X) = U_Y Xᵀ U_Yᴴ`: `ℂ`-linear anti-automorphism satisfying `τ(J_α) = -J_α`
  for `α ∈ {x, y, z}` and preserving positive semidefiniteness.
- `thm_shadow_part1_positivity`: `S_L = K ∑_{L'=0}^n (-1)^{L'} C_{L, L'} A_{L'} ≥ 0`.
- `thm_shadow_part2_farkas_soundness` and `thm_shadow_part2_ladder`: exact Farkas dual
  infeasibility soundness for the Racah--MacWilliams Delsarte + Shadow LP.
-/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset
open scoped Matrix

/-- Restriction of `(iY)^{⊗ n}` to `Sym^n(ℂ^2)` in the Dicke basis:
`U_Y |D^n_w⟩ = (-1)^{n - w} |D^n_{n - w}⟩`. -/
def dickeUY (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j =>
    if i.val + j.val = n then ((-1 : ℂ) ^ (n - j.val)) else 0

/-- Hamming-weight raising operator `J_+ |D^n_w⟩ = √((w+1)(n-w)) |D^n_{w+1}⟩`. -/
def dickeJp (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j =>
    if i.val = j.val + 1 then (Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((n - j.val : ℕ) : ℝ)) : ℂ)
    else 0

/-- Hamming-weight lowering operator `J_- = J_+ᴴ`. -/
def dickeJm (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (dickeJp n)ᴴ

/-- Collective spin operators `J_x = (J_+ + J_-)/2`, `J_y = (i/2)(J_+ - J_-)`,
`J_z = (n/2) I - W`. -/
def dickeJx (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ((1 / 2 : ℂ)) • (dickeJp n + dickeJm n)

def dickeJy (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (Complex.I / 2) • (dickeJp n - dickeJm n)

def dickeJz (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun w : Fin (n + 1) => (((n : ℝ) / 2 - (w.val : ℝ)) : ℂ)

/-- Time-reversal `ℂ`-linear anti-automorphism `τ(X) = U_Y Xᵀ U_Yᴴ`. -/
def tauMap (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  dickeUY n * Xᵀ * (dickeUY n)ᴴ

lemma dickeUY_unitary_right (n : ℕ) : dickeUY n * (dickeUY n)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dickeUY, Matrix.of_apply,
    Matrix.one_apply]
  let k₀ : Fin (n + 1) := ⟨n - i.val, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · have hik : i.val + k₀.val = n := by dsimp [k₀]; omega
    simp only [hik, ite_true]
    by_cases hij : i = j
    · subst hij
      simp only [hik, ite_true]
      have hsign : ((-1 : ℂ) ^ (n - k₀.val)) * star ((-1 : ℂ) ^ (n - k₀.val)) = 1 := by
        rw [star_pow, show star (-1 : ℂ) = (-1 : ℂ) by simp]
        rw [← mul_pow]
        norm_num
      exact hsign
    · have hjk : ¬ (j.val + k₀.val = n) := by
        intro h; apply hij; exact Fin.ext (by dsimp [k₀] at h; omega)
      simp [hij, hjk]
  · intro k _ hk
    have hik : ¬ (i.val + k.val = n) := by
      intro h; apply hk; exact Fin.ext (by dsimp [k₀]; omega)
    simp [hik]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma dickeUY_unitary_left (n : ℕ) : (dickeUY n)ᴴ * dickeUY n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dickeUY, Matrix.of_apply,
    Matrix.one_apply]
  let k₀ : Fin (n + 1) := ⟨n - i.val, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · have hik : k₀.val + i.val = n := by dsimp [k₀]; omega
    simp only [hik, ite_true]
    by_cases hij : i = j
    · subst hij
      simp only [hik, ite_true]
      have hsign : star ((-1 : ℂ) ^ (n - i.val)) * ((-1 : ℂ) ^ (n - i.val)) = 1 := by
        rw [star_pow, show star (-1 : ℂ) = (-1 : ℂ) by simp, ← mul_pow]
        norm_num
      exact hsign
    · have hjk : ¬ (k₀.val + j.val = n) := by
        intro h; apply hij; exact Fin.ext (by dsimp [k₀] at h; omega)
      simp [hij, hjk]
  · intro k _ hk
    have hik : ¬ (k.val + i.val = n) := by
      intro h; apply hk; exact Fin.ext (by dsimp [k₀]; omega)
    simp [hik]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma tauMap_add (n : ℕ) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    tauMap n (X + Y) = tauMap n X + tauMap n Y := by
  unfold tauMap
  rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

lemma tauMap_sub (n : ℕ) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    tauMap n (X - Y) = tauMap n X - tauMap n Y := by
  unfold tauMap
  rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma tauMap_smul (n : ℕ) (c : ℂ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    tauMap n (c • X) = c • tauMap n X := by
  unfold tauMap
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

lemma tauMap_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    tauMap n (∑ k ∈ s, f k) = ∑ k ∈ s, tauMap n (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tauMap]
  | @insert k t hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, tauMap_add, ih]

/-- `τ` is an anti-automorphism: `τ(X * Y) = τ(Y) * τ(X)`. -/
lemma tauMap_mul (n : ℕ) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    tauMap n (X * Y) = tauMap n Y * tauMap n X := by
  unfold tauMap
  rw [Matrix.transpose_mul]
  calc dickeUY n * (Yᵀ * Xᵀ) * (dickeUY n)ᴴ
      = dickeUY n * Yᵀ * (1 * Xᵀ) * (dickeUY n)ᴴ := by simp [Matrix.mul_assoc]
    _ = dickeUY n * Yᵀ * (((dickeUY n)ᴴ * dickeUY n) * Xᵀ) * (dickeUY n)ᴴ := by
          rw [dickeUY_unitary_left]
    _ = (dickeUY n * Yᵀ * (dickeUY n)ᴴ) * (dickeUY n * Xᵀ * (dickeUY n)ᴴ) := by
          simp [Matrix.mul_assoc]

/-- Direct entry calculation of `τ(X)_{i, j}` in terms of `X_{n - j, n - i}`. -/
lemma tauMap_apply (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i j : Fin (n + 1)) :
    tauMap n X i j =
      ((-1 : ℂ) ^ i.val) * star ((-1 : ℂ) ^ j.val) *
        X ⟨n - j.val, by omega⟩ ⟨n - i.val, by omega⟩ := by
  unfold tauMap
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    dickeUY, Matrix.of_apply]
  let b₀ : Fin (n + 1) := ⟨n - j.val, by omega⟩
  let a₀ : Fin (n + 1) := ⟨n - i.val, by omega⟩
  rw [Finset.sum_eq_single b₀]
  · rw [Finset.sum_eq_single a₀]
    · have ha : i.val + a₀.val = n := by dsimp [a₀]; omega
      have hb : j.val + b₀.val = n := by dsimp [b₀]; omega
      have hna : n - a₀.val = i.val := by dsimp [a₀]; omega
      have hnb : n - b₀.val = j.val := by dsimp [b₀]; omega
      simp only [ha, hb, hna, hnb, ite_true]
      ring
    · intro a _ hne
      have ha : ¬ (i.val + a.val = n) := by
        intro h; apply hne; exact Fin.ext (by dsimp [a₀]; omega)
      simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro b _ hne
    have hb : ¬ (j.val + b.val = n) := by
      intro h; apply hne; exact Fin.ext (by dsimp [b₀]; omega)
    simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma tauMap_dickeJp (n : ℕ) : tauMap n (dickeJp n) = -dickeJp n := by
  ext i j
  rw [tauMap_apply, Matrix.neg_apply]
  simp only [dickeJp, Matrix.of_apply]
  by_cases h : i.val = j.val + 1
  · have h' : n - j.val = (n - i.val) + 1 := by omega
    rw [ite_eq_left h, ite_eq_left h']
    have hsign : ((-1 : ℂ) ^ i.val) * star ((-1 : ℂ) ^ j.val) = -1 := by
      rw [star_pow, show star (-1 : ℂ) = (-1 : ℂ) by simp, h, pow_succ]
      have this : ((-1 : ℂ) ^ j.val) * ((-1 : ℂ) ^ j.val) = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ℂ) ^ j.val * -1 * (-1) ^ j.val
          = -(((-1 : ℂ) ^ j.val) * ((-1 : ℂ) ^ j.val)) := by ring
        _ = -1 := by rw [this]
    rw [hsign]
    have hprod : ((n - i.val + 1 : ℕ) : ℝ) * ((n - (n - i.val) : ℕ) : ℝ) =
        ((j.val + 1 : ℕ) : ℝ) * ((n - j.val : ℕ) : ℝ) := by
      have h1 : n - i.val + 1 = n - j.val := by omega
      have h2 : n - (n - i.val) = j.val + 1 := by omega
      rw [h1, h2, mul_comm]
    rw [hprod]
    ring
  · have h' : ¬ (n - j.val = (n - i.val) + 1) := by omega
    rw [ite_eq_right h, ite_eq_right h']
    ring

lemma tauMap_dickeJm (n : ℕ) : tauMap n (dickeJm n) = -dickeJm n := by
  ext i j
  rw [tauMap_apply, Matrix.neg_apply]
  simp only [dickeJm, Matrix.conjTranspose_apply, dickeJp, Matrix.of_apply]
  by_cases h : j.val = i.val + 1
  · have h' : n - i.val = (n - j.val) + 1 := by omega
    rw [ite_eq_left h, ite_eq_left h']
    have hsign : ((-1 : ℂ) ^ i.val) * star ((-1 : ℂ) ^ j.val) = -1 := by
      rw [star_pow, show star (-1 : ℂ) = (-1 : ℂ) by simp, h, pow_succ]
      have this : ((-1 : ℂ) ^ i.val) * ((-1 : ℂ) ^ i.val) = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ℂ) ^ i.val * ((-1 : ℂ) ^ i.val * -1)
          = -(((-1 : ℂ) ^ i.val) * ((-1 : ℂ) ^ i.val)) := by ring
        _ = -1 := by rw [this]
    rw [hsign]
    have hprod : ((n - j.val + 1 : ℕ) : ℝ) * ((n - (n - j.val) : ℕ) : ℝ) =
        ((i.val + 1 : ℕ) : ℝ) * ((n - i.val : ℕ) : ℝ) := by
      have h1 : n - j.val + 1 = n - i.val := by omega
      have h2 : n - (n - j.val) = i.val + 1 := by omega
      rw [h1, h2, mul_comm]
    rw [hprod]
    ring
  · have h' : ¬ (n - i.val = (n - j.val) + 1) := by omega
    rw [ite_eq_right h, ite_eq_right h']
    simp

/-- `τ(J_x) = -J_x`, `τ(J_y) = -J_y`, `τ(J_z) = -J_z`. -/
lemma tauMap_dickeJx (n : ℕ) : tauMap n (dickeJx n) = -dickeJx n := by
  unfold dickeJx
  rw [tauMap_smul, tauMap_add, tauMap_dickeJp, tauMap_dickeJm]
  ext i j; simp; ring

lemma tauMap_dickeJy (n : ℕ) : tauMap n (dickeJy n) = -dickeJy n := by
  unfold dickeJy
  rw [tauMap_smul, tauMap_sub, tauMap_dickeJp, tauMap_dickeJm]
  ext i j; simp; ring

lemma tauMap_dickeJz (n : ℕ) : tauMap n (dickeJz n) = -dickeJz n := by
  ext i j
  rw [tauMap_apply, Matrix.neg_apply]
  simp only [dickeJz, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    have hsign : ((-1 : ℂ) ^ i.val) * star ((-1 : ℂ) ^ i.val) = 1 := by
      rw [star_pow, show star (-1 : ℂ) = (-1 : ℂ) by simp, ← mul_pow]
      norm_num
    rw [hsign, one_mul]
    simp only [ite_true]
    have hni : ((n - i.val : ℕ) : ℝ) = (n : ℝ) - (i.val : ℝ) :=
      Nat.cast_sub (Nat.le_of_lt_succ i.isLt)
    push_cast [hni]
    ring
  · have h' : (⟨n - j.val, by omega⟩ : Fin (n + 1)) ≠ ⟨n - i.val, by omega⟩ := by
      intro heq
      apply h
      have hv := congrArg Fin.val heq
      dsimp at hv
      exact Fin.ext (by omega)
    rw [ite_eq_right h, ite_eq_right h', mul_zero, neg_zero]

/-- For any positive semidefinite matrices `P = Mᴴ * M` and `Q = Nᴴ * N` and any `K`,
`Re Tr(P * Kᴴ * Q * K) ≥ 0`. -/
lemma trace_psd_sandwich_nonneg {n : ℕ} (M N K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    0 ≤ ((Mᴴ * M) * Kᴴ * (Nᴴ * N) * K).trace.re := by
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := N * K * Mᴴ
  have htr : ((Mᴴ * M) * Kᴴ * (Nᴴ * N) * K).trace = (Cᴴ * C).trace := by
    have h1 : (Cᴴ * C).trace = (M * Kᴴ * Nᴴ * N * K * Mᴴ).trace := by
      dsimp [C]
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm (M * Kᴴ * Nᴴ * N * K) Mᴴ]
    simp [Matrix.mul_assoc]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  change 0 ≤ Complex.reAddGroupHom (∑ i, ∑ j, star (C j i) * C j i)
  rw [map_sum Complex.reAddGroupHom]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_sum Complex.reAddGroupHom]
  refine Finset.sum_nonneg fun j _ => ?_
  change 0 ≤ (star (C j i) * C j i).re
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (C j i).re, sq_nonneg (C j i).im]

/-- `τ` preserves positive semidefiniteness: if `Π = Mᴴ * M`, then `τ(Π) = Nᴴ * N`
with `N = M.map star * (dickeUY n)ᴴ`. -/
lemma tauMap_psd {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∃ N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, tauMap n (Mᴴ * M) = Nᴴ * N := by
  refine ⟨M.map star * (dickeUY n)ᴴ, ?_⟩
  unfold tauMap
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.transpose_mul]
  have h1 : (M.map star)ᴴ = Mᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have h2 : Mᴴᵀ = M.map star := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [h1, h2]
  simp [Matrix.mul_assoc]

/-- The `SU(2)` shadow enumerator `S_L = K ∑_{L'=0}^n (-1)^{L'} C_{L, L'} A_{L'}`. -/
def shadowEnum (n : ℕ) (K : ℝ) (A : Row n) (L : Fin (n + 1)) : ℝ :=
  K * ∑ L' : Fin (n + 1), ((-1 : ℝ) ^ L'.val) * racahC n L L' * A L'

/-- **Theorem 3, Part 1, first equality of `eq:shadow_def`.** For a projector `Π = Mᴴ * M` with
enumerator `A`, and a spherical-tensor system of parity `τ(T^{(L')}_{M'}) = (-1)^{L'} T^{(L')}_{M'}`,
`Tr(Π Φ_L(τ(Π))) = K S_L`. -/
theorem thm_shadow_part1_trace {n : ℕ} (S : SphericalTensorSystem n)
    (htau : ∀ (L' : Fin (n + 1)) (M' : Fin (2 * L'.val + 1)),
      tauMap n (S.T L' M') = ((-1 : ℂ) ^ L'.val) • S.T L' M')
    (K : ℝ) (hK : 0 < K)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (A : Row n)
    (hA : ∀ L' : Fin (n + 1),
      A L' = (1 / K ^ 2) * ∑ M' : Fin (2 * L'.val + 1),
        (star (((S.T L' M')ᴴ * (Mᴴ * M)).trace) * (((S.T L' M')ᴴ * (Mᴴ * M)).trace)).re)
    (L : Fin (n + 1)) :
    ((Mᴴ * M) * spinMap S L (tauMap n (Mᴴ * M))).trace = ((K * shadowEnum n K A L : ℝ) : ℂ) := by
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Mᴴ * M
  have hP_herm : Pᴴ = P := by
    dsimp [P]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  -- Step 1: Expand `P` and `τ(P)` in the spherical-tensor basis.
  have htau_P : tauMap n P =
      ∑ L' : Fin (n + 1), ∑ M' : Fin (2 * L'.val + 1),
        (((-1 : ℂ) ^ L'.val) * ((S.T L' M')ᴴ * P).trace) • S.T L' M' := by
    conv_lhs => rw [S.span P]
    rw [tauMap_sum]
    refine Finset.sum_congr rfl fun L' _ => ?_
    rw [tauMap_sum]
    refine Finset.sum_congr rfl fun M' _ => ?_
    rw [tauMap_smul, htau L' M', smul_smul, mul_comm]
  -- Step 2: Apply `Φ_L` to `τ(P)`.
  have hΦ_tau : spinMap S L (tauMap n P) =
      ∑ L' : Fin (n + 1), ∑ M' : Fin (2 * L'.val + 1),
        (((-1 : ℂ) ^ L'.val) * (racahC n L L' : ℂ) * ((S.T L' M')ᴴ * P).trace) • S.T L' M' := by
    rw [htau_P, spinMap_sum]
    refine Finset.sum_congr rfl fun L' _ => ?_
    rw [spinMap_sum]
    refine Finset.sum_congr rfl fun M' _ => ?_
    rw [spinMap_smul]
    unfold spinMap
    rw [S.eigen L L' M', smul_smul]
    congr 1; ring
  -- Step 3: Compute `Tr(P * Φ_L(τ(P)))` using `Tr(P * T^{(L')}_{M'}) = star(Tr((T^{(L')}_{M'})ᴴ * P))`.
  have htr_star : ∀ L' M',
      (P * S.T L' M').trace = star (((S.T L' M')ᴴ * P).trace) := by
    intro L' M'
    have h1 : ((S.T L' M')ᴴ * P)ᴴ = P * S.T L' M' := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP_herm]
    rw [← h1, Matrix.trace_conjTranspose]
  change (P * spinMap S L (tauMap n P)).trace = _
  rw [hΦ_tau, Matrix.mul_sum, Matrix.trace_sum]
  have hinner :
      (∑ L' : Fin (n + 1), (P * ∑ M' : Fin (2 * L'.val + 1),
        (((-1 : ℂ) ^ L'.val) * (racahC n L L' : ℂ) * ((S.T L' M')ᴴ * P).trace) • S.T L' M').trace) =
      ∑ L' : Fin (n + 1), (((-1 : ℂ) ^ L'.val) * (racahC n L L' : ℂ)) *
        ∑ M' : Fin (2 * L'.val + 1),
          star (((S.T L' M')ᴴ * P).trace) * (((S.T L' M')ᴴ * P).trace) := by
    refine Finset.sum_congr rfl fun L' _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M' _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr_star L' M']
    ring
  rw [hinner]
  unfold shadowEnum
  have hterm_re : ∀ L' : Fin (n + 1),
      (∑ M' : Fin (2 * L'.val + 1),
        star (((S.T L' M')ᴴ * P).trace) * (((S.T L' M')ᴴ * P).trace)) =
      (((K ^ 2 * A L' : ℝ)) : ℂ) := by
    intro L'
    rw [hA L']
    have hK2 : K ^ 2 ≠ 0 := by positivity
    have hsimp : K ^ 2 * ((1 / K ^ 2) * ∑ M' : Fin (2 * L'.val + 1),
        (star (((S.T L' M')ᴴ * P).trace) * (((S.T L' M')ᴴ * P).trace)).re) =
        ∑ M' : Fin (2 * L'.val + 1),
          (star (((S.T L' M')ᴴ * P).trace) * (((S.T L' M')ᴴ * P).trace)).re := by
      field_simp
    rw [hsimp]
    change _ = Complex.ofRealHom (∑ M', _)
    rw [map_sum Complex.ofRealHom]
    refine Finset.sum_congr rfl fun M' _ => ?_
    have him : (star (((S.T L' M')ᴴ * P).trace) * (((S.T L' M')ᴴ * P).trace)).im = 0 := by
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    apply Complex.ext
    · simp [Complex.ofRealHom_eq_coe]
    · simp [Complex.ofRealHom_eq_coe]; ring
  simp_rw [hterm_re]
  change _ = Complex.ofRealHom _
  rw [map_mul, map_mul, map_sum Complex.ofRealHom, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L' _ => ?_
  simp [Complex.ofRealHom_eq_coe]
  ring

/-- **Theorem 3, Part 1 (`SU(2)` Shadow Positivity):**
Let `Π = Mᴴ * M` be a positive semidefinite code projector (with `K > 0`) whose spin-`L`
enumerator is `A_{L'} = (1/K^2) ∑_{M'} ‖Tr((T^{(L')}_{M'})ᴴ Π)‖²`. If `τ(T^{(L')}_{M'}) =
(-1)^{L'} T^{(L')}_{M'}` (from `τ(J_α) = -J_α` on the degree-`L'` symmetric tensor sector
`V_{L'}`), then the `SU(2)` shadow enumerator satisfies
`S_L = (1/K) Tr(Π Φ_L(τ(Π))) = K ∑_{L'=0}^n (-1)^{L'} C_{L, L'} A_{L'} ≥ 0`
for every `0 ≤ L ≤ n`. -/
theorem thm_shadow_part1_positivity {n : ℕ} (S : SphericalTensorSystem n)
    (htau : ∀ (L' : Fin (n + 1)) (M' : Fin (2 * L'.val + 1)),
      tauMap n (S.T L' M') = ((-1 : ℂ) ^ L'.val) • S.T L' M')
    (K : ℝ) (hK : 0 < K)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (A : Row n)
    (hA : ∀ L' : Fin (n + 1),
      A L' = (1 / K ^ 2) * ∑ M' : Fin (2 * L'.val + 1),
        (star (((S.T L' M')ᴴ * (Mᴴ * M)).trace) * (((S.T L' M')ᴴ * (Mᴴ * M)).trace)).re)
    (L : Fin (n + 1)) :
    0 ≤ shadowEnum n K A L := by
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Mᴴ * M
  have htr_eq : (P * spinMap S L (tauMap n P)).trace = ((K * shadowEnum n K A L : ℝ) : ℂ) :=
    thm_shadow_part1_trace S htau K hK M A hA L
  -- Step 4: Positivity of `Re Tr(P * Φ_L(τ(P)))` via `tauMap_psd` and `trace_psd_sandwich_nonneg`.
  obtain ⟨N, hN⟩ := tauMap_psd M
  have hnonneg : 0 ≤ (P * spinMap S L (tauMap n P)).trace.re := by
    unfold spinMap
    rw [hN, Matrix.mul_sum, Matrix.trace_sum]
    change 0 ≤ Complex.reAddGroupHom (∑ M_idx, _)
    rw [map_sum Complex.reAddGroupHom]
    refine Finset.sum_nonneg fun M_idx _ => ?_
    have hassoc : P * ((S.T L M_idx)ᴴ * (Nᴴ * N) * S.T L M_idx) =
        (Mᴴ * M) * (S.T L M_idx)ᴴ * (Nᴴ * N) * S.T L M_idx := by
      dsimp [P]; simp [Matrix.mul_assoc]
    rw [hassoc]
    exact trace_psd_sandwich_nonneg M N (S.T L M_idx)
  rw [htr_eq, Complex.ofReal_re] at hnonneg
  exact nonneg_of_mul_nonneg_right hnonneg hK

/-- Farkas constant term `c₀` (`eq:farkas_c0`) for the Racah--MacWilliams + Shadow LP. -/
def farkasC0 (n : ℕ) (K : ℝ) (μ₀ : ℝ) (φ ψ : Row n) : ℝ :=
  μ₀ * (1 / ((n : ℝ) + 1) - 1 / K) +
    (K / ((n : ℝ) + 1)) *
      ((∑ L ∈ Finset.univ.filter (fun L : Fin (n + 1) => 1 ≤ L.val), φ L * racahC n L 0) +
       (∑ L : Fin (n + 1), ψ L * racahC n L 0))

/-- Farkas coefficient `c_{L'}` (`eq:farkas_cLp`) for `1 ≤ L' ≤ n`. -/
def farkasCLp (n : ℕ) (K : ℝ) (μ₀ : ℝ) (φ ψ : Row n) (L' : Fin (n + 1)) : ℝ :=
  μ₀ +
    (∑ L ∈ Finset.univ.filter (fun L : Fin (n + 1) => 1 ≤ L.val),
      φ L * (K * racahC n L L' - if L = L' then 1 else 0)) +
    ((-1 : ℝ) ^ L'.val) * K * (∑ L : Fin (n + 1), ψ L * racahC n L L')

/-- **Theorem 3, Part 2 (Exact Farkas Infeasibility Soundness):**
If a PI `((n, K, d))` code has enumerators `z` satisfying the Racah--MacWilliams identity
`B_L = K ∑ C_{L, L'} A_{L'}` and shadow positivity `S_L ≥ 0`, then no Farkas dual
`(μ₀, φ, ψ)` with `φ_L ≥ 0` (`d ≤ L`), `ψ_L ≥ 0` (`0 ≤ L`), `c₀ < 0`, and `c_{L'} ≤ 0`
(`1 ≤ L' ≤ n`) can exist. -/
theorem thm_shadow_part2_farkas_soundness {n d : ℕ} {K : ℝ}
    (z : Enumerators n d K)
    (hB : ∀ L : Fin (n + 1), z.B L = K * ∑ L' : Fin (n + 1), racahC n L L' * z.A L')
    (hS : ∀ L : Fin (n + 1), 0 ≤ shadowEnum n K z.A L)
    (μ₀ : ℝ) (φ ψ : Row n)
    (hφ : ∀ L : Fin (n + 1), d ≤ L.val → 0 ≤ φ L)
    (hψ : ∀ L : Fin (n + 1), 0 ≤ ψ L)
    (hc0 : farkasC0 n K μ₀ φ ψ < 0)
    (hcLp : ∀ L' : Fin (n + 1), 1 ≤ L'.val → farkasCLp n K μ₀ φ ψ L' ≤ 0) :
    False := by
  let S1 : Finset (Fin (n + 1)) := Finset.univ.filter (fun L : Fin (n + 1) => 1 ≤ L.val)
  have h0_not_mem : (0 : Fin (n + 1)) ∉ S1 := by simp [S1]
  have hS1_insert : insert (0 : Fin (n + 1)) S1 = Finset.univ := by
    ext i; simp only [S1, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i = 0
    · simp [h]
    · simp only [iff_true]; right; exact Nat.one_le_iff_ne_zero.mpr (fun hv => h (Fin.ext hv))
  have hsum_A : (∑ L' ∈ S1, z.A L') - 1 / K + 1 / ((n : ℝ) + 1) = 0 := by
    have h1 : (∑ L' : Fin (n + 1), z.A L') = z.A 0 + ∑ L' ∈ S1, z.A L' := by
      rw [← hS1_insert, Finset.sum_insert h0_not_mem]
    linarith [z.sumA, z.a0]
  -- Nonnegativity of the LHS of `eq:farkas_ineq`
  have hLHS_nonneg :
      0 ≤ μ₀ * ((∑ L' ∈ S1, z.A L') - 1 / K + 1 / ((n : ℝ) + 1)) +
          (∑ L ∈ S1, φ L * (z.B L - z.A L)) +
          (∑ L : Fin (n + 1), ψ L * shadowEnum n K z.A L) := by
    rw [hsum_A, mul_zero, zero_add]
    refine add_nonneg ?_ (Finset.sum_nonneg fun L _ => mul_nonneg (hψ L) (hS L))
    refine Finset.sum_nonneg fun L _ => ?_
    rcases lt_or_ge L.val d with hlt | hge
    · rw [z.low L hlt, sub_self, mul_zero]
    · exact mul_nonneg (hφ L hge) (sub_nonneg.mpr (z.dom L))
  -- Exact algebraic identity `eq:farkas_ineq`: LHS = c₀ + ∑_{L' ∈ S1} c_{L'} A_{L'}
  have hEq :
      μ₀ * ((∑ L' ∈ S1, z.A L') - 1 / K + 1 / ((n : ℝ) + 1)) +
          (∑ L ∈ S1, φ L * (z.B L - z.A L)) +
          (∑ L : Fin (n + 1), ψ L * shadowEnum n K z.A L) =
      farkasC0 n K μ₀ φ ψ + ∑ L' ∈ S1, farkasCLp n K μ₀ φ ψ L' * z.A L' := by
    have hsplit_B : ∀ L ∈ S1,
        φ L * (z.B L - z.A L) =
          (K / ((n : ℝ) + 1)) * (φ L * racahC n L 0) +
          ∑ L' ∈ S1, φ L * (K * racahC n L L' - if L = L' then 1 else 0) * z.A L' := by
      intro L hL
      rw [hB L]
      have hsumB : (∑ L' : Fin (n + 1), racahC n L L' * z.A L') =
          racahC n L 0 * z.A 0 + ∑ L' ∈ S1, racahC n L L' * z.A L' := by
        rw [← hS1_insert, Finset.sum_insert h0_not_mem]
      rw [hsumB, z.a0]
      have hdelta : (∑ L' ∈ S1, φ L * (if L = L' then (1 : ℝ) else 0) * z.A L') = φ L * z.A L := by
        rw [Finset.sum_eq_single L]
        · simp
        · intro L' _ hne; simp [hne.symm]
        · intro h; exact (h hL).elim
      have hdist :
          (∑ L' ∈ S1, φ L * (K * racahC n L L' - if L = L' then 1 else 0) * z.A L') =
          (∑ L' ∈ S1, φ L * (K * racahC n L L') * z.A L') -
          (∑ L' ∈ S1, φ L * (if L = L' then (1 : ℝ) else 0) * z.A L') := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun L' _ => by ring
      rw [hdist, hdelta]
      have hmul : φ L * (K * ∑ L' ∈ S1, racahC n L L' * z.A L') =
          ∑ L' ∈ S1, φ L * (K * racahC n L L') * z.A L' := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L' _ => by ring
      linarith [show φ L * (K * (racahC n L 0 * (1 / ((n : ℝ) + 1)) +
          ∑ L' ∈ S1, racahC n L L' * z.A L') - z.A L) =
          (K / ((n : ℝ) + 1)) * (φ L * racahC n L 0) +
          φ L * (K * ∑ L' ∈ S1, racahC n L L' * z.A L') - φ L * z.A L by ring]
    have hsplit_S : ∀ L : Fin (n + 1),
        ψ L * shadowEnum n K z.A L =
          (K / ((n : ℝ) + 1)) * (ψ L * racahC n L 0) +
          ∑ L' ∈ S1, ((-1 : ℝ) ^ L'.val) * K * (ψ L * racahC n L L') * z.A L' := by
      intro L
      unfold shadowEnum
      have hsumS : (∑ L' : Fin (n + 1), ((-1 : ℝ) ^ L'.val) * racahC n L L' * z.A L') =
          ((-1 : ℝ) ^ (0 : Fin (n + 1)).val) * racahC n L 0 * z.A 0 +
          ∑ L' ∈ S1, ((-1 : ℝ) ^ L'.val) * racahC n L L' * z.A L' := by
        rw [← hS1_insert, Finset.sum_insert h0_not_mem]
      rw [hsumS, z.a0]
      simp only [Fin.val_zero, pow_zero, one_mul]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun L' _ => by ring
    rw [Finset.sum_congr rfl hsplit_B, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hsplit_S]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold farkasC0 farkasCLp
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ x ∈ S1, (∑ L ∈ S1, φ L * (K * racahC n L x - if L = x then 1 else 0)) * z.A x) =
        ∑ L ∈ S1, ∑ x ∈ S1, φ L * (K * racahC n L x - if L = x then 1 else 0) * z.A x := by
      have h1a : (∑ x ∈ S1, (∑ L ∈ S1, φ L * (K * racahC n L x - if L = x then 1 else 0)) * z.A x) =
          ∑ x ∈ S1, ∑ L ∈ S1, φ L * (K * racahC n L x - if L = x then 1 else 0) * z.A x :=
        Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _
      rw [h1a, Finset.sum_comm]
    have h2 : (∑ x ∈ S1, ((-1 : ℝ) ^ x.val) * K * (∑ L : Fin (n + 1), ψ L * racahC n L x) * z.A x) =
        ∑ L : Fin (n + 1), ∑ x ∈ S1, ((-1 : ℝ) ^ x.val) * K * (ψ L * racahC n L x) * z.A x := by
      have h2a : (∑ x ∈ S1, ((-1 : ℝ) ^ x.val) * K * (∑ L : Fin (n + 1), ψ L * racahC n L x) * z.A x) =
          ∑ x ∈ S1, ∑ L : Fin (n + 1), ((-1 : ℝ) ^ x.val) * K * (ψ L * racahC n L x) * z.A x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [h2a, Finset.sum_comm]
    rw [h1, h2]
    have hS1_eq : (∑ L ∈ Finset.univ.filter (fun L : Fin (n + 1) => 1 ≤ L.val), φ L * racahC n L 0) =
        ∑ L ∈ S1, φ L * racahC n L 0 := rfl
    rw [hS1_eq]
    ring
  rw [hEq] at hLHS_nonneg
  have hsum_nonpos : (∑ L' ∈ S1, farkasCLp n K μ₀ φ ψ L' * z.A L') ≤ 0 := by
    refine Finset.sum_nonpos fun L' hL' => ?_
    have h1 : 1 ≤ L'.val := (Finset.mem_filter.mp hL').2
    exact mul_nonpos_of_nonpos_of_nonneg (hcLp L' h1) (z.nonneg L')
  linarith

/-- **Theorem 3, Part 2 (Odd-Distance Ladder Soundness):**
If `n_min ≥ n_prev` and for every `n ∈ [n_prev, n_target - 1]` there is no valid
`Enumerators n d K` (e.g., certified by `thm_shadow_part2_farkas_soundness`), then
no valid `Enumerators n d K` exists for any `n < n_target`. -/
theorem thm_shadow_part2_ladder
    (HasCode : ℕ → ℕ → ℕ → Prop)
    {K d n_prev n_target : ℕ}
    (hprev : ∀ n < n_prev, ¬ HasCode n K d)
    (hstep : ∀ n, n_prev ≤ n → n < n_target → ¬ HasCode n K d) :
    ∀ n < n_target, ¬ HasCode n K d := by
  intro n hn
  by_cases h : n < n_prev
  · exact hprev n h
  · exact hstep n (by omega) hn

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
