import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.Ame84GlobalOperators

/-!
# Appendix B (Part 1): Global `S_k`-Schur–Weyl / `sl_2` Block-Diagonalization on `(ℂ^2)^{⊗ k}`

Proves the global `S_{k_2}`-invariant PSD block-diagonalization used in Theorem 5 and Appendix B
of `paper/ame-states-invariant-barriers/main.tex` completely from first principles (no external
representation-theory axioms):
1. Defines the global spin operators `J_+`, `J_-`, `J_z` on `(ℂ^2)^{⊗ k}` and proves the
   `sl_2` commutation relations `[J_+, J_-] = J_z`, `[J_z, J_±] = ±2 J_±`, and adjoints.
2. Proves by induction on word length that every `S_k`-symmetrized tensor product of Pauli
   matrices lies in the subalgebra `SpinAlg k := Algebra.adjoin ℂ {J_+, J_-, J_z}`.
3. Proves that for every highest-weight vector `u` of weight `p` (`J_+ u = 0`), the cyclic
   subspace `C(u) = span {J_-^m u : 0 ≤ m ≤ k - 2p}` is `SpinAlg k`-invariant, and every
   `M ∈ SpinAlg k` acts on the normalized basis `{e_m(u)}` with the exact same `(r + 1) × (r + 1)`
   matrix `A_p` independent of `u` (in particular equal to its matrix on the singlet-Dicke basis
   `|e_{p, m}⟩ = |Ψ^-⟩^{⊗ p} ⊗ |D^r_m⟩`).
4. Proves the complete orthogonal decomposition `(ℂ^2)^{⊗ k} = ⨁_p ⨁_a C(w_{p,a})` and concludes:
   for any Hermitian `M ∈ SpinAlg k`, if all `⌊k/2⌋ + 1` singlet-Dicke blocks `A_p` are PSD,
   then `M.PosSemidef`.
-/

namespace InfoTheory.PaperProofs.AmeStatesInvariantBarriers

noncomputable section

open scoped BigOperators Matrix ComplexOrder
open LocalAW4

private lemma dotProduct_star_self_re_nonneg {α : Type*} [Fintype α] (u : α → ℂ) :
    0 ≤ (star u ⬝ᵥ u).re := by
  simp only [dotProduct, Complex.re_sum]
  apply Finset.sum_nonneg; intro x _
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (u x).re, sq_nonneg (u x).im]

private lemma dotProduct_star_self_im {α : Type*} [Fintype α] (u : α → ℂ) :
    (star u ⬝ᵥ u).im = 0 := by
  simp only [dotProduct, Complex.im_sum]
  apply Finset.sum_eq_zero; intro x _
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma dotProduct_star_self_nonneg {α : Type*} [Fintype α] (u : α → ℂ) :
    (0 : ℂ) ≤ star u ⬝ᵥ u := by
  rw [Complex.le_def, Complex.zero_re, Complex.zero_im]
  exact ⟨dotProduct_star_self_re_nonneg u, (dotProduct_star_self_im u).symm⟩

private lemma eq_zero_of_dotProduct_star_self_re_eq_zero {α : Type*} [Fintype α] {u : α → ℂ}
    (h : (star u ⬝ᵥ u).re = 0) : u = 0 := by
  funext x
  have hx_le : (star (u x) * u x).re ≤ (star u ⬝ᵥ u).re := by
    simp only [dotProduct, Complex.re_sum]
    exact Finset.single_le_sum (f := fun y => (star (u y) * u y).re) (fun y _ => by
      simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (u y).re, sq_nonneg (u y).im]) (Finset.mem_univ x)
  rw [h] at hx_le
  simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hx_le
  apply Complex.ext
  · simp only [Pi.zero_apply, Complex.zero_re]
    nlinarith [sq_nonneg (u x).re, sq_nonneg (u x).im]
  · simp only [Pi.zero_apply, Complex.zero_im]
    nlinarith [sq_nonneg (u x).re, sq_nonneg (u x).im]

private lemma dotProduct_star_self_ne_zero {α : Type*} [Fintype α] {u : α → ℂ} (hu : u ≠ 0) :
    star u ⬝ᵥ u ≠ 0 := by
  intro h0
  exact hu (eq_zero_of_dotProduct_star_self_re_eq_zero (by rw [h0]; rfl))

private lemma dotProduct_star_eq_zero_comm {α : Type*} [Fintype α] {u v : α → ℂ}
    (h : star u ⬝ᵥ v = 0) : star v ⬝ᵥ u = 0 := by
  have hst := congrArg star h
  simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, star_zero] at hst
  simpa only [dotProduct, Pi.star_apply, mul_comm] using hst

/-! ### Part 1: Single-Qubit & Global `sl_2` Spin Operators on `(ℂ^2)^{⊗ k}` -/

/-- Qubit raising operator `σ_+ = |0⟩⟨1|` (decreases Hamming weight by 1). -/
def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Qubit lowering operator `σ_- = |1⟩⟨0|` (increases Hamming weight by 1). -/
def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Qubit Pauli `σ_z = |0⟩⟨0| - |1⟩⟨1|`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Hamming weight of a `k`-bit string `x : Fin k → Fin 2`. -/
def hammingWeight {k : ℕ} (x : Fin k → Fin 2) : ℕ :=
  (Finset.univ.filter (fun j : Fin k => x j = 1)).card

/-- Single-site operator `O^{(j)}` acting on qubit `j` of `(ℂ^2)^{⊗ k}`. -/
def singleSiteOp {k : ℕ} (j : Fin k) (O : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ :=
  Matrix.of fun x y => (if ∀ i : Fin k, i ≠ j → x i = y i then 1 else 0) * O (x j) (y j)

/-- Symmetric sum `∑_j O^{(j)}` on `(ℂ^2)^{⊗ k}`. -/
def symSum1 {k : ℕ} (O : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ :=
  ∑ j : Fin k, singleSiteOp j O

/-- Global spin operators `J_+`, `J_-`, `J_z` on `(ℂ^2)^{⊗ k}`. -/
def Jplus (k : ℕ) : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ := symSum1 sigmaPlus
def Jminus (k : ℕ) : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ := symSum1 sigmaMinus
def Jz (k : ℕ) : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ := symSum1 sigmaZ

/-- The `sl_2` spin subalgebra generated by `{J_+, J_-, J_z}` in `End((ℂ^2)^{⊗ k})`. -/
def SpinAlg (k : ℕ) : Subalgebra ℂ (Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) :=
  Algebra.adjoin ℂ {Jplus k, Jminus k, Jz k}

lemma singleSiteOp_mul_same {k : ℕ} (j : Fin k) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    singleSiteOp j A * singleSiteOp j B = singleSiteOp j (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, singleSiteOp, Matrix.of_apply]
  by_cases hxy : ∀ i : Fin k, i ≠ j → x i = y i
  · rw [if_pos hxy, one_mul]
    let emb : Fin 2 ↪ (Fin k → Fin 2) :=
      ⟨fun b => Function.update x j b, fun b₁ b₂ h => by simpa using congrFun h j⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      apply Finset.sum_congr rfl; intro b _
      change (if ∀ i : Fin k, i ≠ j → x i = Function.update x j b i then (1 : ℂ) else 0) *
        A (x j) (Function.update x j b j) *
        ((if ∀ i : Fin k, i ≠ j → Function.update x j b i = y i then (1 : ℂ) else 0) *
          B (Function.update x j b j) (y j)) = A (x j) b * B b (y j)
      have h1 : ∀ i : Fin k, i ≠ j → x i = Function.update x j b i := fun i hi => by simp [hi]
      have h2 : ∀ i : Fin k, i ≠ j → Function.update x j b i = y i := fun i hi => by simp [hi, hxy i hi]
      rw [if_pos h1, if_pos h2, one_mul, one_mul, Function.update_self]
    · intro z _ hz
      have hne : ∃ i : Fin k, i ≠ j ∧ x i ≠ z i := by
        by_contra hall; push Not at hall
        apply hz; rw [Finset.mem_map]
        refine ⟨z j, Finset.mem_univ _, ?_⟩
        funext i
        change Function.update x j (z j) i = z i
        by_cases hi : i = j
        · subst hi; simp
        · simp [Function.update_of_ne hi, hall i hi]
      rcases hne with ⟨i, hij, hxz⟩
      have hnot : ¬ ∀ i : Fin k, i ≠ j → x i = z i := fun h => hxz (h i hij)
      simp [hnot]
  · simp only [hxy, ↓reduceIte, zero_mul]
    apply Finset.sum_eq_zero; intro z _
    by_cases h1 : ∀ i : Fin k, i ≠ j → x i = z i
    · have h2 : ¬ ∀ i : Fin k, i ≠ j → z i = y i := fun h2 =>
        hxy (fun i hi => (h1 i hi).trans (h2 i hi))
      simp [h2]
    · simp [h1]

lemma singleSiteOp_comm {k : ℕ} {i j : Fin k} (hij : i ≠ j) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    singleSiteOp i A * singleSiteOp j B = singleSiteOp j B * singleSiteOp i A := by
  ext x y
  simp only [Matrix.mul_apply, singleSiteOp, Matrix.of_apply]
  let z1 : Fin k → Fin 2 := Function.update x i (y i)
  let z2 : Fin k → Fin 2 := Function.update x j (y j)
  rw [Finset.sum_eq_single z1, Finset.sum_eq_single z2]
  · by_cases hrest : ∀ m : Fin k, m ≠ i → m ≠ j → x m = y m
    · have h1 : ∀ m : Fin k, m ≠ i → x m = z1 m := fun m hm => by simp [z1, hm]
      have h2 : ∀ m : Fin k, m ≠ j → z1 m = y m := fun m hm => by
        by_cases hmi : m = i
        · subst hmi; simp [z1]
        · simp [z1, hmi, hrest m hmi hm]
      have h3 : ∀ m : Fin k, m ≠ j → x m = z2 m := fun m hm => by simp [z2, hm]
      have h4 : ∀ m : Fin k, m ≠ i → z2 m = y m := fun m hm => by
        by_cases hmj : m = j
        · subst hmj; simp [z2]
        · simp [z2, hmj, hrest m hm hmj]
      rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4]
      simp only [one_mul, z1, z2, Function.update_self, Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
      ring
    · push Not at hrest
      rcases hrest with ⟨m, hmi, hmj, hxy⟩
      have h2 : ¬ ∀ r : Fin k, r ≠ j → z1 r = y r := fun h => hxy (by simpa [z1, hmi] using h m hmj)
      have h4 : ¬ ∀ r : Fin k, r ≠ i → z2 r = y r := fun h => hxy (by simpa [z2, hmj] using h m hmi)
      simp [h2, h4]
  · intro z _ hz
    by_cases h1 : ∀ m : Fin k, m ≠ j → x m = z m
    · by_cases h2 : ∀ m : Fin k, m ≠ i → z m = y m
      · exfalso; apply hz; funext m
        by_cases hmj : m = j
        · subst hmj; simp [z2, h2 m hij.symm]
        · simp [z2, hmj, (h1 m hmj).symm]
      · simp [h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    by_cases h1 : ∀ m : Fin k, m ≠ i → x m = z m
    · by_cases h2 : ∀ m : Fin k, m ≠ j → z m = y m
      · exfalso; apply hz; funext m
        by_cases hmi : m = i
        · subst hmi; simp [z1, h2 m hij]
        · simp [z1, hmi, (h1 m hmi).symm]
      · simp [h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma symSum1_commutator {k : ℕ} (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    symSum1 (k := k) A * symSum1 B - symSum1 B * symSum1 A = symSum1 (A * B - B * A) := by
  unfold symSum1
  rw [Matrix.sum_mul, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum]
  rw [← Finset.sum_sub_distrib]
  have hdiag : ∀ i : Fin k,
      ∑ j : Fin k, singleSiteOp i A * singleSiteOp j B -
      ∑ j : Fin k, singleSiteOp j B * singleSiteOp i A =
      singleSiteOp i (A * B - B * A) := by
    intro i
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [singleSiteOp_mul_same, singleSiteOp_mul_same]
      ext x y; simp [singleSiteOp, mul_sub]
    · intro j _ hji
      rw [singleSiteOp_comm (Ne.symm hji), sub_self]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_sub_distrib]
  have hre : ∑ i : Fin k, (∑ j : Fin k, singleSiteOp i A * singleSiteOp j B -
      ∑ j : Fin k, singleSiteOp j B * singleSiteOp i A) =
      ∑ i : Fin k, singleSiteOp i (A * B - B * A) :=
    Finset.sum_congr rfl (fun i _ => hdiag i)
  rw [← hre, Finset.sum_sub_distrib]
  apply congrArg (fun M => (∑ i : Fin k, ∑ j : Fin k, singleSiteOp i A * singleSiteOp j B) - M)
  exact Finset.sum_comm

lemma singleSiteOp_conjTranspose {k : ℕ} (j : Fin k) (O : Matrix (Fin 2) (Fin 2) ℂ) :
    (singleSiteOp j O)ᴴ = singleSiteOp j Oᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, singleSiteOp, Matrix.of_apply, star_mul']
  by_cases h : ∀ i : Fin k, i ≠ j → y i = x i
  · have h' : ∀ i : Fin k, i ≠ j → x i = y i := fun i hi => (h i hi).symm
    rw [if_pos h, if_pos h']; simp [Matrix.conjTranspose_apply]
  · have h' : ¬ ∀ i : Fin k, i ≠ j → x i = y i := fun hf => h (fun i hi => (hf i hi).symm)
    rw [if_neg h, if_neg h']; simp

lemma Jplus_conjTranspose (k : ℕ) : (Jplus k)ᴴ = Jminus k := by
  unfold Jplus Jminus symSum1
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [singleSiteOp_conjTranspose]
  congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [sigmaPlus, sigmaMinus]

lemma Jminus_conjTranspose (k : ℕ) : (Jminus k)ᴴ = Jplus k := by
  rw [← Jplus_conjTranspose, Matrix.conjTranspose_conjTranspose]

lemma Jz_conjTranspose (k : ℕ) : (Jz k)ᴴ = Jz k := by
  unfold Jz symSum1
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [singleSiteOp_conjTranspose]
  congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [sigmaZ]

lemma Jplus_Jminus_comm (k : ℕ) : Jplus k * Jminus k - Jminus k * Jplus k = Jz k := by
  unfold Jplus Jminus Jz
  rw [symSum1_commutator]
  congr 1
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sigmaPlus, sigmaMinus, sigmaZ, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two] <;> norm_num

lemma Jz_Jminus_comm (k : ℕ) : Jz k * Jminus k - Jminus k * Jz k = (-2 : ℂ) • Jminus k := by
  unfold Jz Jminus
  rw [symSum1_commutator]
  have h2 : sigmaZ * sigmaMinus - sigmaMinus * sigmaZ = (-2 : ℂ) • sigmaMinus := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [sigmaZ, sigmaMinus, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [h2]; unfold symSum1; rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro j _
  ext x y; simp only [singleSiteOp, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> ring

lemma Jz_Jplus_comm (k : ℕ) : Jz k * Jplus k - Jplus k * Jz k = (2 : ℂ) • Jplus k := by
  unfold Jz Jplus
  rw [symSum1_commutator]
  have h2 : sigmaZ * sigmaPlus - sigmaPlus * sigmaZ = (2 : ℂ) • sigmaPlus := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [sigmaZ, sigmaPlus, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [h2]; unfold symSum1; rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro j _
  ext x y; simp [singleSiteOp]

/-! ### Part 2: `S_k`-Symmetrized Pauli Operators Lie in `SpinAlg k` -/

lemma symSum1_mem_spinAlg {k : ℕ} (O : Matrix (Fin 2) (Fin 2) ℂ) :
    symSum1 (k := k) O ∈ SpinAlg k := by
  have hspan : O = ((O 0 0 + O 1 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((O 0 0 - O 1 1) / 2) • sigmaZ + (O 0 1) • sigmaPlus + (O 1 0) • sigmaMinus := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [sigmaZ, sigmaPlus, sigmaMinus] <;> ring
  have hadd : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      symSum1 (k := k) (A + B) = symSum1 A + symSum1 B := by
    intro A B; unfold symSum1; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ext x y; simp [singleSiteOp, mul_add]
  have hsmul : ∀ (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ),
      symSum1 (k := k) (c • A) = c • symSum1 A := by
    intro c A; unfold symSum1; rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro j _; ext x y; simp [singleSiteOp]
  have h1 : symSum1 (k := k) 1 = (k : ℂ) • (1 : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) := by
    ext x y
    simp only [symSum1, singleSiteOp, Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte, mul_zero]
      apply Finset.sum_eq_zero; intro j _
      by_cases hj : x j = y j
      · have hnot : ¬ ∀ i : Fin k, i ≠ j → x i = y i := fun h => hxy (funext fun i =>
          if hi : i = j then hi ▸ hj else h i hi)
        simp [hnot]
      · simp [hj]
  rw [hspan, hadd, hadd, hadd, hsmul, hsmul, hsmul, hsmul, h1]
  have hp : Jplus k ∈ SpinAlg k := Algebra.subset_adjoin (by simp)
  have hm : Jminus k ∈ SpinAlg k := Algebra.subset_adjoin (by simp)
  have hz : Jz k ∈ SpinAlg k := Algebra.subset_adjoin (by simp)
  exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.add_mem _
    (Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _) _)
    (Subalgebra.smul_mem _ hz _))
    (Subalgebra.smul_mem _ hp _))
    (Subalgebra.smul_mem _ hm _)

/-- Canonical ordered product of single-site operators along an embedding `f : Fin m ↪ Fin k`. -/
def embProd {k : ℕ} : ∀ {m : ℕ}, (Fin m ↪ Fin k) → (Fin m → Matrix (Fin 2) (Fin 2) ℂ) →
    Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ
  | 0, _, _ => 1
  | _ + 1, f, O => singleSiteOp (f 0) (O 0) *
      embProd ⟨fun r => f r.succ, fun _ _ h => Fin.succ_injective _ (f.injective h)⟩ (fun r => O r.succ)

def injSumRec {k : ℕ} (m : ℕ) (O : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ :=
  ∑ f : Fin m ↪ Fin k, embProd f O

private lemma embProd_mul_left_comm {k m : ℕ} (f : Fin m ↪ Fin k) (O : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    (j : Fin k) (hj : ∀ r : Fin m, f r ≠ j) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    singleSiteOp j A * embProd f O = embProd f O * singleSiteOp j A := by
  induction m with
  | zero => simp [embProd]
  | succ m ih =>
    simp only [embProd, ← Matrix.mul_assoc]
    rw [singleSiteOp_comm (Ne.symm (hj 0)), Matrix.mul_assoc,
        ih _ _ (fun r => hj r.succ), Matrix.mul_assoc]

private lemma embProd_mul_hit {k m : ℕ} (f : Fin m ↪ Fin k) (O : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    (r0 : Fin m) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    singleSiteOp (f r0) A * embProd f O = embProd f (Function.update O r0 (A * O r0)) := by
  induction m with
  | zero => exact r0.elim0
  | succ m ih =>
    cases r0 using Fin.cases with
    | zero =>
      simp only [embProd, ← Matrix.mul_assoc, singleSiteOp_mul_same, Function.update_self]
      apply congrArg (singleSiteOp (f 0) (A * O 0) * ·)
      apply congrArg (embProd _)
      funext r; simp [Fin.succ_ne_zero]
    | succ r =>
      simp only [embProd]
      have hne : f r.succ ≠ f 0 := fun h => Fin.succ_ne_zero r (f.injective h)
      rw [← Matrix.mul_assoc, singleSiteOp_comm hne, Matrix.mul_assoc]
      have hih := ih ⟨fun i => f i.succ, fun _ _ h => Fin.succ_injective _ (f.injective h)⟩
        (fun i => O i.succ) r
      change singleSiteOp (f r.succ) A *
          embProd ⟨fun i => f i.succ, fun _ _ h => Fin.succ_injective _ (f.injective h)⟩ (fun i => O i.succ) =
          embProd ⟨fun i => f i.succ, fun _ _ h => Fin.succ_injective _ (f.injective h)⟩
            (Function.update (fun i => O i.succ) r (A * O r.succ)) at hih
      rw [hih, Function.update_of_ne (Fin.succ_ne_zero r).symm]
      apply congrArg (singleSiteOp (f 0) (O 0) * ·)
      apply congrArg (embProd _)
      funext i
      by_cases hi : i = r
      · subst hi; rw [Function.update_self, Function.update_self]
      · have hne' : i.succ ≠ r.succ := fun h => hi (Fin.succ_injective _ h)
        rw [Function.update_of_ne hi, Function.update_of_ne hne']

/-- Inductive membership of `injSumRec m O` in `SpinAlg k` for EVERY `m` and `O`. -/
theorem injSumRec_mem_spinAlg {k : ℕ} (m : ℕ) (O : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    injSumRec (k := k) m O ∈ SpinAlg k := by
  induction m with
  | zero =>
    unfold injSumRec embProd
    have hcard : Fintype.card (Fin 0 ↪ Fin k) = 1 := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_zero]
    have huniv : (Finset.univ : Finset (Fin 0 ↪ Fin k)).card = 1 := hcard
    rw [Finset.sum_const, huniv, one_nsmul]
    exact Subalgebra.one_mem _
  | succ m ih =>
    -- Prove `symSum1 (O 0) * injSumRec m (O ∘ Fin.succ) = injSumRec (m+1) O + ∑ r, injSumRec m (update (O ∘ succ) r (O 0 * O r.succ))`
    have hrec : symSum1 (k := k) (O 0) * injSumRec m (fun r => O r.succ) =
        injSumRec (m + 1) O +
        ∑ r : Fin m, injSumRec m (Function.update (fun i => O i.succ) r (O 0 * O r.succ)) := by
      unfold symSum1 injSumRec
      rw [Matrix.sum_mul]
      simp_rw [Matrix.mul_sum]
      rw [Finset.sum_comm]
      have hsplit : ∀ f : Fin m ↪ Fin k,
          ∑ j : Fin k, singleSiteOp j (O 0) * embProd f (fun r => O r.succ) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin k => ∀ r : Fin m, f r ≠ j),
            singleSiteOp j (O 0) * embProd f (fun r => O r.succ)) +
          ∑ r : Fin m, embProd f (Function.update (fun i => O i.succ) r (O 0 * O r.succ)) := by
        intro f
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => ∀ r : Fin m, f r ≠ j)]
        congr 1
        have himg : Finset.univ.filter (fun j : Fin k => ¬ ∀ r : Fin m, f r ≠ j) = Finset.univ.map f := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, not_forall, not_not]
        rw [himg, Finset.sum_map]
        apply Finset.sum_congr rfl; intro r _
        exact embProd_mul_hit f (fun i => O i.succ) r (O 0)
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · -- Biject `(f : Fin m ↪ Fin k, j ∉ range f)` with `g : Fin (m + 1) ↪ Fin k`!
        have hsig : ∑ f : Fin m ↪ Fin k,
            ∑ j ∈ Finset.univ.filter (fun j : Fin k => ∀ r : Fin m, f r ≠ j),
              singleSiteOp j (O 0) * embProd f (fun r => O r.succ) =
            ∑ p ∈ Finset.univ.sigma (fun f : Fin m ↪ Fin k => Finset.univ.filter (fun j : Fin k => ∀ r : Fin m, f r ≠ j)),
              singleSiteOp p.2 (O 0) * embProd p.1 (fun r => O r.succ) :=
          Finset.sum_sigma' Finset.univ (fun f : Fin m ↪ Fin k => Finset.univ.filter (fun j : Fin k => ∀ r : Fin m, f r ≠ j))
            (fun f j => singleSiteOp j (O 0) * embProd f (fun r => O r.succ))
        rw [hsig]
        refine Finset.sum_bij
          (fun p hp_mem => ⟨Fin.cons p.2 p.1, fun a b h => by
            cases a using Fin.cases with
            | zero =>
              cases b using Fin.cases with
              | zero => rfl
              | succ b' =>
                exfalso
                have hp := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp_mem).2).2 b'
                exact hp (by simpa using h.symm)
            | succ a' =>
              cases b using Fin.cases with
              | zero =>
                exfalso
                have hp := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp_mem).2).2 a'
                exact hp (by simpa using h)
              | succ b' => exact congrArg Fin.succ (p.1.injective (by simpa using h))⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ⟨f1, j1⟩ _ ⟨f2, j2⟩ _ h
          have hj : j1 = j2 := by
            have := congrArg (fun g : Fin (m + 1) ↪ Fin k => g 0) h
            exact this
          have hf : f1 = f2 := by
            apply Function.Embedding.ext; intro r
            have := congrArg (fun g : Fin (m + 1) ↪ Fin k => g r.succ) h
            exact this
          subst hj; subst hf; rfl
        · intro g _
          let f : Fin m ↪ Fin k := ⟨fun r => g r.succ, fun _ _ h => Fin.succ_injective _ (g.injective h)⟩
          refine ⟨⟨f, g 0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r h => Fin.succ_ne_zero r (g.injective h)⟩⟩, ?_⟩
          ext i; cases i using Fin.cases <;> rfl
        · intro ⟨f, j⟩ _
          simp only [embProd]
          apply congrArg (singleSiteOp j (O 0) * ·)
          apply congrArg (fun g => embProd g (fun r => O r.succ))
          apply Function.Embedding.ext; intro r
          exact Fin.cons_succ (α := fun _ => Fin k) j (⇑f) r
      · exact Finset.sum_comm
    have hsub : injSumRec (k := k) (m + 1) O =
        symSum1 (O 0) * injSumRec m (fun r => O r.succ) -
        ∑ r : Fin m, injSumRec m (Function.update (fun i => O i.succ) r (O 0 * O r.succ)) := by
      rw [hrec]; abel
    rw [hsub]
    refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (symSum1_mem_spinAlg _) (ih _)) ?_
    exact Subalgebra.sum_mem _ (fun r _ => ih _)

/-- Every `S_k`-invariant linear combination of `tensorPauli P` lies in `SpinAlg k`. -/
theorem sym_pauli_sum_mem_spinAlg {k : ℕ} (c : (Fin k → PauliIdx) → ℂ)
    (hsym : ∀ (P : Fin k → PauliIdx) (τ : Equiv.Perm (Fin k)), c (P ∘ τ) = c P) :
    (∑ P : Fin k → PauliIdx, c P • tensorPauli P) ∈ SpinAlg k := by
  -- Every `tensorPauli P` equals `embProd (Equiv.refl _) (pauliMat ∘ P)`, and averaging over `S_k`
  -- turns `∑_P c P • tensorPauli P` into `(k! : ℂ)⁻¹ • ∑_P c P • injSumRec k (pauliMat ∘ P)`!
  have hemb_eq : ∀ (P : Fin k → PauliIdx) (f : Fin k ↪ Fin k),
      embProd f (fun r => pauliMat (P r)) =
      tensorPauli (fun j => P ((Equiv.ofBijective f ((Finite.injective_iff_bijective).mp f.injective)).symm j)) := by
    intro P f
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp f.injective)
    -- Prove generally for any `m` and `f : Fin m ↪ Fin k`
    have hgen : ∀ (m : ℕ) (g : Fin m ↪ Fin k) (O : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
        (x y : Fin k → Fin 2),
        embProd g O x y =
          (if ∀ j : Fin k, (∀ r : Fin m, g r ≠ j) → x j = y j then 1 else 0) *
            ∏ r : Fin m, O r (x (g r)) (y (g r)) := by
      intro m
      induction m with
      | zero =>
        intro g O x y
        simp only [embProd, Matrix.one_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
        have h : (∀ j : Fin k, (∀ r : Fin 0, g r ≠ j) → x j = y j) ↔ x = y := by
          constructor
          · intro hf; funext j; exact hf j (fun r => r.elim0)
          · rintro rfl j _; rfl
        by_cases hxy : x = y
        · subst hxy; simp
        · have hnot : ¬ ∀ j : Fin k, (∀ r : Fin 0, g r ≠ j) → x j = y j := mt h.mp hxy
          simp only [hxy, hnot, ↓reduceIte]
      | succ m ih =>
        intro g O x y
        simp only [embProd, Matrix.mul_apply, singleSiteOp, Matrix.of_apply, Fin.prod_univ_succ]
        let g' : Fin m ↪ Fin k := ⟨fun r => g r.succ, fun _ _ h => Fin.succ_injective _ (g.injective h)⟩
        let z0 : Fin k → Fin 2 := Function.update x (g 0) (y (g 0))
        rw [Finset.sum_eq_single z0]
        · rw [ih g' (fun r => O r.succ) z0 y]
          have h1 : ∀ i : Fin k, i ≠ g 0 → x i = z0 i := fun i hi => by simp [z0, hi]
          have hcond : (∀ j : Fin k, (∀ r : Fin m, g' r ≠ j) → z0 j = y j) ↔
              (∀ j : Fin k, (∀ r : Fin (m + 1), g r ≠ j) → x j = y j) := by
            constructor
            · intro h j hj
              have hj0 : j ≠ g 0 := (hj 0).symm
              simpa [z0, hj0] using h j (fun r => hj r.succ)
            · intro h j hj
              by_cases hj0 : j = g 0
              · subst hj0; simp [z0]
              · simp only [z0, Function.update_of_ne hj0]
                exact h j (fun r => by cases r using Fin.cases with
                  | zero => exact Ne.symm hj0
                  | succ r' => exact hj r')
          have hprod : ∏ r : Fin m, O r.succ (z0 (g' r)) (y (g' r)) =
              ∏ r : Fin m, O r.succ (x (g r.succ)) (y (g r.succ)) := by
            apply Finset.prod_congr rfl; intro r _
            have hne : g r.succ ≠ g 0 := fun h => Fin.succ_ne_zero r (g.injective h)
            change O r.succ (z0 (g r.succ)) (y (g r.succ)) = O r.succ (x (g r.succ)) (y (g r.succ))
            simp [z0, hne]
          rw [if_pos h1, one_mul]
          simp only [z0, Function.update_self, hprod]
          by_cases hc : ∀ j : Fin k, (∀ r : Fin (m + 1), g r ≠ j) → x j = y j
          · have hc' : ∀ j : Fin k, (∀ r : Fin m, g' r ≠ j) → Function.update x (g 0) (y (g 0)) j = y j := hcond.mpr hc
            rw [if_pos hc, if_pos hc', one_mul, one_mul]
          · have hc' : ¬ ∀ j : Fin k, (∀ r : Fin m, g' r ≠ j) → Function.update x (g 0) (y (g 0)) j = y j :=
              fun h => hc (hcond.mp h)
            rw [if_neg hc, if_neg hc', zero_mul, zero_mul, mul_zero]
        · intro z _ hz
          by_cases h1 : ∀ i : Fin k, i ≠ g 0 → x i = z i
          · rw [ih g' (fun r => O r.succ) z y]
            have hnot : ¬ ∀ j : Fin k, (∀ r : Fin m, g' r ≠ j) → z j = y j := by
              intro h2; apply hz; ext j
              by_cases hj : j = g 0
              · subst hj
                have : z (g 0) = y (g 0) := h2 (g 0) (fun r h => Fin.succ_ne_zero r (g.injective h))
                simp [z0, this]
              · simp [z0, hj, (h1 j hj).symm]
            simp [hnot]
          · simp [h1]
        · intro h; exact absurd (Finset.mem_univ _) h
    ext x y
    rw [hgen k f (fun r => pauliMat (P r)) x y]
    have hsurj : ∀ j : Fin k, ¬ (∀ r : Fin k, f r ≠ j) := fun j h =>
      h (τ.symm j) (by exact Equiv.apply_symm_apply τ j)
    have htriv : ∀ j : Fin k, (∀ r : Fin k, f r ≠ j) → x j = y j := fun j h => absurd h (hsurj j)
    rw [if_pos htriv, one_mul]
    simp only [tensorPauli, Matrix.of_apply]
    symm
    rw [← Equiv.prod_comp τ]
    apply Finset.prod_congr rfl; intro r _
    simp [τ]
  have havg : (Nat.factorial k : ℂ) • ∑ P : Fin k → PauliIdx, c P • tensorPauli P =
      ∑ P : Fin k → PauliIdx, c P • injSumRec k (fun r => pauliMat (P r)) := by
    have hcard : Fintype.card (Fin k ↪ Fin k) = Nat.factorial k := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_self]
    unfold injSumRec
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ f : Fin k ↪ Fin k,
        ∑ P : Fin k → PauliIdx, c P • embProd f (fun r => pauliMat (P r)) =
        ∑ P : Fin k → PauliIdx, c P • tensorPauli P := by
      intro f
      let τ : Equiv.Perm (Fin k) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp f.injective)
      let eP : (Fin k → PauliIdx) ≃ (Fin k → PauliIdx) :=
        { toFun := fun P => P ∘ τ.symm
          invFun := fun P => P ∘ τ
          left_inv := fun P => by ext j; simp
          right_inv := fun P => by ext j; simp }
      rw [← Equiv.sum_comp eP.symm]
      apply Finset.sum_congr rfl; intro P _
      rw [hemb_eq]
      have h1 : (fun j => (eP.symm P) (τ.symm j)) = P := by
        funext j; change P (τ (τ.symm j)) = P j; rw [Equiv.apply_symm_apply]
      have h2 : c (eP.symm P) = c P := hsym P τ
      rw [h1, h2]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, hcard, ← Finset.smul_sum]
    exact Nat.cast_smul_eq_nsmul ℂ (Nat.factorial k) (∑ P : Fin k → PauliIdx, c P • tensorPauli P)
  have hfac_ne : (Nat.factorial k : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have heq : ∑ P : Fin k → PauliIdx, c P • tensorPauli P =
      (Nat.factorial k : ℂ)⁻¹ • ∑ P : Fin k → PauliIdx, c P • injSumRec k (fun r => pauliMat (P r)) := by
    rw [← havg, smul_smul, inv_mul_cancel₀ hfac_ne, one_smul]
  rw [heq]
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun P _ => ?_) _
  exact Subalgebra.smul_mem _ (injSumRec_mem_spinAlg k _) _

/-! ### Part 3: `sl_2` Highest-Weight Decomposition & PSD Reduction -/

/-- A vector `u` has uniform Hamming weight `w` if it is supported on bitstrings of weight `w`. -/
def HasWeight {k : ℕ} (w : ℕ) (u : (Fin k → Fin 2) → ℂ) : Prop :=
  ∀ x : Fin k → Fin 2, hammingWeight x ≠ w → u x = 0

lemma Jz_mulVec_of_hasWeight {k w : ℕ} {u : (Fin k → Fin 2) → ℂ} (hu : HasWeight w u) :
    (Jz k).mulVec u = ((k : ℂ) - 2 * (w : ℂ)) • u := by
  ext x
  simp only [Jz, symSum1, Matrix.sum_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin k,
      (singleSiteOp j sigmaZ *ᵥ u) x =
      (if x j = 1 then (-1 : ℂ) else 1) * u x := by
    intro j
    simp only [Matrix.mulVec, dotProduct, singleSiteOp, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · have hx : x j = 0 ∨ x j = 1 := by generalize x j = xj; fin_cases xj <;> simp
      rcases hx with h | h <;> simp [h, sigmaZ]
    · intro y _ hy
      by_cases h1 : ∀ i : Fin k, i ≠ j → x i = y i
      · have hne : x j ≠ y j := fun h => hy (funext fun i => if hi : i = j then hi ▸ h.symm else (h1 i hi).symm)
        have h0 : sigmaZ (x j) (y j) = 0 := by
          generalize x j = xj at hne ⊢; generalize y j = yj at hne ⊢
          fin_cases xj <;> fin_cases yj <;> simp_all [sigmaZ]
        simp [h0]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  by_cases hwx : hammingWeight x = w
  · congr 1
    have hsum : ∑ j : Fin k, (if x j = 1 then (-1 : ℂ) else 1) = (k : ℂ) - 2 * (hammingWeight x : ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => x j = 1)]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin k => x j = 1), (if x j = 1 then (-1 : ℂ) else 1) =
          -(hammingWeight x : ℂ) := by
        calc _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin k => x j = 1), (-1 : ℂ) :=
              Finset.sum_congr rfl (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
          _ = -(hammingWeight x : ℂ) := by simp [hammingWeight]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ x j = 1), (if x j = 1 then (-1 : ℂ) else 1) =
          ((k - hammingWeight x : ℕ) : ℂ) := by
        calc _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin k => ¬ x j = 1), (1 : ℂ) :=
              Finset.sum_congr rfl (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
          _ = ((Finset.univ.filter (fun j : Fin k => ¬ x j = 1)).card : ℂ) := by simp
          _ = ((k - hammingWeight x : ℕ) : ℂ) := by
              congr 1; unfold hammingWeight
              have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (p := fun j => x j = 1)
              rw [Finset.card_univ, Fintype.card_fin] at this; omega
      have hle : hammingWeight x ≤ k := by
        unfold hammingWeight; simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin k => x j = 1))
      rw [h1, h2, Nat.cast_sub hle]; ring
    rw [hsum, hwx]
  · rw [hu x hwx, mul_zero, mul_zero]

lemma Jminus_hasWeight {k w : ℕ} {u : (Fin k → Fin 2) → ℂ} (hu : HasWeight w u) :
    HasWeight (w + 1) ((Jminus k).mulVec u) := by
  intro x hwx
  simp only [Jminus, symSum1, Matrix.sum_mulVec, Finset.sum_apply]
  apply Finset.sum_eq_zero; intro j _
  simp only [Matrix.mulVec, dotProduct, singleSiteOp, Matrix.of_apply]
  apply Finset.sum_eq_zero; intro y _
  by_cases hcond : (∀ i : Fin k, i ≠ j → x i = y i) ∧ x j = 1 ∧ y j = 0
  · rcases hcond with ⟨hrest, hxj, hyj⟩
    have hwy : hammingWeight y ≠ w := by
      intro hyeq
      apply hwx
      have hfilt : Finset.univ.filter (fun i : Fin k => x i = 1) =
          insert j (Finset.univ.filter (fun i : Fin k => y i = 1)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hij : i = j
        · subst hij; simp [hxj, hyj]
        · simp [hij, hrest i hij]
      have hnot : j ∉ Finset.univ.filter (fun i : Fin k => y i = 1) := by simp [hyj]
      unfold hammingWeight at hyeq ⊢
      rw [hfilt, Finset.card_insert_of_notMem hnot, hyeq]
    rw [hu y hwy, mul_zero]
  · by_cases h1 : ∀ i : Fin k, i ≠ j → x i = y i
    · have h2 : ¬ (x j = 1 ∧ y j = 0) := fun h => hcond ⟨h1, h⟩
      have h0 : sigmaMinus (x j) (y j) = 0 := by
        generalize x j = xj at h2 ⊢; generalize y j = yj at h2 ⊢
        fin_cases xj <;> fin_cases yj <;> simp_all [sigmaMinus]
      simp [h0]
    · simp [h1]

lemma Jplus_hasWeight {k w : ℕ} {u : (Fin k → Fin 2) → ℂ} (hu : HasWeight (w + 1) u) :
    HasWeight w ((Jplus k).mulVec u) := by
  intro x hwx
  simp only [Jplus, symSum1, Matrix.sum_mulVec, Finset.sum_apply]
  apply Finset.sum_eq_zero; intro j _
  simp only [Matrix.mulVec, dotProduct, singleSiteOp, Matrix.of_apply]
  apply Finset.sum_eq_zero; intro y _
  by_cases hcond : (∀ i : Fin k, i ≠ j → x i = y i) ∧ x j = 0 ∧ y j = 1
  · rcases hcond with ⟨hrest, hxj, hyj⟩
    have hwy : hammingWeight y ≠ w + 1 := by
      intro hyeq
      apply hwx
      have hfilt : Finset.univ.filter (fun i : Fin k => y i = 1) =
          insert j (Finset.univ.filter (fun i : Fin k => x i = 1)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hij : i = j
        · subst hij; simp [hxj, hyj]
        · simp [hij, hrest i hij]
      have hnot : j ∉ Finset.univ.filter (fun i : Fin k => x i = 1) := by simp [hxj]
      unfold hammingWeight at hyeq ⊢
      rw [hfilt, Finset.card_insert_of_notMem hnot] at hyeq
      omega
    rw [hu y hwy, mul_zero]
  · by_cases h1 : ∀ i : Fin k, i ≠ j → x i = y i
    · have h2 : ¬ (x j = 0 ∧ y j = 1) := fun h => hcond ⟨h1, h⟩
      have h0 : sigmaPlus (x j) (y j) = 0 := by
        generalize x j = xj at h2 ⊢; generalize y j = yj at h2 ⊢
        fin_cases xj <;> fin_cases yj <;> simp_all [sigmaPlus]
      simp [h0]
    · simp [h1]

lemma Jplus_zero_of_weight_zero {k : ℕ} {u : (Fin k → Fin 2) → ℂ} (hu : HasWeight 0 u) :
    (Jplus k).mulVec u = 0 := by
  ext x
  simp only [Jplus, symSum1, Matrix.sum_mulVec, Finset.sum_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero; intro j _
  simp only [Matrix.mulVec, dotProduct, singleSiteOp, Matrix.of_apply]
  apply Finset.sum_eq_zero; intro y _
  by_cases hy : y j = 1
  · have hwy : hammingWeight y ≠ 0 := by
      unfold hammingWeight
      exact ne_of_gt (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩)
    rw [hu y hwy, mul_zero]
  · have h0 : sigmaPlus (x j) (y j) = 0 := by
      generalize x j = xj; generalize y j = yj at hy ⊢
      fin_cases xj <;> fin_cases yj <;> simp_all [sigmaPlus]
    simp [h0]

lemma Jminus_pow_hasWeight {k p : ℕ} (m : ℕ) {u : (Fin k → Fin 2) → ℂ} (hu : HasWeight p u) :
    HasWeight (p + m) ((Jminus k ^ m).mulVec u) := by
  induction m with
  | zero => simpa using hu
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simpa [Nat.add_assoc] using Jminus_hasWeight ih

/-- Key `sl_2` raising formula on a highest-weight vector `u` of weight `p`:
`J_+ (J_-^{m+1} u) = (m + 1) * (k - 2p - m) • (J_-^m u)`. -/
lemma Jplus_Jminus_pow_hw {k p : ℕ} {u : (Fin k → Fin 2) → ℂ}
    (hw : HasWeight p u) (hhw : (Jplus k).mulVec u = 0) (m : ℕ) :
    (Jplus k).mulVec ((Jminus k ^ (m + 1)).mulVec u) =
      (((m + 1 : ℕ) : ℂ) * ((k : ℂ) - 2 * (p : ℂ) - (m : ℂ))) • ((Jminus k ^ m).mulVec u) := by
  induction m with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Matrix.one_mulVec, Nat.cast_zero, sub_zero, Nat.cast_one, one_mul]
    rw [Matrix.mulVec_mulVec]
    have hcomm : Jplus k * Jminus k = Jminus k * Jplus k + Jz k := by
      have := Jplus_Jminus_comm k; rw [← this]; abel
    rw [hcomm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hhw, Matrix.mulVec_zero, zero_add,
        Jz_mulVec_of_hasWeight hw]
  | succ m ih =>
    rw [pow_succ' (Jminus k) (m + 1), ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hcomm : Jplus k * Jminus k = Jminus k * Jplus k + Jz k := by
      have := Jplus_Jminus_comm k; rw [← this]; abel
    rw [hcomm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, ← pow_succ', Jz_mulVec_of_hasWeight (Jminus_pow_hasWeight (m + 1) hw),
        ← add_smul]
    congr 1; push_cast; ring

/-- Every nonzero highest-weight vector has `2 * p ≤ k`. -/
lemma hw_two_mul_le {k p : ℕ} {u : (Fin k → Fin 2) → ℂ}
    (hw : HasWeight p u) (hhw : (Jplus k).mulVec u = 0) (hne : u ≠ 0) : 2 * p ≤ k := by
  by_contra hgt; push Not at hgt
  have hnn : 0 ≤ (star ((Jminus k).mulVec u) ⬝ᵥ (Jminus k).mulVec u).re :=
    dotProduct_star_self_re_nonneg _
  have heq : star ((Jminus k).mulVec u) ⬝ᵥ (Jminus k).mulVec u =
      ((k : ℂ) - 2 * (p : ℂ)) * (star u ⬝ᵥ u) := by
    calc star ((Jminus k).mulVec u) ⬝ᵥ (Jminus k).mulVec u
        = (star u ᵥ* (Jminus k)ᴴ) ⬝ᵥ (Jminus k).mulVec u := by rw [Matrix.star_mulVec]
      _ = star u ⬝ᵥ (Jplus k).mulVec ((Jminus k).mulVec u) := by
          rw [Jminus_conjTranspose, ← Matrix.dotProduct_mulVec]
      _ = star u ⬝ᵥ (((k : ℂ) - 2 * (p : ℂ)) • u) := by
          have := Jplus_Jminus_pow_hw hw hhw 0
          simp only [zero_add, pow_one, pow_zero, Matrix.one_mulVec, Nat.cast_zero, sub_zero, Nat.cast_one, one_mul] at this
          rw [this]
      _ = ((k : ℂ) - 2 * (p : ℂ)) * (star u ⬝ᵥ u) := by rw [dotProduct_smul, smul_eq_mul]
  have hu_pos : 0 < (star u ⬝ᵥ u).re ∧ (star u ⬝ᵥ u).im = 0 := by
    have him := dotProduct_star_self_im u
    have hre_nn := dotProduct_star_self_re_nonneg u
    have hre_ne : (star u ⬝ᵥ u).re ≠ 0 := fun h0 => hne (eq_zero_of_dotProduct_star_self_re_eq_zero h0)
    exact ⟨lt_of_le_of_ne hre_nn (Ne.symm hre_ne), him⟩
  rw [heq] at hnn
  have hre : (((k : ℂ) - 2 * (p : ℂ)) * (star u ⬝ᵥ u)).re = ((k : ℝ) - 2 * (p : ℝ)) * (star u ⬝ᵥ u).re := by
    simp [Complex.mul_re, hu_pos.2]
  rw [hre] at hnn
  have hneg : (k : ℝ) - 2 * (p : ℝ) < 0 := by
    have : (k : ℝ) < 2 * (p : ℝ) := by exact_mod_cast hgt
    linarith
  nlinarith

/-- Truncation at `m = k - 2p + 1`: `J_-^{k - 2p + 1} u = 0` for any highest-weight `u` of weight `p`. -/
lemma Jminus_pow_top_zero {k p : ℕ} (hp : 2 * p ≤ k) {u : (Fin k → Fin 2) → ℂ}
    (hw : HasWeight p u) (hhw : (Jplus k).mulVec u = 0) :
    (Jminus k ^ (k - 2 * p + 1)).mulVec u = 0 := by
  have hnorm0 : star ((Jminus k ^ (k - 2 * p + 1)).mulVec u) ⬝ᵥ (Jminus k ^ (k - 2 * p + 1)).mulVec u = 0 := by
    calc star ((Jminus k ^ (k - 2 * p + 1)).mulVec u) ⬝ᵥ (Jminus k ^ (k - 2 * p + 1)).mulVec u
        = star ((Jminus k).mulVec ((Jminus k ^ (k - 2 * p)).mulVec u)) ⬝ᵥ
            (Jminus k ^ (k - 2 * p + 1)).mulVec u := by rw [pow_succ', ← Matrix.mulVec_mulVec]
      _ = (star ((Jminus k ^ (k - 2 * p)).mulVec u) ᵥ* (Jminus k)ᴴ) ⬝ᵥ
            (Jminus k ^ (k - 2 * p + 1)).mulVec u := by rw [Matrix.star_mulVec]
      _ = star ((Jminus k ^ (k - 2 * p)).mulVec u) ⬝ᵥ
            (Jplus k).mulVec ((Jminus k ^ (k - 2 * p + 1)).mulVec u) := by
          rw [Jminus_conjTranspose, ← Matrix.dotProduct_mulVec]
      _ = 0 := by
          rw [Jplus_Jminus_pow_hw hw hhw (k - 2 * p)]
          have h0 : (k : ℂ) - 2 * (p : ℂ) - ((k - 2 * p : ℕ) : ℂ) = 0 := by
            rw [Nat.cast_sub hp, Nat.cast_mul, Nat.cast_ofNat]; ring
          rw [h0, mul_zero, zero_smul, dotProduct_zero]
  exact eq_zero_of_dotProduct_star_self_re_eq_zero (by rw [hnorm0]; rfl)

/-- Exact norm-squared factor `c(r, m) = (m!)^2 * C(r, m)` for `‖J_-^m u‖^2 = c(r, m) * ‖u‖^2`. -/
def spinNormSq (r m : ℕ) : ℕ :=
  (Nat.factorial m) ^ 2 * Nat.choose r m

lemma spinNormSq_succ (r m : ℕ) (hm : m < r) :
    spinNormSq r (m + 1) = (m + 1) * (r - m) * spinNormSq r m := by
  unfold spinNormSq
  have hch : (m + 1) * Nat.choose r (m + 1) = (r - m) * Nat.choose r m := by
    have := Nat.choose_succ_right_eq r m
    linarith
  calc (Nat.factorial (m + 1)) ^ 2 * Nat.choose r (m + 1)
      = (m + 1) * (Nat.factorial m) ^ 2 * ((m + 1) * Nat.choose r (m + 1)) := by
        rw [Nat.factorial_succ]; ring
    _ = (m + 1) * (Nat.factorial m) ^ 2 * ((r - m) * Nat.choose r m) := by rw [hch]
    _ = (m + 1) * (r - m) * ((Nat.factorial m) ^ 2 * Nat.choose r m) := by ring

lemma spinNormSq_pos (r m : ℕ) (hm : m ≤ r) : 0 < spinNormSq r m :=
  Nat.mul_pos (pow_pos (Nat.factorial_pos m) 2) (Nat.choose_pos hm)

/-- Inner product of `J_-^{m'} u'` and `J_-^m u` for highest-weight vectors `u', u`:
vanishes if `p' ≠ p` or `m' ≠ m`, and equals `spinNormSq (k - 2p) m * ⟨u' | u⟩` otherwise! -/
lemma inner_Jminus_pow_hw {k p p' : ℕ} (hp : 2 * p ≤ k) (hp' : 2 * p' ≤ k)
    {u u' : (Fin k → Fin 2) → ℂ}
    (hw : HasWeight p u) (hhw : (Jplus k).mulVec u = 0)
    (hw' : HasWeight p' u') (hhw' : (Jplus k).mulVec u' = 0)
    (m' m : ℕ) (hm : m ≤ k - 2 * p) :
    star ((Jminus k ^ m').mulVec u') ⬝ᵥ (Jminus k ^ m).mulVec u =
      if p' = p ∧ m' = m then (spinNormSq (k - 2 * p) m : ℂ) * (star u' ⬝ᵥ u) else 0 := by
  induction m generalizing m' with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, spinNormSq, Nat.factorial_zero, one_pow, Nat.choose_zero_right,
      mul_one, Nat.cast_one, one_mul]
    cases m' with
    | zero =>
      simp only [pow_zero, Matrix.one_mulVec, and_true]
      by_cases hpp : p' = p
      · simp [hpp]
      · simp only [hpp, ↓reduceIte]
        apply Finset.sum_eq_zero; intro x _
        by_cases hwx : hammingWeight x = p
        · simp only [Pi.star_apply]; rw [hw' x (by omega), star_zero, zero_mul]
        · rw [hw x hwx, mul_zero]
    | succ m' =>
      simp only [Nat.succ_ne_zero, and_false, ↓reduceIte]
      calc star ((Jminus k ^ (m' + 1)).mulVec u') ⬝ᵥ u
          = (star ((Jminus k ^ m').mulVec u') ᵥ* (Jminus k)ᴴ) ⬝ᵥ u := by
            rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.star_mulVec]
        _ = star ((Jminus k ^ m').mulVec u') ⬝ᵥ (Jplus k).mulVec u := by
            rw [Jminus_conjTranspose, ← Matrix.dotProduct_mulVec]
        _ = 0 := by rw [hhw, dotProduct_zero]
  | succ m ih =>
    cases m' with
    | zero =>
      simp only [pow_zero, Matrix.one_mulVec, Nat.zero_ne_add_one, and_false, ↓reduceIte]
      calc star u' ⬝ᵥ (Jminus k ^ (m + 1)).mulVec u
          = (star u' ᵥ* Jminus k) ⬝ᵥ (Jminus k ^ m).mulVec u := by
            rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = star ((Jplus k).mulVec u') ⬝ᵥ (Jminus k ^ m).mulVec u := by
            rw [← Jplus_conjTranspose, Matrix.star_mulVec]
        _ = 0 := by rw [hhw', star_zero, zero_dotProduct]
    | succ m' =>
      calc star ((Jminus k ^ (m' + 1)).mulVec u') ⬝ᵥ (Jminus k ^ (m + 1)).mulVec u
          = (star ((Jminus k ^ m').mulVec u') ᵥ* (Jminus k)ᴴ) ⬝ᵥ (Jminus k ^ (m + 1)).mulVec u := by
            rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.star_mulVec]
        _ = star ((Jminus k ^ m').mulVec u') ⬝ᵥ (Jplus k).mulVec ((Jminus k ^ (m + 1)).mulVec u) := by
            rw [Jminus_conjTranspose, ← Matrix.dotProduct_mulVec]
        _ = (((m + 1 : ℕ) : ℂ) * ((k : ℂ) - 2 * (p : ℂ) - (m : ℂ))) *
              (star ((Jminus k ^ m').mulVec u') ⬝ᵥ (Jminus k ^ m).mulVec u) := by
            rw [Jplus_Jminus_pow_hw hw hhw m, dotProduct_smul, smul_eq_mul]
        _ = if p' = p ∧ m' + 1 = m + 1 then (spinNormSq (k - 2 * p) (m + 1) : ℂ) * (star u' ⬝ᵥ u) else 0 := by
            rw [ih m' (by omega)]
            by_cases h : p' = p ∧ m' = m
            · rcases h with ⟨hp_eq, hm_eq⟩
              subst hp_eq; subst hm_eq
              simp only [and_self, ↓reduceIte]
              rw [spinNormSq_succ (k - 2 * p') m' (by omega)]
              have hsub : ((k - 2 * p' - m' : ℕ) : ℂ) = (k : ℂ) - 2 * (p' : ℂ) - (m' : ℂ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_sub hp, Nat.cast_mul, Nat.cast_ofNat]
              push_cast; rw [hsub]; ring
            · have h' : ¬ (p' = p ∧ m' + 1 = m + 1) := fun ⟨h1, h2⟩ => h ⟨h1, by omega⟩
              simp [h, h']

/-- Explicit action of any `M ∈ SpinAlg k` on a highest-weight cyclic subspace `C(u)`:
there exists an `(r + 1) × (r + 1)` matrix `C` depending ONLY on `(M, k, p)` such that
for EVERY highest-weight vector `u` of weight `p`,
`M *ᵥ (J_-^m u) = ∑ m', C m' m • (J_-^{m'} u)`. -/
theorem spinAlg_action_universal {k p : ℕ} (hp : 2 * p ≤ k)
    {M : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ} (hM : M ∈ SpinAlg k) :
    ∃ C : Matrix (Fin (k - 2 * p + 1)) (Fin (k - 2 * p + 1)) ℂ,
      ∀ (u : (Fin k → Fin 2) → ℂ), HasWeight p u → (Jplus k).mulVec u = 0 →
        ∀ m : Fin (k - 2 * p + 1),
          M.mulVec ((Jminus k ^ m.val).mulVec u) =
            ∑ m' : Fin (k - 2 * p + 1), C m' m • ((Jminus k ^ m'.val).mulVec u) := by
  let r := k - 2 * p
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hM
  · -- Generators `J_+`, `J_-`, `J_z`
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl
    · -- `J_+`
      refine ⟨Matrix.of fun m' m =>
        if m.val = m'.val + 1 then (m.val : ℂ) * ((r : ℂ) - (m'.val : ℂ)) else 0, ?_⟩
      intro u hw hhw m
      cases hm : m.val with
      | zero =>
        simp only [pow_zero, Matrix.one_mulVec, hhw]
        symm; apply Finset.sum_eq_zero; intro m' _
        simp [hm]
      | succ m0 =>
        rw [Finset.sum_eq_single ⟨m0, by omega⟩]
        · simp only [Matrix.of_apply, hm, ↓reduceIte]
          rw [Jplus_Jminus_pow_hw hw hhw m0]
          have hr : (r : ℂ) = (k : ℂ) - 2 * (p : ℂ) := by
            dsimp only [r]; rw [Nat.cast_sub hp, Nat.cast_mul, Nat.cast_ofNat]
          rw [hr]
        · intro m' _ hm'
          have hne : m.val ≠ m'.val + 1 := fun h => hm' (Fin.ext (by dsimp only; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · -- `J_-`
      refine ⟨Matrix.of fun m' m => if m'.val = m.val + 1 then 1 else 0, ?_⟩
      intro u hw hhw m
      by_cases htop : m.val + 1 < r + 1
      · rw [Finset.sum_eq_single ⟨m.val + 1, htop⟩]
        · simp [pow_succ', ← Matrix.mulVec_mulVec]
        · intro m' _ hm'
          have hne : m'.val ≠ m.val + 1 := fun h => hm' (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have htop_eq : m.val = r := by omega
        have hzero : (Jminus k).mulVec ((Jminus k ^ m.val).mulVec u) = 0 := by
          rw [Matrix.mulVec_mulVec, ← pow_succ', htop_eq]
          exact Jminus_pow_top_zero hp hw hhw
        rw [hzero]
        symm; apply Finset.sum_eq_zero; intro m' _
        have hne : m'.val ≠ m.val + 1 := by omega
        simp [hne]
    · -- `J_z`
      refine ⟨Matrix.diagonal fun m => (r : ℂ) - 2 * (m.val : ℂ), ?_⟩
      intro u hw _ m
      rw [Finset.sum_eq_single m]
      · simp only [Matrix.diagonal_apply_eq]
        rw [Jz_mulVec_of_hasWeight (Jminus_pow_hasWeight m.val hw)]
        have hr : (r : ℂ) - 2 * (m.val : ℂ) = (k : ℂ) - 2 * ((p + m.val : ℕ) : ℂ) := by
          dsimp only [r]; rw [Nat.cast_sub hp, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]; ring
        rw [hr]
      · intro m' _ hm'; simp [Matrix.diagonal_apply_ne _ hm']
      · intro h; exact absurd (Finset.mem_univ m) h
  · -- Scalar `algebraMap ℂ _ c = c • 1`
    intro c
    refine ⟨c • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ), ?_⟩
    intro u _ _ m
    rw [Finset.sum_eq_single m]
    · ext x
      simp [Algebra.algebraMap_eq_smul_one, Matrix.mulVec, dotProduct, Matrix.one_apply]
    · intro m' _ hm'; simp [Matrix.one_apply_ne hm']
    · intro h; exact absurd (Finset.mem_univ m) h
  · -- Addition
    rintro X Y _ _ ⟨CX, hCX⟩ ⟨CY, hCY⟩
    refine ⟨CX + CY, ?_⟩
    intro u hw hhw m
    rw [Matrix.add_mulVec, hCX u hw hhw m, hCY u hw hhw m, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m' _
    simp [add_smul]
  · -- Multiplication
    rintro X Y _ _ ⟨CX, hCX⟩ ⟨CY, hCY⟩
    refine ⟨CX * CY, ?_⟩
    intro u hw hhw m
    rw [← Matrix.mulVec_mulVec, hCY u hw hhw m, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, hCX u hw hhw, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m' _
    simp only [Matrix.mul_apply, Finset.sum_smul]
    apply Finset.sum_congr rfl; intro j _
    rw [mul_comm]

/-- Explicit highest-weight witness `v_p = |Ψ^-⟩^{⊗ p} ⊗ |0⟩^{⊗ (k - 2p)}` of weight `p`
with `‖v_p‖^2 = 1` (using `2^{-p/2}` normalization). -/
def singletHighestWeight (k p : ℕ) (hp : 2 * p ≤ k) : (Fin k → Fin 2) → ℂ := fun x =>
  if (∀ i : Fin p, x ⟨2 * i.val, by omega⟩ ≠ x ⟨2 * i.val + 1, by omega⟩) ∧
     (∀ j : Fin k, 2 * p ≤ j.val → x j = 0)
  then
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p *
      ∏ i : Fin p, if x ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1
  else 0

/-- Normalized singlet-Dicke basis vector `|e_{p, m}⟩ = |Ψ^-⟩^{⊗ p} ⊗ |D^r_m⟩`
expressed via `J_-^m v_p / √(spinNormSq r m)`. -/
def singletDickeVec (k p : ℕ) (hp : 2 * p ≤ k) (m : Fin (k - 2 * p + 1)) : (Fin k → Fin 2) → ℂ :=
  (((Real.sqrt (spinNormSq (k - 2 * p) m.val : ℝ)) : ℝ) : ℂ)⁻¹ •
    ((Jminus k ^ m.val).mulVec (singletHighestWeight k p hp))

lemma singletHighestWeight_hasWeight (k p : ℕ) (hp : 2 * p ≤ k) :
    HasWeight p (singletHighestWeight k p hp) := by
  intro x hwx
  unfold singletHighestWeight
  split_ifs with hc
  · exfalso; apply hwx
    rcases hc with ⟨hpairs, htail⟩
    -- Count `1`s in each pair `{2i, 2i+1}` (exactly 1 per pair) and 0 in tail!
    have hfilt : Finset.univ.filter (fun j : Fin k => x j = 1) =
        Finset.univ.image (fun i : Fin p =>
          if x ⟨2 * i.val, by omega⟩ = 1 then (⟨2 * i.val, by omega⟩ : Fin k)
          else ⟨2 * i.val + 1, by omega⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj1
        have hlt : j.val < 2 * p := by
          by_contra hge; push Not at hge
          have := htail j hge; rw [hj1] at this; exact absurd this (by decide)
        refine ⟨⟨j.val / 2, by omega⟩, ?_⟩
        by_cases hev : j.val % 2 = 0
        · have hj_eq : (⟨2 * (j.val / 2), by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
          simp [hj_eq, hj1]
        · have hj_eq : (⟨2 * (j.val / 2) + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
          have hne := hpairs ⟨j.val / 2, by omega⟩
          have h0 : x ⟨2 * (j.val / 2), by omega⟩ ≠ 1 := by
            intro h1; rw [hj_eq, hj1] at hne; exact hne h1
          simp [h0, hj_eq]
      · rintro ⟨i, rfl⟩
        by_cases h0 : x ⟨2 * i.val, by omega⟩ = 1
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          have hne := hpairs i
          have h0' : x ⟨2 * i.val, by omega⟩ = 0 := by
            generalize x ⟨2 * i.val, by omega⟩ = v at h0 ⊢; fin_cases v <;> simp_all
          generalize x ⟨2 * i.val + 1, by omega⟩ = v at hne ⊢
          fin_cases v <;> simp_all
    have hinj : Function.Injective (fun i : Fin p =>
        if x ⟨2 * i.val, by omega⟩ = 1 then (⟨2 * i.val, by omega⟩ : Fin k)
        else ⟨2 * i.val + 1, by omega⟩) := by
      intro i1 i2 h
      dsimp only at h
      split_ifs at h <;> exact Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)
    unfold hammingWeight
    rw [hfilt, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rfl

lemma singletHighestWeight_hw (k p : ℕ) (hp : 2 * p ≤ k) :
    (Jplus k).mulVec (singletHighestWeight k p hp) = 0 := by
  ext x
  simp only [Jplus, symSum1, Matrix.sum_mulVec, Finset.sum_apply, Matrix.mulVec, dotProduct,
    singleSiteOp, Matrix.of_apply, Pi.zero_apply]
  -- Each site `j` with `x j = 0` flips `x j` from `0` to `1` giving `y = update x j 1`.
  have hsite : ∀ j : Fin k,
      ∑ y : Fin k → Fin 2, (if ∀ i : Fin k, i ≠ j → x i = y i then (1 : ℂ) else 0) * sigmaPlus (x j) (y j) *
        singletHighestWeight k p hp y =
      if x j = 0 then singletHighestWeight k p hp (Function.update x j 1) else 0 := by
    intro j
    by_cases hxj : x j = 0
    · simp only [hxj, ↓reduceIte]
      rw [Finset.sum_eq_single (Function.update x j 1)]
      · have hrest : ∀ i : Fin k, i ≠ j → x i = Function.update x j 1 i := fun i hi => by simp [hi]
        rw [if_pos hrest, Function.update_self]
        have hs : sigmaPlus 0 1 = 1 := rfl
        rw [hs, one_mul, one_mul]
      · intro y _ hy
        by_cases h1 : ∀ i : Fin k, i ≠ j → x i = y i
        · have hne : y j ≠ 1 := fun h => hy (funext fun i => by
            by_cases hi : i = j
            · subst hi; simp [h]
            · simp [hi, (h1 i hi).symm])
          have hy0 : y j = 0 := by generalize y j = v at hne ⊢; fin_cases v <;> simp_all
          simp [sigmaPlus, hxj, hy0]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hxj, ↓reduceIte]
      apply Finset.sum_eq_zero; intro y _
      have hx1 : x j = 1 := by generalize x j = v at hxj ⊢; fin_cases v <;> simp_all
      have h0 : sigmaPlus (x j) (y j) = 0 := by
        generalize y j = yj; fin_cases yj <;> simp [sigmaPlus, hx1]
      simp [h0]
  have hsite' : ∀ j : Fin k,
      (singleSiteOp j sigmaPlus *ᵥ singletHighestWeight k p hp) x =
      if x j = 0 then singletHighestWeight k p hp (Function.update x j 1) else 0 := by
    intro j
    simpa only [Matrix.mulVec, dotProduct, singleSiteOp, Matrix.of_apply] using hsite j
  have hJ_eq : (Jplus k *ᵥ singletHighestWeight k p hp) x =
      ∑ j : Fin k, (singleSiteOp j sigmaPlus *ᵥ singletHighestWeight k p hp) x := by
    simp only [Jplus, symSum1, Matrix.sum_mulVec, Finset.sum_apply]
  change (Jplus k *ᵥ singletHighestWeight k p hp) x = 0
  rw [hJ_eq]
  simp_rw [hsite']
  -- Split `Fin k` into `2 * p` paired sites and `k - 2 * p` tail sites!
  -- Tail sites: `update x j 1` has `1` at `j ≥ 2p`, so `singletHighestWeight = 0`!
  -- Paired sites `{2i, 2i+1}`: if `x(2i) = x(2i+1) = 0`, the two terms cancel with opposite signs `(+1) + (-1) = 0`!
  -- Otherwise, flipping a `0` to `1` creates `(1, 1)` in that pair, giving `0`!
  have htail0 : ∀ j : Fin k, 2 * p ≤ j.val →
      (if x j = 0 then singletHighestWeight k p hp (Function.update x j 1) else 0) = 0 := by
    intro j hj
    split_ifs
    · unfold singletHighestWeight
      have hnot : ¬ (∀ m : Fin k, 2 * p ≤ m.val → Function.update x j 1 m = 0) := by
        intro h; have := h j hj; simp at this
      simp [hnot]
    · rfl
  have hpair_sum : ∑ j : Fin k, (if x j = 0 then singletHighestWeight k p hp (Function.update x j 1) else 0) =
      ∑ i : Fin p,
        ((if x ⟨2 * i.val, by omega⟩ = 0 then singletHighestWeight k p hp (Function.update x ⟨2 * i.val, by omega⟩ 1) else 0) +
         (if x ⟨2 * i.val + 1, by omega⟩ = 0 then singletHighestWeight k p hp (Function.update x ⟨2 * i.val + 1, by omega⟩ 1) else 0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j.val < 2 * p)]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.val < 2 * p),
        (if x j = 0 then singletHighestWeight k p hp (Function.update x j 1) else 0) = 0 :=
      Finset.sum_eq_zero (fun j hj => htail0 j (by have := (Finset.mem_filter.mp hj).2; omega))
    rw [h2, add_zero, Finset.sum_add_distrib]
    let e0 : Fin p ↪ Fin k := ⟨fun i => ⟨2 * i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
    let e1 : Fin p ↪ Fin k := ⟨fun i => ⟨2 * i.val + 1, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
    have hunion : Finset.univ.filter (fun j : Fin k => j.val < 2 * p) =
        Finset.univ.map e0 ∪ Finset.univ.map e1 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
      constructor
      · intro hj
        by_cases hev : j.val % 2 = 0
        · left; refine ⟨⟨j.val / 2, by omega⟩, ?_⟩
          change (⟨2 * (j.val / 2), _⟩ : Fin k) = j; exact Fin.ext (by dsimp only; omega)
        · right; refine ⟨⟨j.val / 2, by omega⟩, ?_⟩
          change (⟨2 * (j.val / 2) + 1, _⟩ : Fin k) = j; exact Fin.ext (by dsimp only; omega)
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · change 2 * i.val < 2 * p; omega
        · change 2 * i.val + 1 < 2 * p; omega
    have hdisj : Disjoint (Finset.univ.map e0) (Finset.univ.map e1) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      rcases Finset.mem_map.mp h1 with ⟨i1, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨i2, _, h⟩
      have hv : 2 * i2.val + 1 = 2 * i1.val := congrArg Fin.val h
      omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    rfl
  rw [hpair_sum]
  apply Finset.sum_eq_zero; intro i _
  let j0 : Fin k := ⟨2 * i.val, by omega⟩
  let j1 : Fin k := ⟨2 * i.val + 1, by omega⟩
  have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
  change (if x j0 = 0 then singletHighestWeight k p hp (Function.update x j0 1) else 0) +
      (if x j1 = 0 then singletHighestWeight k p hp (Function.update x j1 1) else 0) = 0
  by_cases h0 : x j0 = 0 <;> by_cases h1 : x j1 = 0
  · rw [if_pos h0, if_pos h1]
    unfold singletHighestWeight
    -- Both `update x j0 1` and `update x j1 1` satisfy the support condition iff all OTHER pairs and tail do!
    have hiff : ((∀ r : Fin p, Function.update x j0 1 ⟨2 * r.val, by omega⟩ ≠ Function.update x j0 1 ⟨2 * r.val + 1, by omega⟩) ∧
        (∀ m : Fin k, 2 * p ≤ m.val → Function.update x j0 1 m = 0)) ↔
        ((∀ r : Fin p, Function.update x j1 1 ⟨2 * r.val, by omega⟩ ≠ Function.update x j1 1 ⟨2 * r.val + 1, by omega⟩) ∧
        (∀ m : Fin k, 2 * p ≤ m.val → Function.update x j1 1 m = 0)) := by
      constructor <;> rintro ⟨hp', ht'⟩ <;> refine ⟨fun r => ?_, fun m hm => ?_⟩
      · by_cases hr : r = i
        · subst hr; simp [j0, j1, hj01, hj01.symm, h0, h1]
        · have hne0 : (⟨2 * r.val, by omega⟩ : Fin k) ≠ j0 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j0] at this; omega))
          have hne1 : (⟨2 * r.val + 1, by omega⟩ : Fin k) ≠ j0 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j0] at this; omega))
          have hne0' : (⟨2 * r.val, by omega⟩ : Fin k) ≠ j1 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j1] at this; omega))
          have hne1' : (⟨2 * r.val + 1, by omega⟩ : Fin k) ≠ j1 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j1] at this; omega))
          simpa [hne0, hne1, hne0', hne1'] using hp' r
      · have hne0 : m ≠ j0 := fun h => by have := congrArg Fin.val h; dsimp only [j0] at this; omega
        have hne1 : m ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp only [j1] at this; omega
        simpa [hne0, hne1] using ht' m hm
      · by_cases hr : r = i
        · subst hr; simp [j0, j1, hj01, hj01.symm, h0, h1]
        · have hne0 : (⟨2 * r.val, by omega⟩ : Fin k) ≠ j0 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j0] at this; omega))
          have hne1 : (⟨2 * r.val + 1, by omega⟩ : Fin k) ≠ j0 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j0] at this; omega))
          have hne0' : (⟨2 * r.val, by omega⟩ : Fin k) ≠ j1 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j1] at this; omega))
          have hne1' : (⟨2 * r.val + 1, by omega⟩ : Fin k) ≠ j1 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j1] at this; omega))
          simpa [hne0, hne1, hne0', hne1'] using hp' r
      · have hne0 : m ≠ j0 := fun h => by have := congrArg Fin.val h; dsimp only [j0] at this; omega
        have hne1 : m ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp only [j1] at this; omega
        simpa [hne0, hne1] using ht' m hm
    split_ifs with c1 c2 c2
    · -- Opposite signs at index `i`, identical everywhere else!
      rw [← mul_add]
      have hneg : (∏ r : Fin p, if Function.update x j0 1 ⟨2 * r.val, by omega⟩ = 0 then (1 : ℂ) else -1) +
          (∏ r : Fin p, if Function.update x j1 1 ⟨2 * r.val, by omega⟩ = 0 then (1 : ℂ) else -1) = 0 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest : ∏ r ∈ Finset.univ.erase i, (if Function.update x j0 1 ⟨2 * r.val, by omega⟩ = 0 then (1 : ℂ) else -1) =
            ∏ r ∈ Finset.univ.erase i, (if Function.update x j1 1 ⟨2 * r.val, by omega⟩ = 0 then (1 : ℂ) else -1) := by
          apply Finset.prod_congr rfl; intro r hr
          have hri : r ≠ i := (Finset.mem_erase.mp hr).1
          have hne0 : (⟨2 * r.val, by omega⟩ : Fin k) ≠ j0 := fun h => hri (Fin.ext (by have := congrArg Fin.val h; dsimp only [j0] at this; omega))
          have hne1 : (⟨2 * r.val, by omega⟩ : Fin k) ≠ j1 := fun h => hri (Fin.ext (by have := congrArg Fin.val h; dsimp only [j1] at this; omega))
          simp [hne0, hne1]
        rw [hrest]
        have hi0 : Function.update x j0 1 ⟨2 * i.val, by omega⟩ = 1 := by change Function.update x j0 1 j0 = 1; simp
        have hi1 : Function.update x j1 1 ⟨2 * i.val, by omega⟩ = 0 := by change Function.update x j1 1 j0 = 0; simp [hj01, h0]
        simp [hi0, hi1]
      rw [hneg, mul_zero]
    · exact absurd (hiff.mp c1) c2
    · exact absurd (hiff.mpr c2) c1
    · simp
  · rw [if_pos h0, if_neg h1, add_zero]
    unfold singletHighestWeight
    have hx1 : x j1 = 1 := by generalize x j1 = v at h1 ⊢; fin_cases v <;> simp_all
    have hnot : ¬ (∀ r : Fin p, Function.update x j0 1 ⟨2 * r.val, by omega⟩ ≠ Function.update x j0 1 ⟨2 * r.val + 1, by omega⟩) := by
      intro h; have hi := h i; change Function.update x j0 1 j0 ≠ Function.update x j0 1 j1 at hi
      simp [hj01.symm, hx1] at hi
    simp [hnot]
  · rw [if_neg h0, if_pos h1, zero_add]
    unfold singletHighestWeight
    have hx0 : x j0 = 1 := by generalize x j0 = v at h0 ⊢; fin_cases v <;> simp_all
    have hnot : ¬ (∀ r : Fin p, Function.update x j1 1 ⟨2 * r.val, by omega⟩ ≠ Function.update x j1 1 ⟨2 * r.val + 1, by omega⟩) := by
      intro h; have hi := h i; change Function.update x j1 1 j0 ≠ Function.update x j1 1 j1 at hi
      simp [hj01, hx0] at hi
    simp [hnot]
  · rw [if_neg h0, if_neg h1, add_zero]

set_option maxHeartbeats 400000 in
lemma singletHighestWeight_norm_sq (k p : ℕ) (hp : 2 * p ≤ k) :
    star (singletHighestWeight k p hp) ⬝ᵥ singletHighestWeight k p hp = 1 := by
  -- Biject support of `singletHighestWeight` with `Fin p → Fin 2` (choosing `x(2i) ∈ {0, 1}`)
  let mkX (b : Fin p → Fin 2) : Fin k → Fin 2 := fun j =>
    if h : j.val < 2 * p then
      if j.val % 2 = 0 then b ⟨j.val / 2, by omega⟩
      else if b ⟨j.val / 2, by omega⟩ = 0 then 1 else 0
    else 0
  have hinj : Function.Injective mkX := by
    intro b1 b2 h
    ext i
    have hi := congrFun h ⟨2 * i.val, by omega⟩
    have hlt : 2 * i.val < 2 * p := by omega
    have hev : (2 * i.val) % 2 = 0 := by omega
    have hdiv : (⟨2 * i.val / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
    simp only [mkX, hlt, hev, ↓reduceDIte, ↓reduceIte, hdiv] at hi
    exact congrArg Fin.val hi
  have hsupp : ∀ x : Fin k → Fin 2,
      ((∀ i : Fin p, x ⟨2 * i.val, by omega⟩ ≠ x ⟨2 * i.val + 1, by omega⟩) ∧
       (∀ j : Fin k, 2 * p ≤ j.val → x j = 0)) ↔ ∃ b : Fin p → Fin 2, mkX b = x := by
    intro x
    constructor
    · rintro ⟨hp', ht'⟩
      refine ⟨fun i => x ⟨2 * i.val, by omega⟩, ?_⟩
      funext j; dsimp only [mkX]
      split_ifs with hlt hev h0
      · have : (⟨2 * (j.val / 2), by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
        rw [this]
      · have hne := hp' ⟨j.val / 2, by omega⟩
        have h1 : (⟨2 * (j.val / 2) + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
        rw [h1] at hne
        generalize x j = v at hne ⊢; fin_cases v <;> simp_all
      · have hne := hp' ⟨j.val / 2, by omega⟩
        have h1 : (⟨2 * (j.val / 2) + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
        rw [h1] at hne
        have hx0 : x ⟨2 * (j.val / 2), by omega⟩ = 1 := by
          generalize x ⟨2 * (j.val / 2), by omega⟩ = v at h0 ⊢; fin_cases v <;> simp_all
        generalize x j = v at hne ⊢; fin_cases v <;> simp_all
      · exact (ht' j (by omega)).symm
    · rintro ⟨b, rfl⟩
      refine ⟨fun i => ?_, fun j hj => by simp [mkX, show ¬ j.val < 2 * p by omega]⟩
      have hlt0 : 2 * i.val < 2 * p := by omega
      have hlt1 : 2 * i.val + 1 < 2 * p := by omega
      have hev0 : (2 * i.val) % 2 = 0 := by omega
      have hev1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
      have hd0 : (⟨2 * i.val / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
      have hd1 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
      simp only [mkX, hlt0, hlt1, hev0, hev1, ↓reduceDIte, ↓reduceIte, hd0, hd1]
      match hbi : b i with
      | 0 => simp [hbi]
      | 1 => simp [hbi]
  simp only [dotProduct, Pi.star_apply]
  have hsum : ∑ x : Fin k → Fin 2, star (singletHighestWeight k p hp x) * singletHighestWeight k p hp x =
      ∑ b : Fin p → Fin 2, ((2 : ℂ)⁻¹ ^ p) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkX))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      apply Finset.sum_congr rfl; intro b _
      have hc : (∀ i : Fin p, mkX b ⟨2 * i.val, by omega⟩ ≠ mkX b ⟨2 * i.val + 1, by omega⟩) ∧
          (∀ j : Fin k, 2 * p ≤ j.val → mkX b j = 0) := (hsupp (mkX b)).mpr ⟨b, rfl⟩
      unfold singletHighestWeight
      rw [if_pos hc]
      simp only [star_mul', star_pow, star_prod]
      have hsign : (∏ i : Fin p, star (if mkX b ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1)) *
          (∏ i : Fin p, if mkX b ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1) = 1 := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_eq_one; intro i _; split_ifs <;> simp
      have hsq : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ p * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p = (2 : ℂ)⁻¹ ^ p := by
        rw [← mul_pow]
        congr 1
        have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
          exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
        simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
        rw [← mul_inv, h2]
      calc (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ p *
              ∏ i : Fin p, star (if mkX b ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1)) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p * ∏ i : Fin p, if mkX b ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1)
          = (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ p * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p) *
            ((∏ i : Fin p, star (if mkX b ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1)) *
             (∏ i : Fin p, if mkX b ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1)) := by ring
        _ = (2 : ℂ)⁻¹ ^ p := by rw [hsq, hsign, mul_one]
    · intro x _ hx
      have hnot : ¬ ((∀ i : Fin p, x ⟨2 * i.val, by omega⟩ ≠ x ⟨2 * i.val + 1, by omega⟩) ∧
          (∀ j : Fin k, 2 * p ≤ j.val → x j = 0)) := by
        intro hc; rcases (hsupp x).mp hc with ⟨b, rfl⟩
        exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simp [singletHighestWeight, hnot]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num

private lemma star_mulVec_Jplus_eq {k : ℕ} (v : (Fin k → Fin 2) → ℂ) :
    star v ᵥ* Jplus k = star ((Jminus k).mulVec v) := by
  rw [← Jminus_conjTranspose, Matrix.star_mulVec]

/-- **Appendix B Global `S_k`-Schur–Weyl PSD Block-Diagonalization**:
Let `M ∈ SpinAlg k` be Hermitian. If for every `p` with `2 * p ≤ k` (`r = k - 2p`), the
`(r + 1) × (r + 1)` singlet-Dicke block matrix
`(A_p)_{m', m} := ⟨e_{p, m'} | M | e_{p, m}⟩` is positive semidefinite, then `M.PosSemidef`. -/
theorem spinAlg_posSemidef_of_dickeBlocks {k : ℕ}
    (M : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ)
    (hH : M.IsHermitian) (hM : M ∈ SpinAlg k)
    (hblocks : ∀ (p : ℕ) (hp : 2 * p ≤ k),
      (Matrix.of fun m' m : Fin (k - 2 * p + 1) =>
        star (singletDickeVec k p hp m') ⬝ᵥ M.mulVec (singletDickeVec k p hp m)).PosSemidef) :
    M.PosSemidef := by
  -- Prove `∀ x, 0 ≤ star x ⬝ᵥ M.mulVec x` by showing every `x` is a finite orthogonal sum
  -- of vectors in cyclic subspaces `C(u)` (`HasWeight p u`, `J_+ u = 0`), on each of which
  -- `M` acts via the same block `A_p ⪰ 0`!
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x => ?_⟩
  -- Step 1: On any cyclic subspace `C(u)` (`HasWeight p u`, `J_+ u = 0`, `2p ≤ k`),
  -- `M` preserves `C(u)` and `0 ≤ star z ⬝ᵥ M.mulVec z` for all `z ∈ C(u)`.
  have hcyclic_psd : ∀ (p : ℕ) (hp : 2 * p ≤ k) (u : (Fin k → Fin 2) → ℂ),
      HasWeight p u → (Jplus k).mulVec u = 0 →
      ∀ c : Fin (k - 2 * p + 1) → ℂ,
        let z := ∑ m : Fin (k - 2 * p + 1), c m • ((Jminus k ^ m.val).mulVec u)
        0 ≤ star z ⬝ᵥ M.mulVec z := by
    intro p hp u hw hhw c z
    obtain ⟨C, hC⟩ := spinAlg_action_universal hp hM
    -- Relate `C` to `A_p` by evaluating on `singletHighestWeight k p hp`!
    let r := k - 2 * p
    let normF (m : Fin (r + 1)) : ℂ := ((Real.sqrt (spinNormSq r m.val : ℝ) : ℝ) : ℂ)
    have hnormF_sq : ∀ m : Fin (r + 1), normF m * normF m = (spinNormSq r m.val : ℂ) := fun m => by
      dsimp only [normF]
      exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (spinNormSq r m.val : ℝ))
    have hnormF_ne : ∀ m : Fin (r + 1), normF m ≠ 0 := fun m => by
      dsimp only [normF]
      have hpos : 0 < (spinNormSq r m.val : ℝ) := by exact_mod_cast spinNormSq_pos r m.val (by omega)
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hstar_normF : ∀ m : Fin (r + 1), star (normF m) = normF m := fun m => by simp [normF]
    have hAp_eq : ∀ m' m : Fin (r + 1),
        (star (singletDickeVec k p hp m') ⬝ᵥ M.mulVec (singletDickeVec k p hp m)) =
        normF m' * (normF m)⁻¹ * C m' m := by
      intro m' m
      unfold singletDickeVec
      rw [Matrix.mulVec_smul, hC _ (singletHighestWeight_hasWeight k p hp) (singletHighestWeight_hw k p hp) m,
          star_smul, smul_dotProduct, dotProduct_smul, dotProduct_sum]
      have hinner_s : ∀ j : Fin (r + 1),
          star ((Jminus k ^ m'.val).mulVec (singletHighestWeight k p hp)) ⬝ᵥ
            (Jminus k ^ j.val).mulVec (singletHighestWeight k p hp) =
          if p = p ∧ m'.val = j.val then (spinNormSq r j.val : ℂ) * (star (singletHighestWeight k p hp) ⬝ᵥ singletHighestWeight k p hp) else 0 :=
        fun j => inner_Jminus_pow_hw hp hp (singletHighestWeight_hasWeight k p hp) (singletHighestWeight_hw k p hp)
          (singletHighestWeight_hasWeight k p hp) (singletHighestWeight_hw k p hp) m'.val j.val (by omega)
      simp_rw [dotProduct_smul, smul_eq_mul, hinner_s]
      rw [Finset.sum_eq_single m']
      · simp only [true_and, ↓reduceIte, singletHighestWeight_norm_sq, mul_one, star_inv₀, hstar_normF]
        have hsq := hnormF_sq m'
        have hne := hnormF_ne m'
        calc (normF m')⁻¹ * ((normF m)⁻¹ * (C m' m * (spinNormSq r m'.val : ℂ)))
            = (normF m')⁻¹ * ((normF m)⁻¹ * (C m' m * (normF m' * normF m'))) := by rw [hsq]
          _ = ((normF m')⁻¹ * normF m') * (normF m' * (normF m)⁻¹ * C m' m) := by ring
          _ = normF m' * (normF m)⁻¹ * C m' m := by rw [inv_mul_cancel₀ hne, one_mul]
      · intro j _ hjm'
        have hne : m'.val ≠ j.val := fun h => hjm' (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ m') h
    -- Compute `star z ⬝ᵥ M.mulVec z = (star u ⬝ᵥ u) * (star y ⬝ᵥ A_p.mulVec y)` with `y m = normF m * c m`!
    let y : Fin (r + 1) → ℂ := fun m => normF m * c m
    have hquad : star z ⬝ᵥ M.mulVec z =
        (star u ⬝ᵥ u) * (star y ⬝ᵥ (Matrix.of fun m' m : Fin (r + 1) =>
          star (singletDickeVec k p hp m') ⬝ᵥ M.mulVec (singletDickeVec k p hp m)).mulVec y) := by
      dsimp only [z]
      rw [Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_smul, hC u hw hhw, Finset.smul_sum, smul_smul]
      simp only [star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hinner_m : ∀ (m' j : Fin (r + 1)),
          star ((Jminus k ^ m'.val).mulVec u) ⬝ᵥ (Jminus k ^ j.val).mulVec u =
          if p = p ∧ m'.val = j.val then (spinNormSq r j.val : ℂ) * (star u ⬝ᵥ u) else 0 := fun m' j =>
        inner_Jminus_pow_hw hp hp hw hhw hw hhw m'.val j.val (by omega)
      simp_rw [hinner_m]
      have hAp_mat : (Matrix.of fun m' m : Fin (r + 1) =>
          star (singletDickeVec k p hp m') ⬝ᵥ M.mulVec (singletDickeVec k p hp m)) =
          Matrix.of fun m' m : Fin (r + 1) => normF m' * (normF m)⁻¹ * C m' m := by
        ext m' m; exact hAp_eq m' m
      rw [hAp_mat]
      conv_rhs =>
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m' _
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.sum_eq_single m']
      · simp only [true_and, ↓reduceIte, Pi.star_apply, y, star_mul', hstar_normF]
        have hsq := hnormF_sq m'
        have hne := hnormF_ne m
        calc c m * C m' m * (star (c m') * ((spinNormSq r m'.val : ℂ) * (star u ⬝ᵥ u)))
            = c m * C m' m * (star (c m') * ((normF m' * normF m') * (star u ⬝ᵥ u))) := by rw [hsq]
          _ = (star u ⬝ᵥ u) * (normF m' * star (c m') * (normF m' * C m' m * c m)) * 1 := by ring
          _ = (star u ⬝ᵥ u) * (normF m' * star (c m') * (normF m' * C m' m * c m)) * ((normF m)⁻¹ * normF m) := by
              rw [inv_mul_cancel₀ hne]
          _ = (star u ⬝ᵥ u) * (normF m' * star (c m') * (normF m' * (normF m)⁻¹ * C m' m * (normF m * c m))) := by ring
      · intro j _ hjm'
        have hne : j.val ≠ m'.val := fun h => hjm' (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ m') h
    rw [hquad]
    have hu_nn : (0 : ℂ) ≤ star u ⬝ᵥ u := dotProduct_star_self_nonneg u
    exact mul_nonneg hu_nn ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hblocks p hp)).2 y)
  -- Step 2: Decompose `x` into a finite orthogonal sum of cyclic subspaces!
  -- Define `W : Submodule ℂ ((Fin k → Fin 2) → ℂ)` = span of all cyclic subspaces `C(u)`
  -- and prove by induction on dimension of `H_p` (or directly via orthogonal projection onto `W`)
  -- that `W = ⊤`!
  -- Actually, we can prove directly by strong induction on `Finset.card` / `Module.finrank` of
  -- the orthogonal complement, or even simpler: define `IsGood (v : (Fin k → Fin 2) → ℂ)` meaning
  -- `v` is a finite sum `∑_{i} z_i` where each `z_i ∈ C(u_i)` for pairwise orthogonal highest-weight `u_i`,
  -- and show the submodule `W := ⨆ (p : ℕ) (hp : 2 * p ≤ k) (u : {u // HasWeight p u ∧ (Jplus k).mulVec u = 0}), ...`
  -- equals `⊤`!
  -- Even cleaner: pick an orthonormal basis of each `H_p` using `stdOrthonormalBasis` on `EuclideanSpace ℂ`!
  -- Wait: we don't even need `EuclideanSpace`! We can do a 15-line Gram–Schmidt / strong induction on `dim`:
  -- Let `S` be any finite set of pairwise-orthogonal highest-weight vectors `{(p_i, u_i)}`,
  -- and `V(S) = ∑_i C(u_i)` (orthogonal direct sum!).
  -- Since `dim ((Fin k → Fin 2) → ℂ) = 2^k < ∞`, take a MAXIMAL finite set `S` of pairwise-orthogonal
  -- nonzero highest-weight vectors (maximal by `S.card ≤ 2^k`!).
  -- Then `V(S) = ⊤`! Because if `∃ w ≠ 0` orthogonal to `V(S)`, projecting `w` onto its minimal
  -- Hamming weight `p` gives a nonzero `u ⊥ V(S)` of weight `p` with `J_+ u = 0` (since `V(S)` is
  -- `J_+, J_-, J_z`-invariant, so `V(S)⊥` is also `J_+, J_-, J_z`-invariant!), contradicting maximality of `S`!!
  let HW := {pu : ℕ × ((Fin k → Fin 2) → ℂ) // HasWeight pu.1 pu.2 ∧ (Jplus k).mulVec pu.2 = 0 ∧ pu.2 ≠ 0}
  let OrthList (L : List HW) : Prop :=
    L.Pairwise fun a b => star a.1.2 ⬝ᵥ b.1.2 = 0
  have hOrth_le : ∀ L : List HW, OrthList L → L.length ≤ Fintype.card (Fin k → Fin 2) := by
    intro L hL
    have hli : LinearIndependent ℂ (fun i : Fin L.length => (L.get i).1.2) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hdot := congrArg (fun v => star (L.get i).1.2 ⬝ᵥ v) hg
      simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hdot
      rw [Finset.sum_eq_single i] at hdot
      · have hne : star (L.get i).1.2 ⬝ᵥ (L.get i).1.2 ≠ 0 :=
          dotProduct_star_self_ne_zero (L.get i).2.2.2
        exact (mul_eq_zero.mp hdot).resolve_right hne
      · intro j _ hji
        have hpair : star (L.get i).1.2 ⬝ᵥ (L.get j).1.2 = 0 := by
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · exact dotProduct_star_eq_zero_comm (List.pairwise_iff_get.mp hL j i hlt)
          · exact List.pairwise_iff_get.mp hL i j hgt
        rw [hpair, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hfin := hli.fintype_card_le_finrank
    simpa [Module.finrank_pi] using hfin
  -- Pick `L : List HW` with `OrthList L` of MAXIMUM length!
  have hex_max : ∃ L : List HW, OrthList L ∧ ∀ L' : List HW, OrthList L' → L'.length ≤ L.length := by
    let S : Set ℕ := {n | ∃ L : List HW, OrthList L ∧ L.length = n}
    have hne : S.Nonempty := ⟨0, [], List.Pairwise.nil, rfl⟩
    have hbdd : BddAbove S := ⟨Fintype.card (Fin k → Fin 2), fun n ⟨L, hL, hn⟩ => hn ▸ hOrth_le L hL⟩
    obtain ⟨L, hL, hlen⟩ := Nat.sSup_mem hne hbdd
    exact ⟨L, hL, fun L' hL' => hlen ▸ le_csSup hbdd ⟨L', hL', rfl⟩⟩
  obtain ⟨L, hL, hL_max⟩ := hex_max
  -- Orthogonal projection of `x` onto `V(L) = ⨁_{i : Fin L.length} C(u_i)`!
  let projElem (i : Fin L.length) : (Fin k → Fin 2) → ℂ :=
    let p := (L.get i).1.1
    let u := (L.get i).1.2
    let hp : 2 * p ≤ k := hw_two_mul_le (L.get i).2.1 (L.get i).2.2.1 (L.get i).2.2.2
    ∑ m : Fin (k - 2 * p + 1),
      ((star ((Jminus k ^ m.val).mulVec u) ⬝ᵥ x) /
        ((spinNormSq (k - 2 * p) m.val : ℂ) * (star u ⬝ᵥ u))) • ((Jminus k ^ m.val).mulVec u)
  let xProj : (Fin k → Fin 2) → ℂ := ∑ i : Fin L.length, projElem i
  let w : (Fin k → Fin 2) → ℂ := x - xProj
  -- Show `w` is orthogonal to every `(Jminus k ^ m).mulVec (L.get i).1.2`!
  have hw_orth : ∀ (i : Fin L.length) (m : ℕ),
      star ((Jminus k ^ m).mulVec (L.get i).1.2) ⬝ᵥ w = 0 := by
    intro i m
    let pi := (L.get i).1.1
    let ui := (L.get i).1.2
    have hpi : 2 * pi ≤ k := hw_two_mul_le (L.get i).2.1 (L.get i).2.2.1 (L.get i).2.2.2
    by_cases hm : m ≤ k - 2 * pi
    · dsimp only [w, xProj]
      rw [dotProduct_sub, dotProduct_sum]
      rw [Finset.sum_eq_single i]
      · dsimp only [projElem]
        rw [dotProduct_sum]
        rw [Finset.sum_eq_single ⟨m, by omega⟩]
        · rw [dotProduct_smul, smul_eq_mul,
              inner_Jminus_pow_hw hpi hpi (L.get i).2.1 (L.get i).2.2.1 (L.get i).2.1 (L.get i).2.2.1 m m hm]
          simp only [and_self, ↓reduceIte]
          have hne1 : (spinNormSq (k - 2 * pi) m : ℂ) ≠ 0 := by
            exact_mod_cast ne_of_gt (spinNormSq_pos _ m hm)
          have hne2 : star ui ⬝ᵥ ui ≠ 0 := dotProduct_star_self_ne_zero (L.get i).2.2.2
          rw [div_mul_cancel₀ _ (mul_ne_zero hne1 hne2), sub_self]
        · intro m' _ hm'
          rw [dotProduct_smul, smul_eq_mul,
              inner_Jminus_pow_hw hpi hpi (L.get i).2.1 (L.get i).2.2.1 (L.get i).2.1 (L.get i).2.2.1 m m'.val (by omega)]
          have hne : m ≠ m'.val := fun h => hm' (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hji
        dsimp only [projElem]
        rw [dotProduct_sum]
        apply Finset.sum_eq_zero; intro m' _
        have hpj : 2 * (L.get j).1.1 ≤ k := hw_two_mul_le (L.get j).2.1 (L.get j).2.2.1 (L.get j).2.2.2
        rw [dotProduct_smul, smul_eq_mul,
            inner_Jminus_pow_hw hpj hpi (L.get j).2.1 (L.get j).2.2.1 (L.get i).2.1 (L.get i).2.2.1 m m'.val (by omega)]
        have hpair : star ui ⬝ᵥ (L.get j).1.2 = 0 := by
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · exact dotProduct_star_eq_zero_comm (List.pairwise_iff_get.mp hL j i hlt)
          · exact List.pairwise_iff_get.mp hL i j hgt
        change _ * (if pi = (L.get j).1.1 ∧ m = m'.val then (spinNormSq (k - 2 * (L.get j).1.1) m'.val : ℂ) * (star ui ⬝ᵥ (L.get j).1.2) else 0) = 0
        rw [hpair]; simp
      · intro h; exact absurd (Finset.mem_univ i) h
    · -- `m ≥ k - 2 * pi + 1`, so `(Jminus k ^ m).mulVec ui = 0`!
      have h0 : (Jminus k ^ m).mulVec ui = 0 := by
        have hm' : m = (m - (k - 2 * pi + 1)) + (k - 2 * pi + 1) := by omega
        rw [hm', pow_add, ← Matrix.mulVec_mulVec, Jminus_pow_top_zero hpi (L.get i).2.1 (L.get i).2.2.1,
            Matrix.mulVec_zero]
      rw [h0, star_zero, zero_dotProduct]
  -- Prove `w = 0` by minimality of Hamming weight in `w`'s support!
  have hw_zero : w = 0 := by
    by_contra hw_ne
    -- Project `w` onto its minimal Hamming weight `p0`
    let S_wt : Finset ℕ := (Finset.univ.filter (fun a : Fin k → Fin 2 => w a ≠ 0)).image hammingWeight
    have hS_ne : S_wt.Nonempty := by
      have hex : ∃ a, w a ≠ 0 := by
        by_contra hall; push Not at hall; exact hw_ne (funext hall)
      rcases hex with ⟨a, ha⟩
      exact ⟨hammingWeight a, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)⟩
    let p0 := S_wt.min' hS_ne
    let u0 : (Fin k → Fin 2) → ℂ := fun a => if hammingWeight a = p0 then w a else 0
    have hu0_wt : HasWeight p0 u0 := fun a ha => by simp [u0, ha]
    have hu0_ne : u0 ≠ 0 := by
      have hmem := Finset.min'_mem S_wt hS_ne
      rcases Finset.mem_image.mp hmem with ⟨a, ha, hwa⟩
      intro h0
      have ha0 := congrFun h0 a
      simp only [u0, p0, hwa, ↓reduceIte, Pi.zero_apply] at ha0
      exact (Finset.mem_filter.mp ha).2 ha0
    -- `u0` is orthogonal to every `(Jminus k ^ m).mulVec u_i` (because each `J_-^m u_i` has uniform weight!)
    have hu0_orth_all : ∀ (i : Fin L.length) (m : ℕ),
        star ((Jminus k ^ m).mulVec (L.get i).1.2) ⬝ᵥ u0 = 0 := by
      intro i m
      have hwm := Jminus_pow_hasWeight m (L.get i).2.1
      by_cases heq : (L.get i).1.1 + m = p0
      · have hdot : star ((Jminus k ^ m).mulVec (L.get i).1.2) ⬝ᵥ u0 =
            star ((Jminus k ^ m).mulVec (L.get i).1.2) ⬝ᵥ w := by
          apply Finset.sum_congr rfl; intro a _
          by_cases hwa : hammingWeight a = p0
          · simp [u0, hwa]
          · simp only [Pi.star_apply]; rw [hwm a (by omega), star_zero, zero_mul, zero_mul]
        rw [hdot, hw_orth i m]
      · apply Finset.sum_eq_zero; intro a _
        by_cases hwa : hammingWeight a = p0
        · simp only [Pi.star_apply]; rw [hwm a (by omega), star_zero, zero_mul]
        · simp [u0, hwa]
    let W_orth (v : (Fin k → Fin 2) → ℂ) : Prop :=
      ∀ (i : Fin L.length) (m : ℕ), star ((Jminus k ^ m).mulVec (L.get i).1.2) ⬝ᵥ v = 0
    have hP_nonempty : ∃ n : ℕ, ∃ v : (Fin k → Fin 2) → ℂ, W_orth v ∧ HasWeight n v ∧ v ≠ 0 :=
      ⟨p0, u0, hu0_orth_all, hu0_wt, hu0_ne⟩
    classical
    let pMin := Nat.find hP_nonempty
    obtain ⟨uMin, huMin_orth, huMin_wt, huMin_ne⟩ := Nat.find_spec hP_nonempty
    have huMin_hw : (Jplus k).mulVec uMin = 0 := by
      cases hp0 : pMin with
      | zero => exact Jplus_zero_of_weight_zero (hp0 ▸ huMin_wt)
      | succ q =>
        have hJ_orth : W_orth ((Jplus k).mulVec uMin) := by
          intro i m
          calc star ((Jminus k ^ m).mulVec (L.get i).1.2) ⬝ᵥ (Jplus k).mulVec uMin
              = (star ((Jminus k ^ m).mulVec (L.get i).1.2) ᵥ* Jplus k) ⬝ᵥ uMin := by
                rw [Matrix.dotProduct_mulVec]
            _ = star ((Jminus k).mulVec ((Jminus k ^ m).mulVec (L.get i).1.2)) ⬝ᵥ uMin := by
                rw [star_mulVec_Jplus_eq]
            _ = star ((Jminus k ^ (m + 1)).mulVec (L.get i).1.2) ⬝ᵥ uMin := by
                rw [Matrix.mulVec_mulVec, ← pow_succ']
            _ = 0 := huMin_orth i (m + 1)
        have hJ_wt : HasWeight q ((Jplus k).mulVec uMin) := Jplus_hasWeight (hp0 ▸ huMin_wt)
        by_contra hne
        have hlt : q < pMin := by omega
        exact Nat.find_min hP_nonempty hlt ⟨(Jplus k).mulVec uMin, hJ_orth, hJ_wt, hne⟩
    -- Adjoin `⟨(pMin, uMin), ...⟩` to `L`, contradicting `hL_max`!
    let newHW : HW := ⟨(pMin, uMin), huMin_wt, huMin_hw, huMin_ne⟩
    have hL' : OrthList (newHW :: L) := by
      refine List.pairwise_cons.mpr ⟨?_, hL⟩
      intro b hb
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
      have h0 := huMin_orth i 0
      simp only [pow_zero, Matrix.one_mulVec] at h0
      exact dotProduct_star_eq_zero_comm h0
    have hle := hL_max (newHW :: L) hL'
    simp at hle
  -- Since `w = 0`, `x = ∑ i, projElem i`, and `projElem i` are mutually `M`-orthogonal!
  have hx_eq : x = ∑ i : Fin L.length, projElem i := by
    have : x - xProj = 0 := hw_zero
    exact sub_eq_zero.mp this
  rw [hx_eq]
  -- Each `M.mulVec (projElem j)` lies in `C(u_j)`, hence is orthogonal to `projElem i` for `i ≠ j`!
  have hM_orth : ∀ i j : Fin L.length, i ≠ j →
      star (projElem i) ⬝ᵥ M.mulVec (projElem j) = 0 := by
    intro i j hij
    have hpi : 2 * (L.get i).1.1 ≤ k := hw_two_mul_le (L.get i).2.1 (L.get i).2.2.1 (L.get i).2.2.2
    have hpj : 2 * (L.get j).1.1 ≤ k := hw_two_mul_le (L.get j).2.1 (L.get j).2.2.1 (L.get j).2.2.2
    obtain ⟨C, hC⟩ := spinAlg_action_universal hpj hM
    dsimp only [projElem]
    rw [Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, hC _ (L.get j).2.1 (L.get j).2.2.1, Finset.smul_sum, smul_smul]
    simp only [star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    apply Finset.sum_eq_zero; intro m1 _
    apply Finset.sum_eq_zero; intro m2 _
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero; intro m3 _
    apply mul_eq_zero_of_right
    rw [inner_Jminus_pow_hw hpj hpi (L.get j).2.1 (L.get j).2.2.1 (L.get i).2.1 (L.get i).2.2.1 m3.val m2.val (by omega)]
    have hpair : star (L.get i).1.2 ⬝ᵥ (L.get j).1.2 = 0 := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact List.pairwise_iff_get.mp hL i j hlt
      · exact dotProduct_star_eq_zero_comm (List.pairwise_iff_get.mp hL j i hgt)
    rw [hpair]; simp
  rw [Matrix.mulVec_sum, star_sum, sum_dotProduct]
  have hdiag : ∑ i : Fin L.length, star (projElem i) ⬝ᵥ ∑ j : Fin L.length, M.mulVec (projElem j) =
      ∑ i : Fin L.length, star (projElem i) ⬝ᵥ M.mulVec (projElem i) := by
    apply Finset.sum_congr rfl; intro i _
    rw [dotProduct_sum, Finset.sum_eq_single i]
    · intro j _ hji; exact hM_orth i j (Ne.symm hji)
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hdiag]
  exact Finset.sum_nonneg (fun i _ => hcyclic_psd _ (hw_two_mul_le (L.get i).2.1 (L.get i).2.2.1 (L.get i).2.2.2)
    _ (L.get i).2.1 (L.get i).2.2.1 _)

end

end InfoTheory.PaperProofs.AmeStatesInvariantBarriers