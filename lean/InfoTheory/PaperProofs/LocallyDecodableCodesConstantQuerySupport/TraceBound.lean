import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.TraceCount
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Convex.Jensen

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

/- Adapted from Ldc3QueryBlocklengthBoundsSupport/Degree2Cover. -/
open scoped Matrix
/-- A matrix `M : Matrix (Fin N) (Fin N) ℝ` is a signed partial permutation matrix if every
    row has at most one nonzero entry, and every entry lies in `{-1, 0, 1}`. -/
def IsSignedPartialPerm {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ u : Fin N, (∀ v : Fin N, M u v = 0) ∨
    ∃ v0 : Fin N, (M u v0 = 1 ∨ M u v0 = -1) ∧ ∀ v : Fin N, v ≠ v0 → M u v = 0

lemma isSignedPartialPerm_one {N : ℕ} : IsSignedPartialPerm (1 : Matrix (Fin N) (Fin N) ℝ) := by
  intro u; right; refine ⟨u, Or.inl (by simp), fun v hv => by simp [Matrix.one_apply_ne hv.symm]⟩

lemma isSignedPartialPerm_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsSignedPartialPerm A) (hB : IsSignedPartialPerm B) :
    IsSignedPartialPerm (A * B) := by
  intro u
  rcases hA u with hAz | ⟨v0, hv0s, hv0z⟩
  · left; intro w; simp only [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro v _; simp [hAz v]
  · rcases hB v0 with hBz | ⟨w0, hw0s, hw0z⟩
    · left; intro w; simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single v0]
      · simp [hBz w]
      · intro v _ hne; simp [hv0z v hne]
      · intro h; exact absurd (Finset.mem_univ v0) h
    · right; refine ⟨w0, ?_, ?_⟩
      · simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single v0]
        · rcases hv0s with h1 | h1 <;> rcases hw0s with h2 | h2 <;> simp [h1, h2]
        · intro v _ hne; simp [hv0z v hne]
        · intro h; exact absurd (Finset.mem_univ v0) h
      · intro w hne
        simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single v0]
        · simp [hw0z w hne]
        · intro v _ hne'; simp [hv0z v hne']
        · intro h; exact absurd (Finset.mem_univ v0) h

lemma trace_le_of_isSignedPartialPerm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsSignedPartialPerm M) : Matrix.trace M ≤ (N : ℝ) := by
  unfold Matrix.trace Matrix.diag
  calc ∑ u : Fin N, M u u
      ≤ ∑ _u : Fin N, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro u _
        rcases hM u with hz | ⟨v0, hv0s, hv0z⟩
        · rw [hz u]; norm_num
        · by_cases huv : u = v0
          · subst huv; rcases hv0s with h | h <;> linarith
          · rw [hv0z u huv]; norm_num
    _ = (N : ℝ) := by simp

def matProd {N K : ℕ} (M : Fin K → Matrix (Fin N) (Fin N) ℝ) :
    ∀ {m : ℕ}, (Fin m → Fin K) → Matrix (Fin N) (Fin N) ℝ
  | 0, _ => 1
  | _ + 1, f => matProd M (fun j => f j.castSucc) * M (f (Fin.last _))

/-- Rademacher spectral expectation bound for signed matching matrices (without Lieb concavity):
    if `M_1, ..., M_K` are real symmetric signed partial permutation matrices of size `N ≥ 2`
    (`K ≥ 1`), then `E_{b ∈ {±1}^K}[max_{x ∈ {±1}^N} (1/2) x^T (∑ b_i M_i) x] ≤ (N/2) √(2 K ln(2N))`. -/
theorem rademacher_matching_max_le {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (M : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (hsym : ∀ i : Fin K, (M i).IsHermitian)
    (hperm : ∀ i : Fin K, IsSignedPartialPerm (M i))
    (hdiag0 : ∀ i : Fin K, ∀ u : Fin N, M i u u = 0) :
    let V : (Fin K → Bool) → ℝ := fun b =>
      Finset.univ.sup' Finset.univ_nonempty fun x : Fin N → Bool =>
        (1 / 2 : ℝ) * ∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
          bitSign (x u) * M i u v * bitSign (x v)
    (∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K ≤ ((N : ℝ) / 2) * Real.sqrt (2 * (K : ℝ) * Real.log (2 * N)) := by
  intro V
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  -- Step 1: V b ≥ 0 for every b (since averaging x^T W(b) x over x ∈ {±1}^N gives tr(W(b)) = 0)
  have hV_nn : ∀ b : Fin K → Bool, 0 ≤ V b := by
    intro b
    have hsum0 : ∑ x : Fin N → Bool,
        ((1 / 2 : ℝ) * ∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
          bitSign (x u) * M i u v * bitSign (x v)) = 0 := by
      rw [← Finset.mul_sum]; apply mul_eq_zero_of_right
      rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro i _
      rw [← Finset.mul_sum]; apply mul_eq_zero_of_right
      rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro u _
      rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro v _
      by_cases huv : u = v
      · subst huv; simp [hdiag0 i u]
      · -- Flipping coordinate u negates bitSign (x u) * bitSign (x v)
        let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
          { toFun := fun x => Function.update x u (!x u)
            invFun := fun x => Function.update x u (!x u)
            left_inv := fun x => by
              ext w
              by_cases hw : w = u
              · subst hw; simp
              · simp [hw]
            right_inv := fun x => by
              ext w
              by_cases hw : w = u
              · subst hw; simp
              · simp [hw] }
        have hneg : ∑ x : Fin N → Bool, bitSign (x u) * M i u v * bitSign (x v) =
            -(∑ x : Fin N → Bool, bitSign (x u) * M i u v * bitSign (x v)) := by
          conv_lhs => rw [← Equiv.sum_comp e]
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro x _
          have hne : v ≠ u := Ne.symm huv
          simp only [e, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hne]
          cases x u <;> cases x v <;> simp [bitSign]
        linarith
    have hle : ∑ x : Fin N → Bool,
        ((1 / 2 : ℝ) * ∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
          bitSign (x u) * M i u v * bitSign (x v)) ≤ ∑ _x : Fin N → Bool, V b :=
      Finset.sum_le_sum fun x _ => Finset.le_sup' (f := fun x : Fin N → Bool =>
        (1 / 2 : ℝ) * ∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
          bitSign (x u) * M i u v * bitSign (x v)) (Finset.mem_univ x)
    rw [hsum0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  -- Step 2: Choose p = ⌊ln(2N)⌋ ≥ 1
  set L : ℝ := Real.log (2 * (N : ℝ))
  have hL_ge : 1 < L := by
    have h4 : (4 : ℝ) ≤ 2 * (N : ℝ) := by
      have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]; norm_num
      linarith [Real.log_two_gt_d9]
    exact lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) h4)
  set p : ℕ := Nat.floor L
  have hp_ge1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have hlt : L < (p : ℝ) + 1 := Nat.lt_floor_add_one L; rw [h0] at hlt; simp at hlt; linarith)
  have hp_le : (p : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hL_lt : L < (p : ℝ) + 1 := Nat.lt_floor_add_one L
  -- Step 3: For every b, V(b)^(2p) ≤ (N/2)^(2p) * tr(W(b)^(2p))
  let W (b : Fin K → Bool) : Matrix (Fin N) (Fin N) ℝ := ∑ i : Fin K, bitSign (b i) • M i
  have hW_herm : ∀ b : Fin K → Bool, (W b).IsHermitian := by
    intro b; unfold W
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro i _
    have h1 := hsym i
    rw [Matrix.conjTranspose_smul, star_trivial, h1.eq]
  have hV_pow_le_trace : ∀ b : Fin K → Bool,
      (V b) ^ (2 * p) ≤ ((N : ℝ) / 2) ^ (2 * p) * Matrix.trace ((W b) ^ (2 * p)) := by
    intro b
    have hH := hW_herm b
    -- Use spectral theorem: W b = U * diagonal (eigenvalues) * U^*
    -- So x^T W(b) x = ∑ j, λ_j * (U^T x)_j^2, and tr(W(b)^(2p)) = ∑ j, λ_j^(2p)!
    let ev := hH.eigenvalues
    let U : Matrix (Fin N) (Fin N) ℝ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    have hspec : W b = U * Matrix.diagonal ev * Uᵀ := by
      have h := hH.spectral_theorem
      simpa [U, ev, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Unitary.conjStarAlgAut_apply] using h
    have hUU : Uᵀ * U = 1 := by
      have h : star U * U = 1 := hH.eigenvectorUnitary.2.1
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hUUt : U * Uᵀ = 1 := by
      have h : U * star U = 1 := hH.eigenvectorUnitary.2.2
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hW_pow : ∀ m : ℕ, (W b) ^ m = U * Matrix.diagonal (fun j => (ev j) ^ m) * Uᵀ := by
      intro m
      induction m with
      | zero => simp [hUUt]
      | succ m ih =>
        rw [pow_succ, ih, hspec]
        calc U * Matrix.diagonal (fun j => ev j ^ m) * Uᵀ * (U * Matrix.diagonal ev * Uᵀ)
            = U * Matrix.diagonal (fun j => ev j ^ m) * (Uᵀ * U) * Matrix.diagonal ev * Uᵀ := by
              simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun j => ev j ^ m) * Matrix.diagonal ev) * Uᵀ := by
              rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun j => ev j ^ (m + 1)) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hfun : (fun i => ev i ^ m * ev i) = (fun j => ev j ^ (m + 1)) := by
                ext j; rw [pow_succ]
              rw [hfun]
    have htr_eq : Matrix.trace ((W b) ^ (2 * p)) = ∑ j : Fin N, (ev j) ^ (2 * p) := by
      rw [hW_pow (2 * p), Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    -- Bound each x ∈ {±1}^N: |x^T W(b) x| ≤ N * (∑ j, ev j ^ (2p))^(1/(2p))
    -- Equivalently, (V b)^(2p) ≤ (N/2)^(2p) * ∑ j, ev j ^ (2p)
    have hquad_le : ∀ x : Fin N → Bool,
        ((1 / 2 : ℝ) * ∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
          bitSign (x u) * M i u v * bitSign (x v)) ^ (2 * p) ≤
        ((N : ℝ) / 2) ^ (2 * p) * ∑ j : Fin N, (ev j) ^ (2 * p) := by
      intro x
      let xv : Fin N → ℝ := fun u => bitSign (x u)
      let yv : Fin N → ℝ := Uᵀ.mulVec xv
      have hy_norm : ∑ j : Fin N, (yv j) ^ 2 = (N : ℝ) := by
        have hdot : dotProduct yv yv = dotProduct xv xv := by
          simp only [yv, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
            hUUt, Matrix.one_mulVec]
        simp only [dotProduct] at hdot
        have hsq : ∑ j : Fin N, (yv j) ^ 2 = ∑ j : Fin N, yv j * yv j := by simp [sq]
        rw [hsq, hdot]
        have h1 : ∀ u : Fin N, xv u * xv u = 1 := fun u => by
          simp only [xv]; cases x u <;> simp [bitSign]
        simp [h1]
      have hq_eq : (∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
            bitSign (x u) * M i u v * bitSign (x v)) =
          ∑ j : Fin N, ev j * (yv j) ^ 2 := by
        have h1 : (∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
              bitSign (x u) * M i u v * bitSign (x v)) =
            dotProduct xv ((W b).mulVec xv) := by
          have hrhs : dotProduct xv ((W b).mulVec xv) =
              ∑ u : Fin N, ∑ v : Fin N, ∑ i : Fin K, bitSign (x u) * (bitSign (b i) * M i u v) * bitSign (x v) := by
            simp only [dotProduct, Matrix.mulVec, W, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, xv]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
          rw [hrhs]
          have hlhs : (∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N, bitSign (x u) * M i u v * bitSign (x v)) =
              ∑ i : Fin K, ∑ u : Fin N, ∑ v : Fin N, bitSign (x u) * (bitSign (b i) * M i u v) * bitSign (x v) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
          rw [hlhs, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_comm]
        rw [h1, hspec]
        have hstep : dotProduct xv ((U * Matrix.diagonal ev * Uᵀ).mulVec xv) =
            dotProduct yv ((Matrix.diagonal ev).mulVec yv) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
        rw [hstep]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hq_eq]
      -- Now ((1/2) ∑ j, ev j * yv j ^ 2)^(2p) ≤ (N/2)^(2p) * ∑ j, ev j ^ (2p)
      -- By |ev j| ≤ M_ev := (∑ j, ev j^(2p))^(1/(2p)) or directly:
      -- |∑ j, ev j * yv j ^ 2| ≤ (∑ j, yv j ^ 2) * max_j |ev j| = N * max_j |ev j|!
      have hmax_ex : ∃ j0 : Fin N, ∀ j : Fin N, |ev j| ≤ |ev j0| := by
        have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
        obtain ⟨j0, _, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => |ev j|) hne
        exact ⟨j0, fun j => hj0 j (Finset.mem_univ j)⟩
      rcases hmax_ex with ⟨j0, hj0⟩
      have habs : |(1 / 2 : ℝ) * ∑ j : Fin N, ev j * (yv j) ^ 2| ≤ ((N : ℝ) / 2) * |ev j0| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        calc (1 / 2 : ℝ) * |∑ j : Fin N, ev j * (yv j) ^ 2|
            ≤ (1 / 2 : ℝ) * ∑ j : Fin N, |ev j * (yv j) ^ 2| := by
              gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ (1 / 2 : ℝ) * ∑ j : Fin N, |ev j0| * (yv j) ^ 2 := by
              gcongr with j _
              rw [abs_mul, abs_of_nonneg (sq_nonneg (yv j))]
              exact mul_le_mul_of_nonneg_right (hj0 j) (sq_nonneg (yv j))
          _ = ((N : ℝ) / 2) * |ev j0| := by rw [← Finset.mul_sum, hy_norm]; ring
      have heven : ∀ r : ℝ, r ^ (2 * p) = |r| ^ (2 * p) := fun r => by
        rw [pow_mul, pow_mul, sq_abs]
      calc ((1 / 2 : ℝ) * ∑ j : Fin N, ev j * (yv j) ^ 2) ^ (2 * p)
          = |(1 / 2 : ℝ) * ∑ j : Fin N, ev j * (yv j) ^ 2| ^ (2 * p) := heven _
        _ ≤ (((N : ℝ) / 2) * |ev j0|) ^ (2 * p) :=
            pow_le_pow_left₀ (abs_nonneg _) habs (2 * p)
        _ = ((N : ℝ) / 2) ^ (2 * p) * (ev j0) ^ (2 * p) := by rw [mul_pow, ← heven]
        _ ≤ ((N : ℝ) / 2) ^ (2 * p) * ∑ j : Fin N, (ev j) ^ (2 * p) := by
            gcongr
            exact Finset.single_le_sum (f := fun j => (ev j) ^ (2 * p))
              (fun j _ => by rw [pow_mul]; positivity) (Finset.mem_univ j0)
    -- V b is the sup over Fin N → Bool, so V b = val(x0) for some x0
    obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun x : Fin N → Bool =>
        (1 / 2 : ℝ) * ∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
          bitSign (x u) * M i u v * bitSign (x v))
    rw [htr_eq]
    have hVeq : V b = (1 / 2 : ℝ) * ∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
        bitSign (x0 u) * M i u v * bitSign (x0 v) := hx0
    rw [hVeq]
    exact hquad_le x0
  -- Step 4: E_unif[tr(W(b)^(2p))] ≤ N * (2p - 1)!! * K^p
  have hE_trace : (∑ b : Fin K → Bool, Matrix.trace ((W b) ^ (2 * p))) / (2 : ℝ) ^ K ≤
      (N : ℝ) * (oddDoubleFact p : ℝ) * (K : ℝ) ^ p := by
    have hprod_perm : ∀ (m : ℕ) (f : Fin m → Fin K), IsSignedPartialPerm (matProd M f) := by
      intro m
      induction m with
      | zero => intro _; exact isSignedPartialPerm_one
      | succ m ih => intro f; exact isSignedPartialPerm_mul (ih _) (hperm _)
    have hW_expand : ∀ (m : ℕ) (b : Fin K → Bool),
        (W b) ^ m = ∑ f : Fin m → Fin K, (∏ j : Fin m, bitSign (b (f j))) • matProd M f := by
      intro m b
      induction m with
      | zero => simp [matProd]
      | succ m ih =>
        rw [pow_succ, ih]
        simp only [W, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        let e : ((Fin m → Fin K) × Fin K) ≃ (Fin (m + 1) → Fin K) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun f => (fun j => f j.castSucc, f (Fin.last m))
            left_inv := fun ⟨g, a⟩ => by ext j <;> simp [Fin.snoc]
            right_inv := fun f => by ext j; refine Fin.lastCases ?_ ?_ j <;> simp [Fin.snoc] }
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun p : (Fin m → Fin K) × Fin K =>
          (bitSign (b p.2) * ∏ j : Fin m, bitSign (b (p.1 j))) • (matProd M p.1 * M p.2)),
          Fintype.sum_equiv e]
        rintro ⟨g, a⟩
        simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          matProd, mul_comm]
    have htr_expand : ∀ b : Fin K → Bool,
        Matrix.trace ((W b) ^ (2 * p)) =
        ∑ f : Fin (2 * p) → Fin K, (∏ j : Fin (2 * p), bitSign (b (f j))) * Matrix.trace (matProd M f) := by
      intro b
      rw [hW_expand (2 * p) b, Matrix.trace_sum]
      apply Finset.sum_congr rfl; intro f _; simp [Matrix.trace_smul, smul_eq_mul]
    simp_rw [htr_expand]
    rw [Finset.sum_comm, Finset.sum_div]
    -- For each f : Fin (2p) → Fin K, average of ∏ j, bitSign (b (f j)) is 1 if all mults even, else 0!
    have hrad : ∀ f : Fin (2 * p) → Fin K,
        (∑ b : Fin K → Bool, ∏ j : Fin (2 * p), bitSign (b (f j))) / (2 : ℝ) ^ K =
        if ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card % 2 = 0 then 1 else 0 := by
      intro f
      have hgroup : ∀ b : Fin K → Bool,
          ∏ j : Fin (2 * p), bitSign (b (f j)) =
          ∏ a : Fin K, (bitSign (b a)) ^ (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card := by
        intro b
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.prod_congr rfl; intro a _
        have hc : ∀ j ∈ Finset.univ.filter (fun j => f j = a), bitSign (b (f j)) = bitSign (b a) :=
          fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        rw [Finset.prod_congr rfl hc, Finset.prod_const]
      simp_rw [hgroup]
      rw [← Fintype.prod_sum (fun a x => (bitSign x) ^ (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card)]
      split_ifs with hev
      · have hprod2 : ∏ a : Fin K, ∑ x : Bool, (bitSign x) ^ (Finset.univ.filter fun j => f j = a).card =
            (2 : ℝ) ^ K := by
          have h1 : ∀ a : Fin K,
              ∑ x : Bool, (bitSign x) ^ (Finset.univ.filter fun j => f j = a).card = 2 := by
            intro a; rw [Fintype.sum_bool, bitSign_true, bitSign_false, one_pow]
            have he := hev a
            obtain ⟨q, hq⟩ : ∃ q, (Finset.univ.filter fun j => f j = a).card = 2 * q :=
              ⟨(Finset.univ.filter fun j => f j = a).card / 2, by omega⟩
            rw [hq, pow_mul]; norm_num
          rw [Finset.prod_congr rfl (fun a _ => h1 a), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod2, div_self (by positivity)]
      · push Not at hev
        rcases hev with ⟨a, hodd⟩
        have hzero : ∑ x : Bool, (bitSign x) ^ (Finset.univ.filter fun j => f j = a).card = 0 := by
          rw [Fintype.sum_bool, bitSign_true, bitSign_false, one_pow]
          obtain ⟨q, hq⟩ : ∃ q, (Finset.univ.filter fun j => f j = a).card = 2 * q + 1 :=
            ⟨(Finset.univ.filter fun j => f j = a).card / 2, by omega⟩
          rw [hq, pow_succ, pow_mul]; norm_num
        rw [Finset.prod_eq_zero (Finset.mem_univ a) hzero, zero_div]
    have hsum_f : ∑ f : Fin (2 * p) → Fin K,
        (∑ b : Fin K → Bool, (∏ j : Fin (2 * p), bitSign (b (f j))) * Matrix.trace (matProd M f)) / (2 : ℝ) ^ K =
        ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → Fin K =>
          ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card % 2 = 0),
          Matrix.trace (matProd M f) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro f _
      rw [← Finset.sum_mul, mul_div_right_comm, hrad f]
      split_ifs <;> simp
    rw [hsum_f]
    calc ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → Fin K =>
            ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card % 2 = 0),
            Matrix.trace (matProd M f)
        ≤ ∑ _f ∈ Finset.univ.filter (fun f : Fin (2 * p) → Fin K =>
            ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card % 2 = 0), (N : ℝ) :=
          Finset.sum_le_sum fun f _ => trace_le_of_isSignedPartialPerm (hprod_perm (2 * p) f)
      _ = ((Finset.univ.filter fun f : Fin (2 * p) → Fin K =>
            ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card % 2 = 0).card : ℝ) * (N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((oddDoubleFact p * K ^ p : ℕ) : ℝ) * (N : ℝ) := by
          gcongr; exact_mod_cast card_even_mult_tuples_le K p
      _ = (N : ℝ) * (oddDoubleFact p : ℝ) * (K : ℝ) ^ p := by push_cast; ring
  -- Step 5: Jensen (E[V])^(2p) ≤ E[V^(2p)] ≤ (N/2)^(2p) * N * (2p-1)!! * K^p ≤ ((N/2) √(2 K L))^(2p)
  have hjensen : ((∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K) ^ (2 * p) ≤
      (∑ b : Fin K → Bool, (V b) ^ (2 * p)) / (2 : ℝ) ^ K := by
    have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => t ^ (2 * p)) := convexOn_pow (2 * p)
    have h := hconv.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin K → Bool => (1 : ℝ) / (2 : ℝ) ^ K) (p := V)
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                div_self (by positivity : (2 : ℝ) ^ K ≠ 0)])
      (fun b _ => hV_nn b)
    simp only [smul_eq_mul, one_div] at h
    have h1 : ∑ b : Fin K → Bool, ((2 : ℝ) ^ K)⁻¹ * V b = (∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K := by
      rw [← Finset.mul_sum, div_eq_inv_mul]
    have h2 : ∑ b : Fin K → Bool, ((2 : ℝ) ^ K)⁻¹ * (V b) ^ (2 * p) =
        (∑ b : Fin K → Bool, (V b) ^ (2 * p)) / (2 : ℝ) ^ K := by
      rw [← Finset.mul_sum, div_eq_inv_mul]
    rwa [h1, h2] at h
  have hEV_pow : (∑ b : Fin K → Bool, (V b) ^ (2 * p)) / (2 : ℝ) ^ K ≤
      ((N : ℝ) / 2) ^ (2 * p) * ((N : ℝ) * (oddDoubleFact p : ℝ) * (K : ℝ) ^ p) := by
    calc (∑ b : Fin K → Bool, (V b) ^ (2 * p)) / (2 : ℝ) ^ K
        ≤ (∑ b : Fin K → Bool, ((N : ℝ) / 2) ^ (2 * p) * Matrix.trace ((W b) ^ (2 * p))) / (2 : ℝ) ^ K := by
          gcongr with b _; exact hV_pow_le_trace b
      _ = ((N : ℝ) / 2) ^ (2 * p) * ((∑ b : Fin K → Bool, Matrix.trace ((W b) ^ (2 * p))) / (2 : ℝ) ^ K) := by
          rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ ((N : ℝ) / 2) ^ (2 * p) * ((N : ℝ) * (oddDoubleFact p : ℝ) * (K : ℝ) ^ p) := by
          gcongr
  -- Key numerical inequality: N * (2p - 1)!! ≤ (2 L)^p
  have hnum : (N : ℝ) * (oddDoubleFact p : ℝ) ≤ (2 * L) ^ p := by
    set x : ℝ := L - (p : ℝ)
    have hx0 : 0 ≤ x := by linarith
    have hx1 : x ≤ 1 := by linarith
    have h2N : (2 : ℝ) * (N : ℝ) = Real.exp L := (Real.exp_log (by positivity)).symm
    have hN_eq : (N : ℝ) = Real.exp L / 2 := by linarith
    have hstirl := oddDoubleFact_le_stirling hp_ge1
    have hexp_split : Real.exp L = Real.exp p * Real.exp x := by
      have : L = (p : ℝ) + x := by simp [x]
      rw [this, Real.exp_add]
    have hexp_p : Real.exp p = (Real.exp 1) ^ p := by rw [← Real.exp_nat_mul, mul_one]
    have hbern : 1 + x ≤ (1 + x / (p : ℝ)) ^ p := by
      have h1 := one_add_mul_le_pow (a := x / (p : ℝ)) (by linarith [div_nonneg hx0 (Nat.cast_nonneg p)]) p
      have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm : (p : ℝ) * (x / (p : ℝ)) = x := mul_div_cancel₀ x hpne
      linarith
    have hkey : Real.exp x / Real.sqrt 2 ≤ (1 + x / (p : ℝ)) ^ p := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      calc Real.exp x ≤ Real.sqrt 2 * (1 + x) := exp_le_sqrt_two_mul_one_add hx0 hx1
        _ ≤ Real.sqrt 2 * (1 + x / (p : ℝ)) ^ p := by gcongr
        _ = (1 + x / (p : ℝ)) ^ p * Real.sqrt 2 := mul_comm _ _
    have h2L : (2 * L) ^ p = (2 * (p : ℝ)) ^ p * (1 + x / (p : ℝ)) ^ p := by
      rw [← mul_pow]
      congr 1
      have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [x]; field_simp [hpne]; ring
    calc (N : ℝ) * (oddDoubleFact p : ℝ)
        ≤ (Real.exp L / 2) * (Real.sqrt 2 * (2 * (p : ℝ) / Real.exp 1) ^ p) := by
          rw [hN_eq]; gcongr
      _ = (Real.exp x / Real.sqrt 2) * (2 * (p : ℝ)) ^ p := by
          rw [hexp_split, hexp_p, div_pow]
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hep_ne : (Real.exp 1) ^ p ≠ 0 := by positivity
          have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hep_ne, hsq2_ne]
          nlinarith
      _ ≤ (1 + x / (p : ℝ)) ^ p * (2 * (p : ℝ)) ^ p := by gcongr
      _ = (2 * L) ^ p := by rw [h2L, mul_comm]
  have hrhs_pow : (((N : ℝ) / 2) * Real.sqrt (2 * (K : ℝ) * L)) ^ (2 * p) =
      ((N : ℝ) / 2) ^ (2 * p) * ((2 * L) ^ p * (K : ℝ) ^ p) := by
    rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]
    congr 1; rw [← mul_pow]; congr 1; ring
  have hpow_le : ((∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K) ^ (2 * p) ≤
      (((N : ℝ) / 2) * Real.sqrt (2 * (K : ℝ) * L)) ^ (2 * p) := by
    calc ((∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K) ^ (2 * p)
        ≤ (∑ b : Fin K → Bool, (V b) ^ (2 * p)) / (2 : ℝ) ^ K := hjensen
      _ ≤ ((N : ℝ) / 2) ^ (2 * p) * ((N : ℝ) * (oddDoubleFact p : ℝ) * (K : ℝ) ^ p) := hEV_pow
      _ ≤ ((N : ℝ) / 2) ^ (2 * p) * ((2 * L) ^ p * (K : ℝ) ^ p) := by gcongr
      _ = (((N : ℝ) / 2) * Real.sqrt (2 * (K : ℝ) * L)) ^ (2 * p) := hrhs_pow.symm
  have hlhs_nn : 0 ≤ (∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K :=
    div_nonneg (Finset.sum_nonneg fun b _ => hV_nn b) (by positivity)
  have hrhs_nn : 0 ≤ ((N : ℝ) / 2) * Real.sqrt (2 * (K : ℝ) * L) := by positivity
  by_contra hgt
  push Not at hgt
  have hlt_pow : (((N : ℝ) / 2) * Real.sqrt (2 * (K : ℝ) * L)) ^ (2 * p) <
      ((∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K) ^ (2 * p) :=
    pow_lt_pow_left₀ hgt hrhs_nn (by omega)
  linarith

open Lean in
run_cmd do
  for nm in #[``isSignedPartialPerm_one, ``isSignedPartialPerm_mul, ``trace_le_of_isSignedPartialPerm, ``rademacher_matching_max_le] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
