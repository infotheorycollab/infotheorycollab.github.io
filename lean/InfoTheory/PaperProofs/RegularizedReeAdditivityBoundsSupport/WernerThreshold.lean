import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.Peeling
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.PeelingExamples
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.WernerDomination

/-!
# Sharp Werner Peeling Bound and Exact Single-Copy Threshold (Theorem 3)

Formalizes Theorem 3 (`thm:werner`) of `regularized-ree-additivity-bounds`:
- Part (a): Admissibility of `K_t = I - t F` for `0 ≤ t ≤ 1 / (d - 1)` (`t < 1`) and
  single-copy / regularized peeling bounds `E_R(z) ≥ E_R(s) + L(x)` and `E_R^∞(z) ≥ E_R^∞(s) + L(x)`
  whenever `z_{AB} = W_x`.
- Part (b): Exact single-copy value `E_R(W_x) = 1 - h_2(p)`, sharpness
  `E_R(W_x ⊗ W_1) = 1 + L(x)` via the finite monomial-group separable state `monMat d`,
  strict gap `L(x) < E_R(W_x)` for `x > 1 / (d - 1)`, exact single-copy additivity threshold
  `x ≤ 1 / (d - 1)`, and regularized additivity `E_R^∞(W_x ⊗ ω) = E_R^∞(W_x) + E_R^∞(ω)` for `x ≤ 1 / (d - 1)`.
- Part (c): Weak additivity `E_R(W_x^{⊗n}) = n E_R(W_x)` for `x ≤ 2 / d` via `K_x^Γ = I - x d Φ_d`,
  yielding the weak-vs-strong single-copy additivity separation on `(1 / (d - 1), 2 / d]` for all `d ≥ 3`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

section WernerThreshold

/-! ### Part 1: Basic algebraic properties of `swapOp`, `antisymProj`, `symProj`, `wernerState`, `wernerK` -/

lemma swapOp_isHermitian (A : Type*) [Fintype A] [DecidableEq A] :
    (swapOp A).IsHermitian := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.conjTranspose_apply, swapOp, Matrix.of_apply]
  by_cases h : a₁ = b₂ ∧ b₁ = a₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (a₂ = b₁ ∧ b₂ = a₁) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
    simp [h, h']

lemma swapOp_transpose (A : Type*) [Fintype A] [DecidableEq A] :
    (swapOp A)ᵀ = swapOp A := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.transpose_apply, swapOp, Matrix.of_apply]
  by_cases h : a₁ = b₂ ∧ b₁ = a₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (a₂ = b₁ ∧ b₂ = a₁) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
    simp [h, h']

lemma swapOp_mul_self (A : Type*) [Fintype A] [DecidableEq A] :
    swapOp A * swapOp A = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, swapOp, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b₁]
  · rw [Finset.sum_eq_single a₁]
    · by_cases h : a₁ = a₂ ∧ b₁ = b₂
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (b₁ = b₂ ∧ a₁ = a₂) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
        simp [h, h']
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma swapOp_trace (d : ℕ) : (swapOp (Fin d)).trace = (d : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, swapOp, Matrix.of_apply, Fintype.sum_prod_type]
  have h1 : ∀ a : Fin d, (∑ b : Fin d, if a = b ∧ b = a then (1 : ℂ) else 0) = 1 := fun a => by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp [h1]

lemma swapOp_unitary_conj {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix A A ℂ) (hU : U * Uᴴ = 1) :
    kron U U * swapOp A * (kron U U)ᴴ = swapOp A := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, kron, Matrix.kroneckerMap_apply, swapOp, Matrix.of_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have hinner : ∀ x y : A,
      (∑ p : A, ∑ q : A, U a₁ p * U b₁ q * (if p = y ∧ q = x then (1 : ℂ) else 0)) = U a₁ y * U b₁ x := by
    intro x y
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro q _ hq; simp [hq]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro p _ hp; refine Finset.sum_eq_zero fun q _ => by simp [hp]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hinner]
  have hfactor : (∑ x : A, ∑ y : A, U a₁ y * U b₁ x * (star (U a₂ x) * star (U b₂ y))) =
      (∑ y : A, U a₁ y * star (U b₂ y)) * (∑ x : A, U b₁ x * star (U a₂ x)) := by
    rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hrew : (∑ x : A, ∑ y : A, U a₁ y * U b₁ x * (star (U a₂ x) * star (U b₂ y))) =
      (∑ x : A, ∑ y : A, (U a₁ y * U b₁ x) * star (U a₂ x * U b₂ y)) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [star_mul']
  rw [← hrew, hfactor]
  have h1 : (∑ y : A, U a₁ y * star (U b₂ y)) = if a₁ = b₂ then 1 else 0 := by
    have h := congrFun (congrFun hU a₁) b₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have h2 : (∑ x : A, U b₁ x * star (U a₂ x)) = if b₁ = a₂ then 1 else 0 := by
    have h := congrFun (congrFun hU b₁) a₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  rw [h1, h2]
  by_cases ha : a₁ = b₂ <;> by_cases hb : b₁ = a₂ <;> simp [ha, hb]

lemma antisymProj_isHermitian (d : ℕ) : (antisymProj d).IsHermitian := by
  unfold antisymProj
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, (swapOp_isHermitian _).eq, Complex.star_def, Complex.conj_ofReal]

lemma symProj_isHermitian (d : ℕ) : (symProj d).IsHermitian := by
  unfold symProj
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, (swapOp_isHermitian _).eq, Complex.star_def, Complex.conj_ofReal]

lemma antisymProj_idem (d : ℕ) : antisymProj d * antisymProj d = antisymProj d := by
  unfold antisymProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h1 : (1 - swapOp (Fin d)) * (1 - swapOp (Fin d)) = (2 : ℂ) • (1 - swapOp (Fin d)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, swapOp_mul_self]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h1, smul_smul]; norm_num

lemma symProj_idem (d : ℕ) : symProj d * symProj d = symProj d := by
  unfold symProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h1 : (1 + swapOp (Fin d)) * (1 + swapOp (Fin d)) = (2 : ℂ) • (1 + swapOp (Fin d)) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, swapOp_mul_self]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h1, smul_smul]; norm_num

lemma antisymProj_add_symProj (d : ℕ) : antisymProj d + symProj d = 1 := by
  ext i j; simp only [antisymProj, symProj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]; push_cast; ring

lemma antisymProj_mul_symProj (d : ℕ) : antisymProj d * symProj d = 0 := by
  unfold antisymProj symProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h1 : (1 - swapOp (Fin d)) * (1 + swapOp (Fin d)) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, swapOp_mul_self]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply]; ring
  rw [h1, smul_zero]

lemma symProj_mul_antisymProj (d : ℕ) : symProj d * antisymProj d = 0 := by
  have h := congrArg Matrix.conjTranspose (antisymProj_mul_symProj d)
  simpa [Matrix.conjTranspose_mul, (antisymProj_isHermitian d).eq, (symProj_isHermitian d).eq] using h

lemma antisymProj_posSemidef (d : ℕ) : (antisymProj d).PosSemidef := by
  have h : antisymProj d = (antisymProj d)ᴴ * antisymProj d := by
    rw [(antisymProj_isHermitian d).eq, antisymProj_idem]
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _

lemma symProj_posSemidef (d : ℕ) : (symProj d).PosSemidef := by
  have h : symProj d = (symProj d)ᴴ * symProj d := by
    rw [(symProj_isHermitian d).eq, symProj_idem]
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _

lemma antisymProj_trace (d : ℕ) (hd : 1 ≤ d) :
    (antisymProj d).trace = ((((d * (d - 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ) := by
  unfold antisymProj
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, swapOp_trace, Fintype.card_prod,
    Fintype.card_fin]
  have hnat : ((d * (d - 1) : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]
  rw [hnat]; simp only [smul_eq_mul]; push_cast; ring

lemma symProj_trace (d : ℕ) :
    (symProj d).trace = ((((d * (d + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ) := by
  unfold symProj
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, swapOp_trace, Fintype.card_prod,
    Fintype.card_fin]
  have hnat : ((d * (d + 1) : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) + 1) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [hnat]; simp only [smul_eq_mul]; push_cast; ring

lemma wernerState_isDensityMatrix {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    IsDensityMatrix (wernerState d x) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hdm_pos : (0 : ℝ) < ((d * (d - 1) : ℕ) : ℝ) / 2 := by
    have : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
    positivity
  have hdp_pos : (0 : ℝ) < ((d * (d + 1) : ℕ) : ℝ) / 2 := by
    have : 0 < d * (d + 1) := Nat.mul_pos (by omega) (by omega)
    positivity
  refine ⟨?_, ?_⟩
  · unfold wernerState
    refine Matrix.PosSemidef.add ?_ ?_
    · exact (antisymProj_posSemidef d).smul (Complex.zero_le_real.mpr (div_nonneg (by linarith) hdm_pos.le))
    · exact (symProj_posSemidef d).smul (Complex.zero_le_real.mpr (div_nonneg (by linarith) hdp_pos.le))
  · unfold wernerState
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      antisymProj_trace d (by omega), symProj_trace d]
    simp only [smul_eq_mul, ← Complex.ofReal_mul]
    rw [div_mul_cancel₀ _ hdm_pos.ne', div_mul_cancel₀ _ hdp_pos.ne']
    push_cast; ring

lemma wernerK_eq_proj (d : ℕ) (t : ℝ) :
    wernerK d t = ((1 + t : ℝ) : ℂ) • antisymProj d + ((1 - t : ℝ) : ℂ) • symProj d := by
  ext i j
  simp only [wernerK, antisymProj, symProj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  push_cast; ring

lemma wernerK_transpose (d : ℕ) (t : ℝ) : (wernerK d t)ᵀ = wernerK d t := by
  unfold wernerK
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, swapOp_transpose]

lemma wernerK_isStrictlyPos (d : ℕ) {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    IsStrictlyPos (wernerK d t) := by
  have hK : wernerK d t = ((1 + t : ℝ) : ℂ) • antisymProj d + ((1 - t : ℝ) : ℂ) • symProj d :=
    wernerK_eq_proj d t
  have hmin : 0 < min (1 + t) (1 - t) := lt_min (by linarith) (by linarith)
  have hsub : wernerK d t =
      (((1 + t - min (1 + t) (1 - t) : ℝ) : ℂ) • antisymProj d +
       ((1 - t - min (1 + t) (1 - t) : ℝ) : ℂ) • symProj d) +
      ((min (1 + t) (1 - t) : ℝ) : ℂ) • 1 := by
    rw [hK, ← antisymProj_add_symProj d, smul_add]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  rw [hsub]
  exact posSemidef_add_smul_one_strictlyPos
    (((antisymProj_posSemidef d).smul (Complex.zero_le_real.mpr (by linarith [min_le_left (1 + t) (1 - t)]))).add
      ((symProj_posSemidef d).smul (Complex.zero_le_real.mpr (by linarith [min_le_right (1 + t) (1 - t)]))))
    hmin

lemma trace_wernerState_mul_matLog_wernerK {d : ℕ} (hd : 2 ≤ d) (x : ℝ) {t : ℝ}
    (ht0 : -1 < t) (ht1 : t < 1) :
    (wernerState d x * matLog (wernerK d t)).trace.re =
      ((1 + x) / 2) * log2 (1 + t) + (1 - (1 + x) / 2) * log2 (1 - t) := by
  have hlog : matLog (wernerK d t) =
      ((log2 (1 + t) : ℝ) : ℂ) • antisymProj d + ((log2 (1 - t) : ℝ) : ℂ) • symProj d := by
    rw [wernerK_eq_proj d t]
    have hsym : symProj d = 1 - antisymProj d := by
      rw [← antisymProj_add_symProj d]; abel
    rw [hsym]
    exact matLog_two_proj (antisymProj_isHermitian d) (antisymProj_idem d) (by linarith) (by linarith)
  rw [hlog]
  unfold wernerState
  have hdm_pos : (0 : ℝ) < ((d * (d - 1) : ℕ) : ℝ) / 2 := by
    have : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
    positivity
  have hdp_pos : (0 : ℝ) < ((d * (d + 1) : ℕ) : ℝ) / 2 := by
    have : 0 < d * (d + 1) := Nat.mul_pos (by omega) (by omega)
    positivity
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    antisymProj_idem, antisymProj_mul_symProj, symProj_mul_antisymProj, symProj_idem,
    smul_zero, smul_zero, smul_zero, smul_zero, add_zero, zero_add,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    antisymProj_trace d (by omega), symProj_trace d]
  simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [mul_comm (log2 (1 + t)), ← mul_assoc, div_mul_cancel₀ _ hdm_pos.ne',
      mul_comm (log2 (1 - t)), ← mul_assoc, div_mul_cancel₀ _ hdp_pos.ne']

/-! ### Part 2: Admissibility of `wernerK d t` and Theorem 3(a) -/

/-- Local filtering `(VA ⊗ VB) M (VA ⊗ VB)ᴴ` preserves `ConeSEP`. -/
lemma kron_conj_mem_coneSEP {A B A' B' : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (VA : Matrix A' A ℂ) (VB : Matrix B' B ℂ)
    {M : Matrix (A × B) (A × B) ℂ} (hM : M ∈ ConeSEP A B) :
    kron VA VB * M * (kron VA VB)ᴴ ∈ ConeSEP A' B' := by
  rcases hM with ⟨m, c, u, v, hc, rfl⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_mem_coneSEP Finset.univ _ fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  refine smul_mem_coneSEP ?_ (hc k)
  have heq : kron VA VB * kron (outerProd (u k)) (outerProd (v k)) * (kron VA VB)ᴴ =
      kron (VA * outerProd (u k) * VAᴴ) (VB * outerProd (v k) * VBᴴ) := by
    rw [kron_conjTranspose, kron_mul, kron_mul]
  rw [heq]
  exact kron_mem_coneSEP ((outerProd_posSemidef _).mul_mul_conjTranspose_same VA)
    ((outerProd_posSemidef _).mul_mul_conjTranspose_same VB)

lemma peelMap_zero_wt {A B A' B' : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (M : Matrix (A × B) (A × B) ℂ) :
    peelMap M (0 : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) = 0 := by
  ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩; simp [peelMap, marginal2, partialTraceLeft]

lemma peelMap_smul_wt {A B A' B' : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (M : Matrix (A × B) (A × B) ℂ) (c : ℂ)
    (σ : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    peelMap M (c • σ) = c • peelMap M σ := by
  ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩
  simp only [peelMap, marginal2, partialTraceLeft, Matrix.of_apply, Matrix.mul_smul,
    Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma peelMap_sum_wt {A B A' B' : Type} {ι : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (M : Matrix (A × B) (A × B) ℂ) (s : Finset ι)
    (f : ι → Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    peelMap M (∑ i ∈ s, f i) = ∑ i ∈ s, peelMap M (f i) := by
  ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩
  simp only [peelMap, marginal2, partialTraceLeft, Matrix.of_apply, Matrix.mul_sum,
    Matrix.submatrix_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]

/-- Explicit action of `peelMap M` on a pure product state `outerProd (prodVec α β)`. -/
lemma peelMap_outerProd_prodVec {A B A' B' : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (M : Matrix (A × B) (A × B) ℂ) (α : A × A' → ℂ) (β : B × B' → ℂ) :
    let VA : Matrix A' A ℂ := Matrix.of fun a' a => α (a, a')
    let VB : Matrix B' B ℂ := Matrix.of fun b' b => β (b, b')
    peelMap M (outerProd (prodVec α β)) = kron VA VB * Mᵀ * (kron VA VB)ᴴ := by
  intro VA VB
  ext ⟨a'₁, b'₁⟩ ⟨a'₂, b'₂⟩
  simp only [peelMap, marginal2, partialTraceLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    regroupEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, kron, Matrix.kroneckerMap_apply,
    tensorBipartite, Matrix.one_apply, outerProd, prodVec, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    VA, VB, Fintype.sum_prod_type]
  have h1 : ∀ a : A, ∀ b : B,
      (∑ x : A, ∑ x' : A', ∑ y : B, ∑ y' : B',
        (M (a, b) (x, y) * (if a'₁ = x' ∧ b'₁ = y' then (1 : ℂ) else 0)) *
          (α (x, x') * β (y, y') * star (α (a, a'₂) * β (b, b'₂)))) =
      ∑ x : A, ∑ y : B, M (a, b) (x, y) * (α (x, a'₁) * β (y, b'₁) * star (α (a, a'₂) * β (b, b'₂))) := by
    intro a b
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single a'₁]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single b'₁]
      · simp
      · intro y' _ hy'; simp [Ne.symm hy']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x' _ hx'; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => by simp [Ne.symm hx']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp only [Prod.mk.injEq]
  simp_rw [h1]
  -- Reorder sums on RHS to match LHS
  have hrhs : (∑ a : A, ∑ b : B, (∑ x : A, ∑ y : B, α (x, a'₁) * β (y, b'₁) * M (a, b) (x, y)) *
      star (α (a, a'₂) * β (b, b'₂))) =
      ∑ a : A, ∑ b : B, ∑ x : A, ∑ y : B,
        M (a, b) (x, y) * (α (x, a'₁) * β (y, b'₁) * star (α (a, a'₂) * β (b, b'₂))) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  exact hrhs.symm

/-- **Admissibility of `K_t = I - t F`** (Theorem 3(a)):
For every `d ≥ 2` and `0 ≤ t ≤ 1 / (d - 1)` with `t < 1`, `wernerK d t` is an admissible peeling operator. -/
theorem wernerK_admissible {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / ((d - 1 : ℕ) : ℝ)) (htlt : t < 1) :
    IsAdmissiblePeeling (wernerK d t) := by
  refine ⟨wernerK_isStrictlyPos d (by linarith) htlt, ?_⟩
  intro A' B' _ _ _ _ _ _ σ hσ
  -- Pure product case helper
  have hpure : ∀ (α : Fin d × A' → ℂ) (β : Fin d × B' → ℂ),
      ∃ τ ∈ ConeSEP A' B',
        (τ - peelMap (wernerK d t) (outerProd (prodVec α β))).PosSemidef ∧
        τ.trace = (outerProd (prodVec α β)).trace := by
    intro α β
    by_cases hα : vecNormSq α = 0
    · have hα0 : α = 0 := by
        ext p
        have h0 : ‖α p‖ ^ 2 ≤ vecNormSq α :=
          Finset.single_le_sum (fun q _ => sq_nonneg ‖α q‖) (Finset.mem_univ p)
        rw [hα] at h0
        have hsq : ‖α p‖ ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      refine ⟨0, ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩, ?_, ?_⟩
      · have hp0 : outerProd (prodVec α β) = 0 := by
          ext p q; simp [hα0, outerProd, prodVec]
        rw [hp0, peelMap_zero_wt, sub_self]; exact Matrix.PosSemidef.zero
      · have hp0 : outerProd (prodVec α β) = 0 := by
          ext p q; simp [hα0, outerProd, prodVec]
        rw [hp0, Matrix.trace_zero, Matrix.trace_zero]
    · by_cases hβ : vecNormSq β = 0
      · have hβ0 : β = 0 := by
          ext p
          have h0 : ‖β p‖ ^ 2 ≤ vecNormSq β :=
            Finset.single_le_sum (fun q _ => sq_nonneg ‖β q‖) (Finset.mem_univ p)
          rw [hβ] at h0
          have hsq : ‖β p‖ ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        refine ⟨0, ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩, ?_, ?_⟩
        · have hp0 : outerProd (prodVec α β) = 0 := by
            ext p q; simp [hβ0, outerProd, prodVec]
          rw [hp0, peelMap_zero_wt, sub_self]; exact Matrix.PosSemidef.zero
        · have hp0 : outerProd (prodVec α β) = 0 := by
            ext p q; simp [hβ0, outerProd, prodVec]
          rw [hp0, Matrix.trace_zero, Matrix.trace_zero]
      · have hα_pos : 0 < vecNormSq α :=
          lt_of_le_of_ne (Finset.sum_nonneg fun p _ => sq_nonneg ‖α p‖) (Ne.symm hα)
        have hβ_pos : 0 < vecNormSq β :=
          lt_of_le_of_ne (Finset.sum_nonneg fun p _ => sq_nonneg ‖β p‖) (Ne.symm hβ)
        let α' : Fin d × A' → ℂ := ((Real.sqrt (vecNormSq α))⁻¹ : ℂ) • α
        let β' : Fin d × B' → ℂ := ((Real.sqrt (vecNormSq β))⁻¹ : ℂ) • β
        let VA0 : Matrix A' (Fin d) ℂ := Matrix.of fun a' i => α' (i, a')
        let VB0 : Matrix B' (Fin d) ℂ := Matrix.of fun b' j => β' (j, b')
        have hGA0_psd : (VA0ᴴ * VA0).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self VA0
        have hGA0_H := hGA0_psd.isHermitian
        set U : Matrix (Fin d) (Fin d) ℂ := (hGA0_H.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
        have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hGA0_H
        have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU'U
        let VA : Matrix A' (Fin d) ℂ := VA0 * U
        let VB : Matrix B' (Fin d) ℂ := VB0 * U
        have hVA_orth : ∀ i j : Fin d, i ≠ j → (VAᴴ * VA) j i = 0 := by
          intro i j hij
          have hdiag : VAᴴ * VA = Matrix.diagonal (fun k => (hGA0_H.eigenvalues k : ℂ)) := by
            calc VAᴴ * VA = Uᴴ * (VA0ᴴ * VA0) * U := by
                  dsimp [VA]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
              _ = Uᴴ * (U * Matrix.diagonal (fun k => (hGA0_H.eigenvalues k : ℂ)) * Uᴴ) * U := by
                  rw [← spectral_decomp_mat hGA0_H]
              _ = Matrix.diagonal (fun k => (hGA0_H.eigenvalues k : ℂ)) := by
                  calc Uᴴ * (U * Matrix.diagonal (fun k => (hGA0_H.eigenvalues k : ℂ)) * Uᴴ) * U
                      = (Uᴴ * U) * Matrix.diagonal (fun k => (hGA0_H.eigenvalues k : ℂ)) * (Uᴴ * U) := by
                        simp only [Matrix.mul_assoc]
                    _ = Matrix.diagonal (fun k => (hGA0_H.eigenvalues k : ℂ)) := by
                        rw [hU'U, Matrix.one_mul, Matrix.mul_one]
          rw [hdiag, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
        have hα'_norm : vecNormSq α' = 1 := by
          have h1 : ‖((Real.sqrt (vecNormSq α))⁻¹ : ℂ)‖ ^ 2 = (vecNormSq α)⁻¹ := by
            rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
              inv_pow, Real.sq_sqrt hα_pos.le]
          change ∑ p, ‖((Real.sqrt (vecNormSq α))⁻¹ : ℂ) * α p‖ ^ 2 = 1
          simp_rw [norm_mul, mul_pow, h1, ← Finset.mul_sum]
          exact inv_mul_cancel₀ hα_pos.ne'
        have hβ'_norm : vecNormSq β' = 1 := by
          have h1 : ‖((Real.sqrt (vecNormSq β))⁻¹ : ℂ)‖ ^ 2 = (vecNormSq β)⁻¹ := by
            rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
              inv_pow, Real.sq_sqrt hβ_pos.le]
          change ∑ p, ‖((Real.sqrt (vecNormSq β))⁻¹ : ℂ) * β p‖ ^ 2 = 1
          simp_rw [norm_mul, mul_pow, h1, ← Finset.mul_sum]
          exact inv_mul_cancel₀ hβ_pos.ne'
        have hVA_norm : (VAᴴ * VA).trace = 1 := by
          have htr : (VAᴴ * VA).trace = (VA0ᴴ * VA0).trace := by
            calc (VAᴴ * VA).trace = (Uᴴ * (VA0ᴴ * VA0) * U).trace := by
                  dsimp [VA]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
              _ = (U * (Uᴴ * (VA0ᴴ * VA0))).trace := Matrix.trace_mul_comm _ _
              _ = ((U * Uᴴ) * (VA0ᴴ * VA0)).trace := by rw [Matrix.mul_assoc]
              _ = (VA0ᴴ * VA0).trace := by rw [hUU', Matrix.one_mul]
          rw [htr]
          have htr0 : (VA0ᴴ * VA0).trace = ((vecNormSq α' : ℝ) : ℂ) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
              VA0, Matrix.of_apply, vecNormSq, Complex.ofReal_sum, Complex.ofReal_pow, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a' _ => ?_
            rw [Complex.star_def, Complex.conj_mul']
          rw [htr0, hα'_norm, Complex.ofReal_one]
        have hVB_norm : (VBᴴ * VB).trace = 1 := by
          have htr : (VBᴴ * VB).trace = (VB0ᴴ * VB0).trace := by
            calc (VBᴴ * VB).trace = (Uᴴ * (VB0ᴴ * VB0) * U).trace := by
                  dsimp [VB]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
              _ = (U * (Uᴴ * (VB0ᴴ * VB0))).trace := Matrix.trace_mul_comm _ _
              _ = ((U * Uᴴ) * (VB0ᴴ * VB0)).trace := by rw [Matrix.mul_assoc]
              _ = (VB0ᴴ * VB0).trace := by rw [hUU', Matrix.one_mul]
          rw [htr]
          have htr0 : (VB0ᴴ * VB0).trace = ((vecNormSq β' : ℝ) : ℂ) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
              VB0, Matrix.of_apply, vecNormSq, Complex.ofReal_sum, Complex.ofReal_pow, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b' _ => ?_
            rw [Complex.star_def, Complex.conj_mul']
          rw [htr0, hβ'_norm, Complex.ofReal_one]
        let c : ℝ := vecNormSq α * vecNormSq β
        let τ₀ : Matrix (A' × B') (A' × B') ℂ := kron VA VB * wernerKPrime d t * (kron VA VB)ᴴ
        refine ⟨(c : ℂ) • τ₀, smul_mem_coneSEP (kron_conj_mem_coneSEP VA VB
          (wernerKPrime_mem_coneSEP d hd ht0 ht1)) (mul_nonneg hα_pos.le hβ_pos.le), ?_, ?_⟩
        · have hout_sc : outerProd (prodVec α β) = (c : ℂ) • outerProd (prodVec α' β') := by
            ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
            simp only [outerProd, prodVec, α', β', c, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply,
              smul_eq_mul, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
            have hsa : (Real.sqrt (vecNormSq α) : ℂ) * (Real.sqrt (vecNormSq α) : ℂ) = (vecNormSq α : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt hα_pos.le]
            have hsb : (Real.sqrt (vecNormSq β) : ℂ) * (Real.sqrt (vecNormSq β) : ℂ) = (vecNormSq β : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ_pos.le]
            have hneA : (Real.sqrt (vecNormSq α) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα_pos).ne'
            have hneB : (Real.sqrt (vecNormSq β) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ_pos).ne'
            push_cast; rw [← hsa, ← hsb]; field_simp [hneA, hneB]
          have hpeel_eq : peelMap (wernerK d t) (outerProd (prodVec α' β')) =
              kron VA VB * wernerK d t * (kron VA VB)ᴴ := by
            rw [peelMap_outerProd_prodVec, wernerK_transpose]
            have hK_inv : kron U U * wernerK d t * (kron U U)ᴴ = wernerK d t := by
              unfold wernerK
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, kron_conjTranspose,
                kron_mul, hUU', show kron (1 : Matrix (Fin d) (Fin d) ℂ) 1 = 1 by
                  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
                    simp [kron, Matrix.one_apply, ha, hb]]
              rw [Matrix.mul_smul, Matrix.smul_mul, ← kron_conjTranspose, swapOp_unitary_conj U hUU']
            calc kron VA0 VB0 * wernerK d t * (kron VA0 VB0)ᴴ
                = kron VA0 VB0 * (kron U U * wernerK d t * (kron U U)ᴴ) * (kron VA0 VB0)ᴴ := by
                  rw [hK_inv]
              _ = (kron VA0 VB0 * kron U U) * wernerK d t * (kron VA0 VB0 * kron U U)ᴴ := by
                  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
              _ = kron VA VB * wernerK d t * (kron VA VB)ᴴ := by
                  rw [kron_mul]
          rw [hout_sc, peelMap_smul_wt, hpeel_eq, ← smul_sub]
          have hdiff : τ₀ - kron VA VB * wernerK d t * (kron VA VB)ᴴ =
              kron VA VB * (wernerKPrime d t - wernerK d t) * (kron VA VB)ᴴ := by
            dsimp [τ₀]; rw [Matrix.mul_sub, Matrix.sub_mul]
          rw [hdiff]
          exact ((wernerKPrime_ge_wernerK d ht0).mul_mul_conjTranspose_same (kron VA VB)).smul
            (Complex.zero_le_real.mpr (mul_nonneg hα_pos.le hβ_pos.le))
        · rw [Matrix.trace_smul, wernerKPrime_trace_cancel d t VA VB hVA_orth hVA_norm hVB_norm,
            smul_eq_mul, mul_one]
          have htr_out : (outerProd (prodVec α β)).trace = (c : ℂ) := by
            rw [outerProd_trace]
            have hprod : vecNormSq (prodVec α β) = c := by
              simp only [c, vecNormSq, prodVec, norm_mul, mul_pow, Fintype.sum_prod_type,
                ← Finset.mul_sum, ← Finset.sum_mul]
            rw [hprod]
          exact htr_out.symm
  -- Now unpack `σ ∈ SEP (Fin d × A') (Fin d × B')`!
  rcases hσ with ⟨⟨m, c, u, v, hc, hσ_eq⟩, hσ_tr⟩
  choose τk hτk_sep hτk_psd hτk_tr using fun k => hpure (u k) (v k)
  refine ⟨∑ k : Fin m, (c k : ℂ) • τk k,
    sum_mem_coneSEP Finset.univ _ fun k _ => smul_mem_coneSEP (hτk_sep k) (hc k), ?_, ?_⟩
  · have hkron_eq : ∀ k, kron (outerProd (u k)) (outerProd (v k)) = outerProd (prodVec (u k) (v k)) := fun k => by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [kron, Matrix.kroneckerMap_apply, outerProd, prodVec, star_mul']; ring
    rw [hσ_eq, peelMap_sum_wt]
    have hpeel_each : ∀ k, peelMap (wernerK d t) ((c k : ℂ) • kron (outerProd (u k)) (outerProd (v k))) =
        (c k : ℂ) • peelMap (wernerK d t) (outerProd (prodVec (u k) (v k))) := fun k => by
      rw [hkron_eq k, peelMap_smul_wt]
    simp_rw [hpeel_each, ← Finset.sum_sub_distrib, ← smul_sub]
    exact posSemidef_sum Finset.univ _ fun k _ => (hτk_psd k).smul (Complex.zero_le_real.mpr (hc k))
  · have htr_eq : (∑ k : Fin m, (c k : ℂ) • τk k).trace = 1 := by
      have hkron_eq : ∀ k, kron (outerProd (u k)) (outerProd (v k)) = outerProd (prodVec (u k) (v k)) := fun k => by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [kron, Matrix.kroneckerMap_apply, outerProd, prodVec, star_mul']; ring
      rw [Matrix.trace_sum]
      calc ∑ k : Fin m, ((c k : ℂ) • τk k).trace
          = ∑ k : Fin m, ((c k : ℂ) • kron (outerProd (u k)) (outerProd (v k))).trace := by
            refine Finset.sum_congr rfl fun k _ => by rw [Matrix.trace_smul, Matrix.trace_smul, hτk_tr k, hkron_eq k]
        _ = σ.trace := by rw [hσ_eq, Matrix.trace_sum]
        _ = 1 := hσ_tr
    rw [htr_eq, Complex.one_re]

/-- The Werner peeling lower bound function `L(x) = p log₂(1 + u) + (1 - p) log₂(1 - u)`,
where `p = (1 + x) / 2` and `u = min(x, 1 / (d - 1))`. -/
noncomputable def wernerL (d : ℕ) (x : ℝ) : ℝ :=
  let p := (1 + x) / 2
  let u := min x (1 / ((d - 1 : ℕ) : ℝ))
  p * log2 (1 + u) + (1 - p) * log2 (1 - u)

/-- **Theorem 3(a) (Admissible Werner peeling bound, `thm:werner`(a))**:
For every `d ≥ 2`, `x ∈ [0, 1]`, and every joint state `z` with `z_{AB} = W_x`,
`E_R(z) ≥ E_R(z_{A'B'}) + L(x)` and `E_R^∞(z) ≥ E_R^∞(z_{A'B'}) + L(x)`. -/
theorem werner_peeling_bounds {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    [Nonempty A'] [Nonempty B']
    {z : Matrix ((Fin d × A') × (Fin d × B')) ((Fin d × A') × (Fin d × B')) ℂ}
    (hz : IsDensityMatrix z) (hm1 : marginal1 z = wernerState d x) :
    relEntEntang (marginal2 z) + wernerL d x ≤ relEntEntang z ∧
    regRelEntEntang (marginal2 z) + wernerL d x ≤ regRelEntEntang z := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let p := (1 + x) / 2
  let a := 1 / ((d - 1 : ℕ) : ℝ)
  let u := min x a
  have ha_pos : 0 < a := by
    have : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
    positivity
  have hu0 : 0 ≤ u := le_min hx0 ha_pos.le
  have hua : u ≤ a := min_le_right x a
  have hu1 : u ≤ 1 := le_trans (min_le_left x a) hx1
  -- For any `0 ≤ t ≤ a` with `t < 1`, peeling with `wernerK d t` gives the bound with `t`
  have ht_bound : ∀ t : ℝ, 0 ≤ t → t ≤ a → t < 1 →
      relEntEntang (marginal2 z) + (p * log2 (1 + t) + (1 - p) * log2 (1 - t)) ≤ relEntEntang z ∧
      regRelEntEntang (marginal2 z) + (p * log2 (1 + t) + (1 - p) * log2 (1 - t)) ≤ regRelEntEntang z := by
    intro t ht0 hta htlt
    have hadm := wernerK_admissible hd ht0 hta htlt
    have h1 := peeling_single hadm hz
    have h2 := peeling_reg_single hadm hz
    rw [hm1, trace_wernerState_mul_matLog_wernerK hd x (by linarith) htlt] at h1 h2
    exact ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  by_cases hult : u < 1
  · exact ht_bound u hu0 hua hult
  · -- Endpoint `u = 1` (necessarily `x = 1`, `d = 2`, `p = 1`, `wernerL d x = 1`)
    have hu_eq : u = 1 := le_antisymm hu1 (not_lt.mp hult)
    have hx_eq : x = 1 := le_antisymm hx1 (hu_eq ▸ min_le_left x a)
    have hp_eq : p = 1 := by dsimp [p]; rw [hx_eq]; norm_num
    have hL_eq : wernerL d x = 1 := by
      dsimp [wernerL]
      rw [show (1 + x) / 2 = 1 from hp_eq, show min x (1 / ((d - 1 : ℕ) : ℝ)) = 1 from hu_eq]
      norm_num [log2]
    rw [hL_eq]
    have hinv0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    have htend : Tendsto (fun n : ℕ => log2 (1 + (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) + (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 2) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv0)
        simpa [sub_zero, one_add_one_eq_two] using h
      have hlog : Tendsto (fun n : ℕ => log2 (1 + (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 (log2 2)) := by
        unfold log2
        exact ((Real.continuousAt_log two_ne_zero).tendsto.comp h0).div_const (Real.log 2)
      rwa [show log2 2 = 1 by unfold log2; exact div_self (Real.log_pos one_lt_two).ne'] at hlog
    have hstep : ∀ n : ℕ,
        relEntEntang (marginal2 z) + log2 (1 + (1 - 1 / ((n : ℝ) + 2))) ≤ relEntEntang z ∧
        regRelEntEntang (marginal2 z) + log2 (1 + (1 - 1 / ((n : ℝ) + 2))) ≤ regRelEntEntang z := fun n => by
      have ht_pos : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
        have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      have ht_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      have ht_a : 1 - 1 / ((n : ℝ) + 2) ≤ a := le_trans ht_lt.le (hu_eq ▸ hua)
      have hb := ht_bound (1 - 1 / ((n : ℝ) + 2)) ht_pos ht_a ht_lt
      simpa [hp_eq] using hb
    exact ⟨le_of_tendsto (tendsto_const_nhds.add htend) (eventually_atTop.mpr ⟨0, fun n _ => (hstep n).1⟩),
      le_of_tendsto (tendsto_const_nhds.add htend) (eventually_atTop.mpr ⟨0, fun n _ => (hstep n).2⟩)⟩

/-! ### Part 3: Separability of `W_0`, `E_R(W_x)`, and the finite monomial state `monMat d` (Theorem 3(b)) -/

/-- Partial transpose on `B` preserves `ConeSEP`. -/
lemma partialTransposeRight_mem_coneSEP {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {M : Matrix (A × B) (A × B) ℂ} (hM : M ∈ ConeSEP A B) :
    partialTransposeRight M ∈ ConeSEP A B := by
  rcases hM with ⟨m, c, u, v, hc, rfl⟩
  have hsum : partialTransposeRight (∑ k : Fin m, (c k : ℂ) • kron (outerProd (u k)) (outerProd (v k))) =
      ∑ k : Fin m, (c k : ℂ) • kron (outerProd (u k)) (outerProd (star (v k))) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [partialTransposeRight, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      kron, Matrix.kroneckerMap_apply, outerProd, Pi.star_apply, star_star, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  exact ⟨m, c, u, fun k => star (v k), hc, rfl⟩

lemma partialTransposeRight_invol {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : Matrix (A × B) (A × B) ℂ) :
    partialTransposeRight (partialTransposeRight M) = M := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [partialTransposeRight]

/-- `W_0 ∈ SEP (Fin d) (Fin d)` for every `d ≥ 2`:
follows from `(I - Φ_d) ∈ ConeSEP` (already proved in `PeelingExamples`) via `partialTransposeRight`! -/
theorem wernerState_zero_mem_SEP {d : ℕ} (hd : 2 ≤ d) :
    wernerState d 0 ∈ SEP (Fin d) (Fin d) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hdm_pos : (0 : ℝ) < ((d * (d - 1) : ℕ) : ℝ) / 2 := by
    have : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
    positivity
  have hdp_pos : (0 : ℝ) < ((d * (d + 1) : ℕ) : ℝ) / 2 := by
    have : 0 < d * (d + 1) := Nat.mul_pos (by omega) (by omega)
    positivity
  -- `wernerState d 0 = (1 / (d² - 1)) • (1 - (1/d) F) = (1 / (d² - 1)) • partialTransposeRight (1 - maxEntProj d)`!
  have hW0_eq : wernerState d 0 =
      ((1 / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) • wernerK d (1 / (d : ℝ)) := by
    rw [wernerK_eq_proj d (1 / (d : ℝ))]
    unfold wernerState; dsimp only
    have hdm : ((d * (d - 1) : ℕ) : ℝ) / 2 = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hdp : ((d * (d + 1) : ℕ) : ℝ) / 2 = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hdm, hdp, smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1
      have h1 : (1 + (0 : ℝ)) / 2 / ((d : ℝ) * ((d : ℝ) - 1) / 2) =
          1 / ((d : ℝ) ^ 2 - 1) * (1 + 1 / (d : ℝ)) := by
        have hd1 : (d : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ d := by exact_mod_cast hd
          linarith
        have hd2 : (d : ℝ) + 1 ≠ 0 := by positivity
        have hd2m1 : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp [hd_pos.ne', hd1, hd2, hd2m1]; ring
      rw [← Complex.ofReal_mul]
      exact_mod_cast h1
    · congr 1
      have h2 : (1 - (1 + (0 : ℝ)) / 2) / ((d : ℝ) * ((d : ℝ) + 1) / 2) =
          1 / ((d : ℝ) ^ 2 - 1) * (1 - 1 / (d : ℝ)) := by
        have hd1 : (d : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ d := by exact_mod_cast hd
          linarith
        have hd2 : (d : ℝ) + 1 ≠ 0 := by positivity
        have hd2m1 : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp [hd_pos.ne', hd1, hd2, hd2m1]; ring
      rw [← Complex.ofReal_mul]
      exact_mod_cast h2
  have hiso_sep : isotropicState d 0 ∈ SEP (Fin d) (Fin d) :=
    isotropicState_mem_SEP_of_le d hd le_rfl (by positivity)
  have h1sub_sep : (1 - maxEntProj d) ∈ ConeSEP (Fin d) (Fin d) := by
    have heq : 1 - maxEntProj d = (((d : ℝ) ^ 2 - 1 : ℝ) : ℂ) • isotropicState d 0 := by
      unfold isotropicState
      have hne : (d : ℝ) ^ 2 - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith
      rw [Complex.ofReal_zero, zero_smul, zero_add, sub_zero, smul_smul]
      have hmul : ((((d : ℝ) ^ 2 - 1 : ℝ) : ℂ) * ((1 / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, mul_one_div_cancel hne, Complex.ofReal_one]
      rw [hmul, one_smul]
    rw [heq]
    have hnn : 0 ≤ (d : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    exact smul_mem_coneSEP hiso_sep.1 hnn
  have hpt : partialTransposeRight (1 - maxEntProj d) = wernerK d (1 / (d : ℝ)) := by
    have h1 := wernerK_partialTranspose d (by omega) (1 / (d : ℝ))
    dsimp only at h1
    have hsc : (1 / (d : ℝ)) * (d : ℝ) = 1 := one_div_mul_cancel hd_pos.ne'
    rw [hsc, Complex.ofReal_one, one_smul] at h1
    have hphi : outerProd (fun p : Fin d × Fin d => if p.1 = p.2 then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0) =
        maxEntProj d := by
      have hsq : ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * ((Real.sqrt (d : ℝ))⁻¹ : ℂ) = (d : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le,
          Complex.ofReal_inv, Complex.ofReal_natCast]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [outerProd, maxEntProj, Matrix.of_apply]
      by_cases h1' : a₁ = b₁ <;> by_cases h2' : a₂ = b₂
      · subst h1'; subst h2'; simp [hsq]
      · simp [h1', h2']
      · simp [h1', h2']
      · simp [h1', h2']
    rw [hphi] at h1
    rw [← h1, partialTransposeRight_invol]
  refine ⟨?_, (wernerState_isDensityMatrix hd (by norm_num) (by norm_num)).2⟩
  rw [hW0_eq, ← hpt]
  have hpos : 0 ≤ 1 / ((d : ℝ) ^ 2 - 1) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_nonneg zero_le_one (by nlinarith)
  exact smul_mem_coneSEP (partialTransposeRight_mem_coneSEP h1sub_sep) hpos

/-- `hSEP (antisymProj d) ≤ 1/2` for all `d ≥ 2`:
`⟨u⊗v | P_- | u⊗v⟩ = (1/2) (‖u‖²‖v‖² - |⟨u, v⟩|²) ≤ 1/2`. -/
lemma hSEP_antisymProj_le_half (d : ℕ) (hd : 2 ≤ d) :
    hSEP (antisymProj d) ≤ 1 / 2 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  unfold hSEP
  refine csSup_le ?_ ?_
  · let u : Fin d → ℂ := Pi.single ⟨0, by omega⟩ 1
    have hu : vecNormSq u = 1 := by
      simp only [vecNormSq, u]
      rw [Finset.sum_eq_single ⟨0, by omega⟩] <;> simp +contextual [Pi.single_eq_of_ne]
    exact ⟨_, u, u, hu, hu, rfl⟩
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    have hquad : star (prodVec u v) ⬝ᵥ (antisymProj d).mulVec (prodVec u v) =
        ((1 / 2 : ℝ) : ℂ) * (((vecNormSq u * vecNormSq v : ℝ) : ℂ) -
          ((‖star u ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ)) := by
      have h1 : star (prodVec u v) ⬝ᵥ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).mulVec (prodVec u v) =
          ((vecNormSq u * vecNormSq v : ℝ) : ℂ) := by
        rw [Matrix.one_mulVec]
        simp only [dotProduct, prodVec, vecNormSq, Pi.star_apply, star_mul', Fintype.sum_prod_type,
          Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have ha := Complex.conj_mul' (u a)
        have hb := Complex.conj_mul' (v b)
        simp only [Complex.star_def]
        calc starRingEnd ℂ (u a) * starRingEnd ℂ (v b) * (u a * v b)
            = (starRingEnd ℂ (u a) * u a) * (starRingEnd ℂ (v b) * v b) := by ring
          _ = (‖u a‖ : ℂ) ^ 2 * (‖v b‖ : ℂ) ^ 2 := by rw [ha, hb]
      have h2 : star (prodVec u v) ⬝ᵥ (swapOp (Fin d)).mulVec (prodVec u v) =
          ((‖star u ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
        have hswap : (swapOp (Fin d)).mulVec (prodVec u v) = fun p => u p.2 * v p.1 := by
          ext ⟨a, b⟩
          simp only [Matrix.mulVec, dotProduct, swapOp, Matrix.of_apply, prodVec, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]
            · simp [mul_comm]
            · intro y _ hy; simp [Ne.symm hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hswap]
        have hfac : star (prodVec u v) ⬝ᵥ (fun p => u p.2 * v p.1) =
            (star u ⬝ᵥ v) * star (star u ⬝ᵥ v) := by
          simp only [dotProduct, prodVec, Pi.star_apply, star_mul', Fintype.sum_prod_type,
            star_sum, Finset.sum_mul, Finset.mul_sum, star_star]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hfac, Complex.star_def, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
      unfold antisymProj
      rw [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, h1, h2, smul_eq_mul]
    rw [hquad, hu, hv, mul_one, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_re]
    nlinarith [sq_nonneg ‖star u ⬝ᵥ v‖]

/-- **Exact single-copy REE of Werner states** (`Vollbrecht & Werner 2001`):
For `d ≥ 2` and `x ∈ [0, 1]`, with `p = (1 + x) / 2`:
`E_R(W_x) = p log₂(1 + x) + (1 - p) log₂(1 - x) = 1 + p log₂ p + (1 - p) log₂(1 - p)`. -/
theorem werner_relEntEntang {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let p := (1 + x) / 2
    relEntEntang (wernerState d x) = p * log2 (1 + x) + (1 - p) * log2 (1 - x) := by
  intro p
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hWx := wernerState_isDensityMatrix hd (by linarith) hx1
  have hW0 := wernerState_zero_mem_SEP hd
  have hW0_dm := wernerState_isDensityMatrix hd (x := 0) (by norm_num) (by norm_num)
  have hdm_pos : (0 : ℝ) < ((d * (d - 1) : ℕ) : ℝ) / 2 := by
    have : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
    positivity
  have hdp_pos : (0 : ℝ) < ((d * (d + 1) : ℕ) : ℝ) / 2 := by
    have : 0 < d * (d + 1) := Nat.mul_pos (by omega) (by omega)
    positivity
  have hW0_pos : IsStrictlyPos (wernerState d 0) := by
    unfold wernerState
    have hc1 : (0 : ℝ) < (1 + 0) / 2 / (((d * (d - 1) : ℕ) : ℝ) / 2) := by positivity
    have hc2 : (0 : ℝ) < (1 - (1 + 0) / 2) / (((d * (d + 1) : ℕ) : ℝ) / 2) := by positivity
    let m := min ((1 + 0) / 2 / (((d * (d - 1) : ℕ) : ℝ) / 2))
                 ((1 - (1 + 0) / 2) / (((d * (d + 1) : ℕ) : ℝ) / 2))
    have hm : 0 < m := lt_min hc1 hc2
    have hsplit : (((1 + 0) / 2 / (((d * (d - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) • antisymProj d +
        (((1 - (1 + 0) / 2) / (((d * (d + 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) • symProj d =
        ((((1 + 0) / 2 / (((d * (d - 1) : ℕ) : ℝ) / 2) - m : ℝ) : ℂ) • antisymProj d +
         (((1 - (1 + 0) / 2) / (((d * (d + 1) : ℕ) : ℝ) / 2) - m : ℝ) : ℂ) • symProj d) +
        (m : ℂ) • 1 := by
      rw [← antisymProj_add_symProj d, smul_add]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hsplit]
    exact posSemidef_add_smul_one_strictlyPos
      (((antisymProj_posSemidef d).smul (Complex.zero_le_real.mpr (by dsimp [m]; linarith [min_le_left ((1 + 0) / 2 / (((d * (d - 1) : ℕ) : ℝ) / 2)) ((1 - (1 + 0) / 2) / (((d * (d + 1) : ℕ) : ℝ) / 2))])))
        |>.add ((symProj_posSemidef d).smul (Complex.zero_le_real.mpr (by dsimp [m]; linarith [min_le_right ((1 + 0) / 2 / (((d * (d - 1) : ℕ) : ℝ) / 2)) ((1 - (1 + 0) / 2) / (((d * (d + 1) : ℕ) : ℝ) / 2))]))))
      hm
  apply le_antisymm
  · -- Upper bound: `E_R(W_x) ≤ D(W_x ‖ W_0)`
    have hsupp := suppIncluded_of_isStrictlyPos (wernerState d x) hW0_pos
    refine le_trans (relEntEntang_le_qRelEnt hWx hW0 hsupp) ?_
    rw [qRelEnt_eq_trace_log hWx.1 hW0_dm.1 hsupp, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have hsym_eq : symProj d = 1 - antisymProj d := by rw [← antisymProj_add_symProj d]; abel
    have hlogW0 : matLog (wernerState d 0) =
        ((log2 ((1 / 2) / (((d * (d - 1) : ℕ) : ℝ) / 2)) : ℝ) : ℂ) • antisymProj d +
        ((log2 ((1 / 2) / (((d * (d + 1) : ℕ) : ℝ) / 2)) : ℝ) : ℂ) • symProj d := by
      unfold wernerState; rw [hsym_eq]
      have h := matLog_two_proj (antisymProj_isHermitian d) (antisymProj_idem d)
        (show 0 < (1 + 0) / 2 / (((d * (d - 1) : ℕ) : ℝ) / 2) by positivity)
        (show 0 < (1 - (1 + 0) / 2) / (((d * (d + 1) : ℕ) : ℝ) / 2) by positivity)
      convert h using 2 <;> norm_num
    have htr_W0 : (wernerState d x * matLog (wernerState d 0)).trace.re =
        p * log2 ((1 / 2) / (((d * (d - 1) : ℕ) : ℝ) / 2)) +
        (1 - p) * log2 ((1 / 2) / (((d * (d + 1) : ℕ) : ℝ) / 2)) := by
      rw [hlogW0]; unfold wernerState
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        antisymProj_idem, antisymProj_mul_symProj, symProj_mul_antisymProj, symProj_idem,
        smul_zero, smul_zero, smul_zero, smul_zero, add_zero, zero_add,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        antisymProj_trace d (by omega), symProj_trace d]
      simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      rw [mul_comm (log2 ((1 / 2) / _)), ← mul_assoc, div_mul_cancel₀ _ hdm_pos.ne',
          mul_comm (log2 ((1 / 2) / _)), ← mul_assoc, div_mul_cancel₀ _ hdp_pos.ne']
    have htr_Wx : (wernerState d x * matLog (wernerState d x)).trace.re =
        p * log2 (p / (((d * (d - 1) : ℕ) : ℝ) / 2)) +
        (1 - p) * log2 ((1 - p) / (((d * (d + 1) : ℕ) : ℝ) / 2)) := by
      by_cases hxlt : x < 1
      · have hp_pos : 0 < p := by dsimp [p]; linarith
        have h1p_pos : 0 < 1 - p := by dsimp [p]; linarith
        have hlogWx : matLog (wernerState d x) =
            ((log2 (p / (((d * (d - 1) : ℕ) : ℝ) / 2)) : ℝ) : ℂ) • antisymProj d +
            ((log2 ((1 - p) / (((d * (d + 1) : ℕ) : ℝ) / 2)) : ℝ) : ℂ) • symProj d := by
          unfold wernerState; rw [hsym_eq]
          exact matLog_two_proj (antisymProj_isHermitian d) (antisymProj_idem d)
            (div_pos hp_pos hdm_pos) (div_pos h1p_pos hdp_pos)
        rw [hlogWx]; unfold wernerState
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          antisymProj_idem, antisymProj_mul_symProj, symProj_mul_antisymProj, symProj_idem,
          smul_zero, smul_zero, smul_zero, smul_zero, add_zero, zero_add,
          Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
          antisymProj_trace d (by omega), symProj_trace d]
        simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
        rw [mul_comm (log2 (p / _)), ← mul_assoc, div_mul_cancel₀ _ hdm_pos.ne',
            mul_comm (log2 ((1 - p) / _)), ← mul_assoc, div_mul_cancel₀ _ hdp_pos.ne']
      · -- `x = 1`, so `p = 1`, `W_1 = (1 / d_-) P_-`
        have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp hxlt)
        have hp_eq : p = 1 := by dsimp [p]; rw [hx_eq]; norm_num
        have hW1 : wernerState d x = ((1 / (((d * (d - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) • antisymProj d := by
          unfold wernerState; rw [hx_eq]; norm_num
        have hlogW1 : matLog (wernerState d x) =
            ((log2 (1 / (((d * (d - 1) : ℕ) : ℝ) / 2)) : ℝ) : ℂ) • antisymProj d := by
          rw [hW1]
          have hP_H := (antisymProj_posSemidef d).smul (Complex.zero_le_real.mpr (div_nonneg zero_le_one hdm_pos.le))
          have hH := hP_H.isHermitian
          rw [matLog_eq_of_isHermitian hH]
          set U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := hH.eigenvectorUnitary.1
          have hU'U := eigenvectorUnitary_mul_left hH
          have heig : ∀ j, hH.eigenvalues j = 0 ∨ hH.eigenvalues j = 1 / (((d * (d - 1) : ℕ) : ℝ) / 2) := fun j => by
            let c := 1 / (((d * (d - 1) : ℕ) : ℝ) / 2)
            have hsq : (((c : ℝ) : ℂ) • antisymProj d) * (((c : ℝ) : ℂ) • antisymProj d) =
                ((c : ℝ) : ℂ) • (((c : ℝ) : ℂ) • antisymProj d) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, antisymProj_idem]
            have hv := eigenvec_mulVec hH j
            have h2 := congrArg (fun M => M.mulVec (fun i => U i j)) hsq
            change ((((c : ℝ) : ℂ) • antisymProj d) * (((c : ℝ) : ℂ) • antisymProj d)).mulVec (fun i => U i j) =
              (((c : ℝ) : ℂ) • (((c : ℝ) : ℂ) • antisymProj d)).mulVec (fun i => U i j) at h2
            rw [← Matrix.mulVec_mulVec] at h2
            have hv' : (((c : ℝ) : ℂ) • antisymProj d).mulVec (fun i => U i j) =
                (hH.eigenvalues j : ℂ) • (fun i => U i j) := hv
            rw [hv', Matrix.mulVec_smul, hv', Matrix.smul_mulVec, hv', smul_smul, smul_smul] at h2
            have hnorm := eigenvec_norm_one hH j
            have hnz : (fun i => U i j) ≠ 0 := by intro h0; rw [h0] at hnorm; simp at hnorm
            obtain ⟨i, hi⟩ := Function.ne_iff.mp hnz
            have hi' := congrFun h2 i
            simp only [Pi.smul_apply, smul_eq_mul] at hi'
            have heq_c : ((hH.eigenvalues j : ℝ) : ℂ) * ((hH.eigenvalues j : ℝ) : ℂ) =
                ((c : ℝ) : ℂ) * ((hH.eigenvalues j : ℝ) : ℂ) := mul_right_cancel₀ hi hi'
            have heq_r : hH.eigenvalues j * hH.eigenvalues j = c * hH.eigenvalues j := by
              exact_mod_cast heq_c
            have hfac : hH.eigenvalues j * (hH.eigenvalues j - c) = 0 := by linarith
            rcases mul_eq_zero.mp hfac with h0 | hc
            · left; exact h0
            · right; dsimp [c] at hc; linarith
          have hdiag : Matrix.diagonal (fun j => ((if 0 < hH.eigenvalues j then log2 (hH.eigenvalues j) else 0 : ℝ) : ℂ)) =
              ((log2 (1 / (((d * (d - 1) : ℕ) : ℝ) / 2)) / (1 / (((d * (d - 1) : ℕ) : ℝ) / 2)) : ℝ) : ℂ) •
              Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) := by
            ext i j; by_cases hij : i = j
            · subst hij
              rcases heig i with h0 | hc
              · simp only [h0, lt_self_iff_false, ↓reduceIte, Matrix.diagonal_apply_eq, Matrix.smul_apply,
                  smul_eq_mul, Complex.ofReal_zero, mul_zero]
              · have hc_pos : 0 < 1 / (((d * (d - 1) : ℕ) : ℝ) / 2) := by positivity
                simp only [hc, hc_pos, ↓reduceIte, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
                rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hc_pos.ne']
            · simp [hij]
          rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, ← spectral_decomp_mat hH, smul_smul,
            ← Complex.ofReal_mul, div_mul_cancel₀ _ (div_pos one_pos hdm_pos).ne']
        rw [hlogW1, hW1, Matrix.smul_mul, Matrix.mul_smul, antisymProj_idem, Matrix.trace_smul,
          Matrix.trace_smul, antisymProj_trace d (by omega), hp_eq]
        simp only [smul_eq_mul, Complex.re_ofReal_mul, Complex.ofReal_re, sub_self, zero_mul, add_zero, one_mul]
        rw [mul_comm (log2 _), ← mul_assoc, div_mul_cancel₀ _ hdm_pos.ne', one_mul]
    rw [htr_Wx, htr_W0]
    have hlog_p : log2 (p / (((d * (d - 1) : ℕ) : ℝ) / 2)) -
        log2 ((1 / 2) / (((d * (d - 1) : ℕ) : ℝ) / 2)) = log2 (1 + x) := by
      have hp_pos : 0 < p := by dsimp [p]; linarith
      have hdm0 : ((d * (d - 1) : ℕ) : ℝ) ≠ 0 := by linarith
      unfold log2
      rw [← sub_div, ← Real.log_div (div_pos hp_pos hdm_pos).ne' (div_pos (by norm_num) hdm_pos).ne']
      congr 2; dsimp [p]; field_simp [hdm0]
    by_cases hxlt : x < 1
    · have h1p_pos : 0 < 1 - p := by dsimp [p]; linarith
      have hlog_1p : log2 ((1 - p) / (((d * (d + 1) : ℕ) : ℝ) / 2)) -
          log2 ((1 / 2) / (((d * (d + 1) : ℕ) : ℝ) / 2)) = log2 (1 - x) := by
        have hdp0 : ((d * (d + 1) : ℕ) : ℝ) ≠ 0 := by linarith
        unfold log2
        rw [← sub_div, ← Real.log_div (div_pos h1p_pos hdp_pos).ne' (div_pos (by norm_num) hdp_pos).ne']
        congr 2; dsimp [p]; field_simp [hdp0]; ring
      have heq : p * log2 (p / (((d * (d - 1) : ℕ) : ℝ) / 2)) +
            (1 - p) * log2 ((1 - p) / (((d * (d + 1) : ℕ) : ℝ) / 2)) -
          (p * log2 ((1 / 2) / (((d * (d - 1) : ℕ) : ℝ) / 2)) +
            (1 - p) * log2 ((1 / 2) / (((d * (d + 1) : ℕ) : ℝ) / 2))) =
          p * (log2 (p / (((d * (d - 1) : ℕ) : ℝ) / 2)) - log2 ((1 / 2) / (((d * (d - 1) : ℕ) : ℝ) / 2))) +
          (1 - p) * (log2 ((1 - p) / (((d * (d + 1) : ℕ) : ℝ) / 2)) - log2 ((1 / 2) / (((d * (d + 1) : ℕ) : ℝ) / 2))) := by ring
      rw [heq, hlog_p, hlog_1p]
    · have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp hxlt)
      have hp_eq : p = 1 := by dsimp [p]; rw [hx_eq]; norm_num
      have hrew : p * log2 (p / (((d * (d - 1) : ℕ) : ℝ) / 2)) +
            (1 - p) * log2 ((1 - p) / (((d * (d + 1) : ℕ) : ℝ) / 2)) -
          (p * log2 ((1 / 2) / (((d * (d - 1) : ℕ) : ℝ) / 2)) +
            (1 - p) * log2 ((1 / 2) / (((d * (d + 1) : ℕ) : ℝ) / 2))) =
          log2 (p / (((d * (d - 1) : ℕ) : ℝ) / 2)) - log2 ((1 / 2) / (((d * (d - 1) : ℕ) : ℝ) / 2)) := by
        rw [hp_eq]; ring
      rw [hrew, hlog_p, hp_eq, hx_eq]
      norm_num [log2]
  · -- Lower bound: for every `σ ∈ SEP`, binary measurement `{P_-, P_+}` gives `D(W_x ‖ σ) ≥ binRelEnt p q ≥ binRelEnt p (1/2)`!
    refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
    have hσ_dm : IsDensityMatrix σ := ⟨posSemidef_of_mem_coneSEP hσ.1, hσ.2⟩
    have htr_Wx : (antisymProj d * wernerState d x).trace.re = p := by
      unfold wernerState
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, antisymProj_idem, antisymProj_mul_symProj,
        smul_zero, add_zero, Matrix.trace_smul, antisymProj_trace d (by omega)]
      simp only [smul_eq_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
      rw [div_mul_cancel₀ _ hdm_pos.ne']
    -- Let `q := (P_- * σ).trace.re ∈ [0, 1/2]`
    set q := (antisymProj d * σ).trace.re
    have hq_nn : 0 ≤ q := by
      have h1 : (antisymProj d * σ).trace.re = (antisymProj d * σ * (antisymProj d)ᴴ).trace.re := by
        rw [(antisymProj_isHermitian d).eq, Matrix.trace_mul_comm (antisymProj d * σ) (antisymProj d),
          ← Matrix.mul_assoc, antisymProj_idem]
      change 0 ≤ (antisymProj d * σ).trace.re
      rw [h1]
      have hM := hσ_dm.1.mul_mul_conjTranspose_same (antisymProj d)
      have hMH := hM.isHermitian
      have htr_eq : (antisymProj d * σ * (antisymProj d)ᴴ).trace.re = ∑ j, hMH.eigenvalues j := by
        have hc : (antisymProj d * σ * (antisymProj d)ᴴ).trace = ∑ j, (hMH.eigenvalues j : ℂ) := by
          conv_lhs => rw [spectral_decomp_mat hMH]
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigenvectorUnitary_mul_left hMH, Matrix.one_mul]
          simp [Matrix.trace, Matrix.diag]
        simpa [Complex.re_sum] using congrArg Complex.re hc
      rw [htr_eq]
      exact Finset.sum_nonneg fun j _ => hM.eigenvalues_nonneg j
    have hq_le : q ≤ 1 / 2 := le_trans (trace_mul_le_hSEP (antisymProj d) hσ) (hSEP_antisymProj_le_half d hd)
    -- `q > 0` because `suppIncluded W_x σ` and `p ≥ 1/2 > 0`
    have hq_pos : 0 < q := by
      by_contra hq_not
      have hq0 : q = 0 := le_antisymm (not_lt.mp hq_not) hq_nn
      let i0 : Fin d := ⟨0, by omega⟩
      let i1 : Fin d := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
      let v : Fin d × Fin d → ℂ := Pi.single (i0, i1) 1 - Pi.single (i1, i0) 1
      have hPv : (antisymProj d).mulVec v = v := by
        rw [antisymProj, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
        ext ⟨a, b⟩
        simp only [Matrix.mulVec, dotProduct, swapOp, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply,
          v, Pi.single_apply, smul_eq_mul, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp only [and_self, ↓reduceIte, one_mul]
            by_cases h1 : (a, b) = (i0, i1)
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
              simp [hi01, Ne.symm hi01]; ring
            · by_cases h2 : (a, b) = (i1, i0)
              · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
                simp [hi01, Ne.symm hi01]; ring
              · have h1' : (b, a) ≠ (i0, i1) := fun h => h2 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
                have h2' : (b, a) ≠ (i1, i0) := fun h => h1 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
                simp [h1, h2, h1', h2']
          · intro y _ hy; simp [Ne.symm hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hM_psd : (antisymProj d * σ * (antisymProj d)ᴴ).PosSemidef :=
        hσ_dm.1.mul_mul_conjTranspose_same _
      have hM_tr : (antisymProj d * σ * (antisymProj d)ᴴ).trace.re = 0 := by
        have h1 : (antisymProj d * σ * (antisymProj d)ᴴ).trace.re = q := by
          dsimp [q]; rw [(antisymProj_isHermitian d).eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, antisymProj_idem]
        rw [h1, hq0]
      have hM_zero : antisymProj d * σ * (antisymProj d)ᴴ = 0 := by
        have hMH := hM_psd.isHermitian
        have heig0 : ∀ j, hMH.eigenvalues j = 0 := fun j => by
          have hsum : ∑ i, hMH.eigenvalues i = 0 := by
            have h1 : (∑ i, (hMH.eigenvalues i : ℂ)) = (antisymProj d * σ * (antisymProj d)ᴴ).trace := by
              conv_rhs => rw [spectral_decomp_mat hMH]
              rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigenvectorUnitary_mul_left hMH, Matrix.one_mul]
              simp [Matrix.trace, Matrix.diag]
            have h2 := congrArg Complex.re h1
            rw [Complex.re_sum, hM_tr] at h2
            simpa using h2
          exact le_antisymm
            (le_trans (Finset.single_le_sum (fun i _ => hM_psd.eigenvalues_nonneg i) (Finset.mem_univ j)) hsum.le)
            (hM_psd.eigenvalues_nonneg j)
        rw [spectral_decomp_mat hMH]
        have hdiag0 : Matrix.diagonal (fun j => (hMH.eigenvalues j : ℂ)) = 0 := by
          ext i j; by_cases hij : i = j <;> simp [hij, heig0]
        rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
      have hquad0 : (star v ⬝ᵥ σ.mulVec v).re = 0 := by
        have h2 : star v ⬝ᵥ σ.mulVec v = star v ⬝ᵥ (antisymProj d * σ * (antisymProj d)ᴴ).mulVec v := by
          have hleft : ∀ w : Fin d × Fin d → ℂ, star v ⬝ᵥ (antisymProj d).mulVec w = star v ⬝ᵥ w := fun w => by
            have hH_sym : star v ⬝ᵥ (antisymProj d).mulVec w = star ((antisymProj d).mulVec v) ⬝ᵥ w := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
                Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              have h := congrFun (congrFun (antisymProj_isHermitian d).eq j) i
              simp only [Matrix.conjTranspose_apply] at h
              rw [← h, star_star]; ring
            rw [hH_sym, hPv]
          rw [(antisymProj_isHermitian d).eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
            hleft, ← Matrix.mulVec_mulVec, hPv]
        rw [h2, hM_zero, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
      have hσv0 : σ.mulVec v = 0 := posSemidef_mulVec_eq_zero_of_quad_eq_zero hσ_dm.1 hquad0
      have hWxv0 : (wernerState d x).mulVec v = 0 := hsupp v hσv0
      have hWxv : (wernerState d x).mulVec v = ((p / (((d * (d - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) • v := by
        have hSv : (symProj d).mulVec v = 0 := by
          have h1 : symProj d * antisymProj d = 0 := symProj_mul_antisymProj d
          calc (symProj d).mulVec v = (symProj d).mulVec ((antisymProj d).mulVec v) := by rw [hPv]
            _ = (symProj d * antisymProj d).mulVec v := Matrix.mulVec_mulVec _ _ _
            _ = 0 := by rw [h1, Matrix.zero_mulVec]
        unfold wernerState
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hPv, hSv, smul_zero, add_zero]
      rw [hWxv] at hWxv0
      have hv_ne : v (i0, i1) ≠ 0 := by simp [v, hi01, Ne.symm hi01]
      have hc_ne : ((p / (((d * (d - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
        have hp_pos : 0 < p := by dsimp [p]; linarith
        exact Complex.ofReal_ne_zero.mpr (div_pos hp_pos hdm_pos).ne'
      have h0 := congrFun hWxv0 (i0, i1)
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero] at h0
      exact h0.elim hc_ne hv_ne
    have h1q_pos : 0 < 1 - q := by linarith
    have hle := qRelEnt_binary_measurement_le hWx hσ_dm hsupp (antisymProj_posSemidef d)
      (by rw [show (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - antisymProj d = symProj d by
            rw [← antisymProj_add_symProj d]; abel]
          exact symProj_posSemidef d)
      (fun _ => hq_pos) (fun _ => h1q_pos)
    rw [htr_Wx] at hle
    have hp_ge : 1 / 2 ≤ p := by dsimp [p]; linarith
    have hp_pos : 0 < p := by linarith
    have hbin : p * log2 (1 + x) + (1 - p) * log2 (1 - x) ≤ binRelEnt p q := by
        unfold binRelEnt
        have h1 : p * log2 (p / q) + (1 - p) * log2 ((1 - p) / (1 - q)) -
            (p * log2 (1 + x) + (1 - p) * log2 (1 - x)) =
            p * log2 ((1 / 2) / q) + (1 - p) * log2 ((1 / 2) / (1 - q)) := by
          have hA : log2 (p / q) - log2 (1 + x) = log2 ((1 / 2) / q) := by
            unfold log2; rw [← sub_div, ← Real.log_div (div_pos hp_pos hq_pos).ne' (by linarith)]
            congr 2; dsimp [p]; field_simp [hq_pos.ne', (show (1 : ℝ) + x ≠ 0 by linarith)]
          by_cases hxlt : x < 1
          · have h1p_pos : 0 < 1 - p := by dsimp [p]; linarith
            have hB : log2 ((1 - p) / (1 - q)) - log2 (1 - x) = log2 ((1 / 2) / (1 - q)) := by
              unfold log2; rw [← sub_div, ← Real.log_div (div_pos h1p_pos h1q_pos).ne' (by linarith)]
              congr 2; dsimp [p]; field_simp [h1q_pos.ne', (show (1 : ℝ) - x ≠ 0 by linarith)]; ring
            have hrew : p * log2 (p / q) + (1 - p) * log2 ((1 - p) / (1 - q)) -
                (p * log2 (1 + x) + (1 - p) * log2 (1 - x)) =
                p * (log2 (p / q) - log2 (1 + x)) + (1 - p) * (log2 ((1 - p) / (1 - q)) - log2 (1 - x)) := by ring
            rw [hrew, hA, hB]
          · have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp hxlt)
            have hp_eq : p = 1 := by dsimp [p]; rw [hx_eq]; norm_num
            have hrew : p * log2 (p / q) + (1 - p) * log2 ((1 - p) / (1 - q)) -
                (p * log2 (1 + x) + (1 - p) * log2 (1 - x)) = log2 (p / q) - log2 (1 + x) := by
              rw [hp_eq]; ring
            rw [hrew, hA, hp_eq]; ring
        -- `p * log2 (1/(2q)) + (1-p) * log2 (1/(2(1-q))) ≥ 0` because:
        -- `p ≥ 1/2` and `1/(2q) ≥ 1`, so `p * log2 (1/(2q)) + (1-p) * log2 (1/(2(1-q))) ≥ (1/2) log2(1/(4 q (1-q))) ≥ 0`!
        have hpos_diff : 0 ≤ p * log2 ((1 / 2) / q) + (1 - p) * log2 ((1 / 2) / (1 - q)) := by
          have hlog1 : 0 ≤ log2 ((1 / 2) / q) := by
            unfold log2
            exact div_nonneg (Real.log_nonneg (by rw [one_le_div hq_pos]; linarith)) (Real.log_pos one_lt_two).le
          have h4q : 4 * q * (1 - q) ≤ 1 := by nlinarith [sq_nonneg (2 * q - 1)]
          have hprod : 1 ≤ ((1 / 2) / q) * ((1 / 2) / (1 - q)) := by
            rw [div_mul_div_comm, one_le_div (mul_pos hq_pos h1q_pos)]; linarith
          have hlog_sum : 0 ≤ log2 ((1 / 2) / q) + log2 ((1 / 2) / (1 - q)) := by
            unfold log2
            rw [← add_div, ← Real.log_mul (div_pos (by norm_num) hq_pos).ne' (div_pos (by norm_num) h1q_pos).ne']
            exact div_nonneg (Real.log_nonneg hprod) (Real.log_pos one_lt_two).le
          have hlog2_le : log2 ((1 / 2) / (1 - q)) ≤ log2 ((1 / 2) / q) := by
            unfold log2
            exact div_le_div_of_nonneg_right
              (Real.log_le_log (div_pos (by norm_num) h1q_pos)
                (div_le_div_of_nonneg_left (by norm_num) hq_pos (by linarith)))
              (Real.log_pos one_lt_two).le
          nlinarith
        simp only [hp_pos, ↓reduceIte]
        by_cases h1p : 0 < 1 - p
        · simp only [h1p, ↓reduceIte]; linarith
        · have hp1 : 1 - p = 0 := le_antisymm (not_lt.mp h1p) (by dsimp [p]; linarith)
          simp only [h1p, ↓reduceIte, add_zero]
          rw [hp1, zero_mul, add_zero] at h1 hpos_diff ⊢
          linarith
    exact le_trans hbin hle

/-! ### Part 4: Sharpness `E_R(W_x ⊗ W_1) = 1 + L(x)` and exact threshold `x = 1/(d-1)` (Theorem 3(b)) -/

/-- If `M ≥ 0` and `M * P = c • P` for a Hermitian projector `P` and `c > 0`, then `matLog M * P = log2 c • P`. -/
lemma matLog_mul_proj_of_mul_eq_smul {I : Type*} [Fintype I] [DecidableEq I]
    {M P : Matrix I I ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hMP : M * P = (c : ℂ) • P) :
    matLog M * P = ((log2 c : ℝ) : ℂ) • P := by
  have hMH := hM.isHermitian
  rw [matLog_eq_of_isHermitian hMH]
  have hspec := spectral_decomp_mat hMH
  have hU'U_raw := eigenvectorUnitary_mul_left hMH
  generalize (hMH.eigenvectorUnitary : Matrix I I ℂ) = U at hspec hU'U_raw ⊢
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU'U_raw
  have hinter : Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * (Uᴴ * P) =
      (Uᴴ * P) * Matrix.diagonal (fun _ : I => (c : ℂ)) := by
    calc Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * (Uᴴ * P)
        = Uᴴ * (U * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * Uᴴ) * P := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU'U_raw, Matrix.one_mul]
      _ = Uᴴ * (M * P) := by rw [← hspec, Matrix.mul_assoc]
      _ = Uᴴ * ((c : ℂ) • P) := by rw [hMP]
      _ = (Uᴴ * P) * ((c : ℂ) • 1) := by simp only [Matrix.mul_smul, Matrix.mul_one]
      _ = (Uᴴ * P) * Matrix.diagonal (fun _ : I => (c : ℂ)) := by
          congr 1; ext i j; by_cases h : i = j <;> simp [h]
  have hf := diagonal_intertwine_map (fun x => if 0 < x then log2 x else 0)
    hMH.eigenvalues (fun _ => c) (Uᴴ * P) hinter
  calc U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ * P
      = U * (Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * (Uᴴ * P)) := by
        simp only [Matrix.mul_assoc]
    _ = U * ((Uᴴ * P) * Matrix.diagonal (fun _ : I => ((if 0 < c then log2 c else 0 : ℝ) : ℂ))) := by rw [hf]
    _ = U * ((Uᴴ * P) * (((log2 c : ℝ) : ℂ) • 1)) := by
        congr 2; ext i j; by_cases h : i = j <;> simp [h, hc]
    _ = ((log2 c : ℝ) : ℂ) • ((U * Uᴴ) * P) := by
        simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
    _ = ((log2 c : ℝ) : ℂ) • P := by rw [hUU', Matrix.one_mul]

/-- Monomial-group pure product vector `w_{π, s}(i, j) = ζ_{s_i} δ_{j, π(i)}` on `Fin d × Fin d`. -/
def monVec (d : ℕ) (π : Equiv.Perm (Fin d)) (s : Fin d → Fin 4) : Fin d × Fin d → ℂ :=
  fun p => if p.2 = π p.1 then fourthRoot (s p.1) else 0

/-- Finite monomial-group separable state `M_mon ∈ SEP (Fin d × Fin d) (Fin d × Fin d)`,
which agrees identically with `(T_W ⊗ T_W)(|Φ_d⟩⟨Φ_d| ⊗ |Φ_d⟩⟨Φ_d|)` on `(P_- ⊗ P_-) ⊕ (P_+ ⊗ P_-)`! -/
noncomputable def monMat (d : ℕ) :
    Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ :=
  ((1 / ((Nat.factorial d : ℝ) * (4 : ℝ) ^ d * (d : ℝ) ^ 2) : ℝ) : ℂ) •
    ∑ π : Equiv.Perm (Fin d), ∑ s : Fin d → Fin 4,
      outerProd (prodVec (monVec d π s) (monVec d π s))

lemma fourthRoot_norm_sq (k : Fin 4) : ‖fourthRoot k‖ ^ 2 = 1 := by
  fin_cases k <;> simp [fourthRoot]

lemma fourthRoot_conj_mul (k : Fin 4) : fourthRoot k * star (fourthRoot k) = 1 := by
  fin_cases k <;> simp [fourthRoot]

set_option maxHeartbeats 400000 in
lemma monMat_mem_SEP {d : ℕ} (hd : 1 ≤ d) :
    monMat d ∈ SEP (Fin d × Fin d) (Fin d × Fin d) := by
  have hfac : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have h4 : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  refine ⟨?_, ?_⟩
  · unfold monMat
    let e := Fintype.equivFin (Equiv.Perm (Fin d) × (Fin d → Fin 4))
    let m := Fintype.card (Equiv.Perm (Fin d) × (Fin d → Fin 4))
    let c₀ : ℝ := 1 / ((Nat.factorial d : ℝ) * (4 : ℝ) ^ d * (d : ℝ) ^ 2)
    refine ⟨m, fun _ => c₀, fun k => monVec d (e.symm k).1 (e.symm k).2,
      fun k => monVec d (e.symm k).1 (e.symm k).2, fun _ => by positivity, ?_⟩
    rw [Finset.smul_sum]
    have h1 : ∑ π : Equiv.Perm (Fin d), (c₀ : ℂ) • ∑ s : Fin d → Fin 4,
          outerProd (prodVec (monVec d π s) (monVec d π s)) =
        ∑ p : Equiv.Perm (Fin d) × (Fin d → Fin 4),
          (c₀ : ℂ) • kron (outerProd (monVec d p.1 p.2)) (outerProd (monVec d p.1 p.2)) := by
      simp_rw [Finset.smul_sum]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [kron, Matrix.kroneckerMap_apply, outerProd, prodVec, star_mul']; ring
    rw [h1, ← e.symm.sum_comp]
  · unfold monMat
    rw [Matrix.trace_smul, Matrix.trace_sum]
    have htr_each : ∀ (π : Equiv.Perm (Fin d)) (s : Fin d → Fin 4),
        (outerProd (prodVec (monVec d π s) (monVec d π s))).trace = ((d : ℝ) ^ 2 : ℂ) := fun π s => by
      rw [outerProd_trace]
      have hnorm : vecNormSq (monVec d π s) = (d : ℝ) := by
        simp only [vecNormSq, monVec, Fintype.sum_prod_type]
        have hinner : ∀ a : Fin d, (∑ b : Fin d, ‖if b = π a then fourthRoot (s a) else 0‖ ^ 2) = 1 := fun a => by
          rw [Finset.sum_eq_single (π a)]
          · simp [fourthRoot_norm_sq]
          · intro b _ hb; simp [hb]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp [hinner]
      have hprod : vecNormSq (prodVec (monVec d π s) (monVec d π s)) = vecNormSq (monVec d π s) * vecNormSq (monVec d π s) := by
        simp only [vecNormSq, prodVec, norm_mul, mul_pow, Fintype.sum_prod_type,
          ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hprod, hnorm, ← sq]; push_cast; rfl
    simp only [Matrix.trace_sum, htr_each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_perm, smul_eq_mul]
    push_cast
    have hne : (Nat.factorial d : ℂ) * (4 : ℂ) ^ d * (d : ℂ) ^ 2 ≠ 0 := by
      have h1 : (Nat.factorial d : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
      have h2 : (4 : ℂ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
      have h3 : (d : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (show d ≠ 0 by omega))
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
    field_simp [hne]

/-- Helper: sum of `fourthRoot (s a₁) * fourthRoot (s b₁) * star (fourthRoot (s c₁)) * star (fourthRoot (s e₁))`
over `s : Fin d → Fin 4` when `a₁ ≠ b₁`. -/
private lemma sum_fourthRoot_four_ne {d : ℕ} (a₁ b₁ c₁ e₁ : Fin d) (hab : a₁ ≠ b₁) :
    (∑ s : Fin d → Fin 4,
      fourthRoot (s a₁) * fourthRoot (s b₁) * star (fourthRoot (s c₁)) * star (fourthRoot (s e₁))) =
    if (c₁ = a₁ ∧ e₁ = b₁) ∨ (c₁ = b₁ ∧ e₁ = a₁) then (4 : ℂ) ^ d else 0 := by
  by_cases hmatch : (c₁ = a₁ ∧ e₁ = b₁) ∨ (c₁ = b₁ ∧ e₁ = a₁)
  · rw [if_pos hmatch]
    have h1 : ∀ s : Fin d → Fin 4,
        fourthRoot (s a₁) * fourthRoot (s b₁) * star (fourthRoot (s c₁)) * star (fourthRoot (s e₁)) = 1 := fun s => by
      rcases hmatch with ⟨hc, he⟩ | ⟨hc, he⟩
      · rw [hc, he]
        calc fourthRoot (s a₁) * fourthRoot (s b₁) * star (fourthRoot (s a₁)) * star (fourthRoot (s b₁))
            = (fourthRoot (s a₁) * star (fourthRoot (s a₁))) * (fourthRoot (s b₁) * star (fourthRoot (s b₁))) := by ring
          _ = 1 := by rw [fourthRoot_conj_mul, fourthRoot_conj_mul, mul_one]
      · rw [hc, he]
        calc fourthRoot (s a₁) * fourthRoot (s b₁) * star (fourthRoot (s b₁)) * star (fourthRoot (s a₁))
            = (fourthRoot (s a₁) * star (fourthRoot (s a₁))) * (fourthRoot (s b₁) * star (fourthRoot (s b₁))) := by ring
          _ = 1 := by rw [fourthRoot_conj_mul, fourthRoot_conj_mul, mul_one]
    calc ∑ s : Fin d → Fin 4,
          fourthRoot (s a₁) * fourthRoot (s b₁) * star (fourthRoot (s c₁)) * star (fourthRoot (s e₁))
        = ∑ _s : Fin d → Fin 4, (1 : ℂ) := Finset.sum_congr rfl fun s _ => h1 s
      _ = (4 : ℂ) ^ d := by simp [Fintype.card_fun, Fintype.card_fin]
  · rw [if_neg hmatch]
    -- There exists a coordinate `k : Fin d` whose net multiplicity among `(+, +; -, -)` is `±1` or `±2` (mod 4)
    -- Specifically, check `a₁`: its net count is `1 - [c₁=a₁] - [e₁=a₁] ∈ {1, 0, -1}`.
    -- If `c₁ ≠ a₁ ∧ e₁ ≠ a₁`, `a₁` has net count `+1`.
    -- If `c₁ = a₁ ∧ e₁ = a₁`, `a₁` has net count `-1`.
    -- If exactly one of `c₁, e₁` equals `a₁`, then the other is `≠ b₁` (by `¬ hmatch`), so `b₁` has net count `+1`!
    have hex : ∃ k : Fin d, ∀ (s : Fin d → Fin 4),
        (∑ r : Fin 4,
          fourthRoot (Function.update s k r a₁) * fourthRoot (Function.update s k r b₁) *
          star (fourthRoot (Function.update s k r c₁)) * star (fourthRoot (Function.update s k r e₁))) = 0 := by
      have hsum1 : ∑ r : Fin 4, fourthRoot r = 0 := by simpa using fourthRoot_sum_pow 1 (Or.inl rfl)
      have hsum_star1 : ∑ r : Fin 4, star (fourthRoot r) = 0 := by
        rw [← star_sum, hsum1, star_zero]
      by_cases hca : c₁ = a₁ <;> by_cases hea : e₁ = a₁
      · refine ⟨a₁, fun s => ?_⟩
        rw [hca, hea]
        have hrew : ∀ r : Fin 4,
            fourthRoot (Function.update s a₁ r a₁) * fourthRoot (Function.update s a₁ r b₁) *
            star (fourthRoot (Function.update s a₁ r a₁)) * star (fourthRoot (Function.update s a₁ r a₁)) =
            (fourthRoot (s b₁)) * star (fourthRoot r) := fun r => by
          simp only [Function.update_self, Function.update_of_ne (Ne.symm hab)]
          calc fourthRoot r * fourthRoot (s b₁) * star (fourthRoot r) * star (fourthRoot r)
              = (fourthRoot r * star (fourthRoot r)) * fourthRoot (s b₁) * star (fourthRoot r) := by ring
            _ = fourthRoot (s b₁) * star (fourthRoot r) := by rw [fourthRoot_conj_mul, one_mul]
        simp_rw [hrew, ← Finset.mul_sum, hsum_star1, mul_zero]
      · have heb : e₁ ≠ b₁ := fun h => hmatch (Or.inl ⟨hca, h⟩)
        refine ⟨b₁, fun s => ?_⟩
        rw [hca]
        have hrew : ∀ r : Fin 4,
            fourthRoot (Function.update s b₁ r a₁) * fourthRoot (Function.update s b₁ r b₁) *
            star (fourthRoot (Function.update s b₁ r a₁)) * star (fourthRoot (Function.update s b₁ r e₁)) =
            (fourthRoot (s a₁) * star (fourthRoot (s a₁)) * star (fourthRoot (s e₁))) * fourthRoot r := fun r => by
          simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne heb]; ring
        simp_rw [hrew, ← Finset.mul_sum, hsum1, mul_zero]
      · have hcb : c₁ ≠ b₁ := fun h => hmatch (Or.inr ⟨h, hea⟩)
        refine ⟨b₁, fun s => ?_⟩
        rw [hea]
        have hrew : ∀ r : Fin 4,
            fourthRoot (Function.update s b₁ r a₁) * fourthRoot (Function.update s b₁ r b₁) *
            star (fourthRoot (Function.update s b₁ r c₁)) * star (fourthRoot (Function.update s b₁ r a₁)) =
            (fourthRoot (s a₁) * star (fourthRoot (s c₁)) * star (fourthRoot (s a₁))) * fourthRoot r := fun r => by
          simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hcb]; ring
        simp_rw [hrew, ← Finset.mul_sum, hsum1, mul_zero]
      · refine ⟨a₁, fun s => ?_⟩
        have hrew : ∀ r : Fin 4,
            fourthRoot (Function.update s a₁ r a₁) * fourthRoot (Function.update s a₁ r b₁) *
            star (fourthRoot (Function.update s a₁ r c₁)) * star (fourthRoot (Function.update s a₁ r e₁)) =
            (fourthRoot (s b₁) * star (fourthRoot (s c₁)) * star (fourthRoot (s e₁))) * fourthRoot r := fun r => by
          simp only [Function.update_self, Function.update_of_ne (Ne.symm hab),
            Function.update_of_ne hca, Function.update_of_ne hea]; ring
        simp_rw [hrew, ← Finset.mul_sum, hsum1, mul_zero]
    obtain ⟨k, hk⟩ := hex
    -- Average over `r : Fin 4` via the bijection `s ↦ Function.update s k (s k + r)`?
    -- Simpler: `4 * ∑ s, f s = ∑ s, ∑ r, f (update s k r) = 0`!
    have h4mul : (4 : ℂ) * ∑ s : Fin d → Fin 4,
        fourthRoot (s a₁) * fourthRoot (s b₁) * star (fourthRoot (s c₁)) * star (fourthRoot (s e₁)) = 0 := by
      let f : (Fin d → Fin 4) → ℂ := fun s =>
        fourthRoot (s a₁) * fourthRoot (s b₁) * star (fourthRoot (s c₁)) * star (fourthRoot (s e₁))
      have hshift : ∀ r : Fin 4, ∑ s : Fin d → Fin 4, f (Function.update s k (s k + r)) = ∑ s, f s := fun r => by
        let e : (Fin d → Fin 4) ≃ (Fin d → Fin 4) :=
          { toFun := fun s => Function.update s k (s k + r)
            invFun := fun s => Function.update s k (s k - r)
            left_inv := fun s => by ext i; by_cases hi : i = k <;> simp [hi]
            right_inv := fun s => by ext i; by_cases hi : i = k <;> simp [hi] }
        exact e.sum_comp f
      have hsum_r : ∑ r : Fin 4, ∑ s : Fin d → Fin 4, f (Function.update s k (s k + r)) =
          (4 : ℂ) * ∑ s, f s := by
        simp_rw [hshift]; simp
      rw [← hsum_r, Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hequiv : ∑ r : Fin 4, f (Function.update s k (s k + r)) = ∑ r : Fin 4, f (Function.update s k r) := by
        exact Equiv.sum_comp (Equiv.addLeft (s k)) (fun r => f (Function.update s k r))
      rw [hequiv]; exact hk s
    exact (mul_eq_zero.mp h4mul).resolve_left (by norm_num)

/-- Number of permutations `π : Equiv.Perm (Fin d)` mapping `a₁ ↦ a₂` and `b₁ ↦ b₂` (for `a₁ ≠ b₁, a₂ ≠ b₂`)
equals `(d - 2)!`, i.e., `d * (d - 1) * card = d!`. -/
private lemma card_perm_map_two {d : ℕ} (hd : 2 ≤ d) (a₁ b₁ a₂ b₂ : Fin d)
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) :
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π a₁ = a₂ ∧ π b₁ = b₂)).card : ℝ) *
      ((d : ℝ) * ((d : ℝ) - 1)) = (Nat.factorial d : ℝ) := by
  -- Every pair `(a₂', b₂')` with `a₂' ≠ b₂'` has the same fiber size by left-multiplying by a permutation
  -- sending `(a₂, b₂) ↦ (a₂', b₂')`!
  let F : Fin d × Fin d → Finset (Equiv.Perm (Fin d)) := fun p =>
    Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π a₁ = p.1 ∧ π b₁ = p.2)
  let pairs : Finset (Fin d × Fin d) := Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2)
  have hsame : ∀ p ∈ pairs, (F p).card = (F (a₂, b₂)).card := by
    intro ⟨x, y⟩ hp
    have hxy : x ≠ y := (Finset.mem_filter.mp hp).2
    -- Construct a permutation `τ` with `τ a₂ = x` and `τ b₂ = y` using swaps!
    let τ₁ : Equiv.Perm (Fin d) := Equiv.swap a₂ x
    let τ₂ : Equiv.Perm (Fin d) := Equiv.swap (τ₁ b₂) y
    let τ : Equiv.Perm (Fin d) := τ₂ * τ₁
    have hτa : τ a₂ = x := by
      have h1' : τ₁ a₂ = x := Equiv.swap_apply_left a₂ x
      have h2' : τ₁ b₂ ≠ x := by
        intro h; exact h2 (τ₁.injective (h1'.trans h.symm))
      simp [τ, h1', τ₂, Equiv.swap_apply_of_ne_of_ne h2'.symm hxy]
    have hτb : τ b₂ = y := by
      simp [τ, τ₂, Equiv.swap_apply_left]
    refine Finset.card_bij (fun π _ => τ⁻¹ * π) ?_ ?_ ?_
    · intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨hπa, hπb⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [Equiv.Perm.mul_apply, hπa, ← hτa]
      · simp [Equiv.Perm.mul_apply, hπb, ← hτb]
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
    · intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨hπa, hπb⟩
      refine ⟨τ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
      · simp [Equiv.Perm.mul_apply, hπa, hτa]
      · simp [Equiv.Perm.mul_apply, hπb, hτb]
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin d))) = pairs.biUnion F := by
    ext π; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff, pairs, F]
    exact ⟨(π a₁, π b₁), fun h => h1 (π.injective h), rfl, rfl⟩
  have hdisj : Set.PairwiseDisjoint (pairs : Set (Fin d × Fin d)) F := by
    intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro π hp hq
    rcases (Finset.mem_filter.mp hp).2 with ⟨hpa, hpb⟩
    rcases (Finset.mem_filter.mp hq).2 with ⟨hqa, hqb⟩
    exact hpq (Prod.ext (hpa.symm.trans hqa) (hpb.symm.trans hqb))
  have hcard_total : Nat.factorial d = pairs.card * (F (a₂, b₂)).card := by
    have h1' : (Finset.univ : Finset (Equiv.Perm (Fin d))).card = Nat.factorial d := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← h1', hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hsame, Finset.sum_const, smul_eq_mul]
  have hcard_pairs : (pairs.card : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
    have hcomp : pairs.card + (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)).card = d * d := by
      rw [← Finset.card_union_of_disjoint]
      · have hunion : pairs ∪ Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2) = Finset.univ := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, pairs, iff_true]
          exact ne_or_eq p.1 p.2
        rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      · rw [Finset.disjoint_filter]; intro p _ h1' h2'; exact h1' h2'
    have hdiag : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)).card = d := by
      refine (Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_).trans (by rw [Finset.card_univ, Fintype.card_fin])
      · intro p _; exact Finset.mem_univ _
      · intro p hp q hq h; exact Prod.ext h (by rw [(Finset.mem_filter.mp hp).2.symm, h, (Finset.mem_filter.mp hq).2])
      · intro i _; exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hnat : pairs.card = d * d - d := by omega
    rw [hnat, Nat.cast_sub (Nat.le_mul_self d), Nat.cast_mul]; ring
  have hreal : (Nat.factorial d : ℝ) = (pairs.card : ℝ) * ((F (a₂, b₂)).card : ℝ) := by
    exact_mod_cast hcard_total
  rw [hreal, hcard_pairs, mul_comm]

/-- Action of `monMat d` on `P_- ⊗ P_-`: `monMat d * (P_- ⊗ P_-) = (2 / (d³ (d - 1))) • (P_- ⊗ P_-)`. -/
lemma monMat_mul_antisym_antisym {d : ℕ} (hd : 2 ≤ d) :
    monMat d * tensorBipartite (antisymProj d) (antisymProj d) =
      ((2 / ((d : ℝ) ^ 3 * ((d : ℝ) - 1)) : ℝ) : ℂ) •
        tensorBipartite (antisymProj d) (antisymProj d) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hfac_ne : (Nat.factorial d : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  have h4_ne : (4 : ℂ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd1_ne : ((d : ℂ) - 1) ≠ 0 := by
    have h1 : (((d : ℝ) - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd1_pos.ne'
    simpa using h1
  -- Entry formula for `monMat d` when `a₁ ≠ b₁`:
  have hmon_ne : ∀ (a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ : Fin d), a₁ ≠ b₁ →
      monMat d ((a₁, a₂), (b₁, b₂)) ((c₁, c₂), (e₁, e₂)) =
        if a₂ ≠ b₂ ∧ (((c₁, c₂) = (a₁, a₂) ∧ (e₁, e₂) = (b₁, b₂)) ∨
                      ((c₁, c₂) = (b₁, b₂) ∧ (e₁, e₂) = (a₁, a₂))) then
          ((1 / ((d : ℝ) ^ 3 * ((d : ℝ) - 1)) : ℝ) : ℂ)
        else 0 := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ hab
    unfold monMat
    simp only [Matrix.smul_apply, Matrix.sum_apply, outerProd, prodVec, monVec, Matrix.of_apply, smul_eq_mul]
    have hsplit : (∑ π : Equiv.Perm (Fin d), ∑ s : Fin d → Fin 4,
        (if a₂ = π a₁ then fourthRoot (s a₁) else 0) * (if b₂ = π b₁ then fourthRoot (s b₁) else 0) *
        star ((if c₂ = π c₁ then fourthRoot (s c₁) else 0) * (if e₂ = π e₁ then fourthRoot (s e₁) else 0))) =
        (∑ π : Equiv.Perm (Fin d), if a₂ = π a₁ ∧ b₂ = π b₁ ∧ c₂ = π c₁ ∧ e₂ = π e₁ then (1 : ℂ) else 0) *
        (∑ s : Fin d → Fin 4, fourthRoot (s a₁) * fourthRoot (s b₁) * star (fourthRoot (s c₁)) * star (fourthRoot (s e₁))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases hπ : a₂ = π a₁ ∧ b₂ = π b₁ ∧ c₂ = π c₁ ∧ e₂ = π e₁
      · rcases hπ with ⟨h1, h2, h3, h4⟩
        simp only [h1, h2, h3, h4, ↓reduceIte, one_mul, and_self, star_mul']
        refine Finset.sum_congr rfl fun s _ => by ring
      · simp only [hπ, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases h1 : a₂ = π a₁ <;> by_cases h2 : b₂ = π b₁ <;> by_cases h3 : c₂ = π c₁ <;> by_cases h4 : e₂ = π e₁
        · exact absurd ⟨h1, h2, h3, h4⟩ hπ
        all_goals simp [h1, h2, h3, h4]
    rw [hsplit, sum_fourthRoot_four_ne a₁ b₁ c₁ e₁ hab]
    by_cases hcond : a₂ ≠ b₂ ∧ (((c₁, c₂) = (a₁, a₂) ∧ (e₁, e₂) = (b₁, b₂)) ∨ ((c₁, c₂) = (b₁, b₂) ∧ (e₁, e₂) = (a₁, a₂)))
    · rw [if_pos hcond]
      rcases hcond with ⟨ha₂b₂, ⟨hca, heb⟩ | ⟨hcb, hea⟩⟩
      · rcases Prod.mk.inj hca.symm with ⟨rfl, rfl⟩; rcases Prod.mk.inj heb.symm with ⟨rfl, rfl⟩
        simp only [and_self, true_or, ↓reduceIte]
        have hcnt : (∑ π : Equiv.Perm (Fin d), if a₂ = π a₁ ∧ b₂ = π b₁ ∧ a₂ = π a₁ ∧ b₂ = π b₁ then (1 : ℂ) else 0) =
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π a₁ = a₂ ∧ π b₁ = b₂)).card : ℂ) := by
          simp only [Finset.sum_boole, Nat.cast_inj]
          congr 1; ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hcnt]
        have hcard := card_perm_map_two hd a₁ b₁ a₂ b₂ hab ha₂b₂
        have hcard_c : ((Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π a₁ = a₂ ∧ π b₁ = b₂)).card : ℂ) *
            ((d : ℂ) * ((d : ℂ) - 1)) = (Nat.factorial d : ℂ) := by exact_mod_cast hcard
        push_cast
        have hcard_eq : ((Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π a₁ = a₂ ∧ π b₁ = b₂)).card : ℂ) =
            (Nat.factorial d : ℂ) / ((d : ℂ) * ((d : ℂ) - 1)) := eq_div_of_mul_eq (mul_ne_zero hd_ne hd1_ne) hcard_c
        rw [hcard_eq]; field_simp [hfac_ne, h4_ne, hd_ne, hd1_ne]
      · rcases Prod.mk.inj hcb.symm with ⟨rfl, rfl⟩; rcases Prod.mk.inj hea.symm with ⟨rfl, rfl⟩
        simp only [and_self, or_true, ↓reduceIte]
        have hcnt : (∑ π : Equiv.Perm (Fin d), if a₂ = π a₁ ∧ b₂ = π b₁ ∧ b₂ = π b₁ ∧ a₂ = π a₁ then (1 : ℂ) else 0) =
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π a₁ = a₂ ∧ π b₁ = b₂)).card : ℂ) := by
          simp only [Finset.sum_boole, Nat.cast_inj]
          congr 1; ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hcnt]
        have hcard := card_perm_map_two hd a₁ b₁ a₂ b₂ hab ha₂b₂
        have hcard_c : ((Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π a₁ = a₂ ∧ π b₁ = b₂)).card : ℂ) *
            ((d : ℂ) * ((d : ℂ) - 1)) = (Nat.factorial d : ℂ) := by exact_mod_cast hcard
        push_cast
        have hcard_eq : ((Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π a₁ = a₂ ∧ π b₁ = b₂)).card : ℂ) =
            (Nat.factorial d : ℂ) / ((d : ℂ) * ((d : ℂ) - 1)) := eq_div_of_mul_eq (mul_ne_zero hd_ne hd1_ne) hcard_c
        rw [hcard_eq]; field_simp [hfac_ne, h4_ne, hd_ne, hd1_ne]
    · rw [if_neg hcond]
      by_cases h1 : (c₁ = a₁ ∧ e₁ = b₁) ∨ (c₁ = b₁ ∧ e₁ = a₁)
      · rw [if_pos h1]
        have hsum0 : (∑ π : Equiv.Perm (Fin d), if a₂ = π a₁ ∧ b₂ = π b₁ ∧ c₂ = π c₁ ∧ e₂ = π e₁ then (1 : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun π _ => ?_
          rw [if_neg]; rintro ⟨ha, hb, hc, he⟩
          have ha₂b₂ : a₂ ≠ b₂ := fun h => hab (π.injective (ha.symm.trans (h.trans hb)))
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcond ⟨ha₂b₂, Or.inl ⟨Prod.ext rfl (hc.trans ha.symm), Prod.ext rfl (he.trans hb.symm)⟩⟩
          · exact hcond ⟨ha₂b₂, Or.inr ⟨Prod.ext rfl (hc.trans hb.symm), Prod.ext rfl (he.trans ha.symm)⟩⟩
        rw [hsum0, zero_mul, mul_zero]
      · rw [if_neg h1, mul_zero, mul_zero]
  -- Also when `a₁ = b₁` and `c₁ ≠ e₁`, `monMat d ((a₁, a₂), (a₁, b₂)) ((c₁, c₂), (e₁, e₂)) = 0`!
  have hmon_eq_ne : ∀ (a₁ a₂ b₂ c₁ c₂ e₁ e₂ : Fin d), c₁ ≠ e₁ →
      monMat d ((a₁, a₂), (a₁, b₂)) ((c₁, c₂), (e₁, e₂)) = 0 := by
    intro a₁ a₂ b₂ c₁ c₂ e₁ e₂ hce
    have hH : (monMat d).IsHermitian := (posSemidef_of_mem_coneSEP (monMat_mem_SEP (by omega)).1).isHermitian
    have hsym := congrFun (congrFun hH.eq ((a₁, a₂), (a₁, b₂))) ((c₁, c₂), (e₁, e₂))
    simp only [Matrix.conjTranspose_apply] at hsym
    rw [← hsym, hmon_ne c₁ c₂ e₁ e₂ a₁ a₂ a₁ b₂ hce]
    have hnot : ¬ (c₂ ≠ e₂ ∧ (((a₁, a₂) = (c₁, c₂) ∧ (a₁, b₂) = (e₁, e₂)) ∨ ((a₁, a₂) = (e₁, e₂) ∧ (a₁, b₂) = (c₁, c₂)))) := by
      rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact hce ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1)
      · exact hce ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1)
    rw [if_neg hnot, star_zero]
  -- Now evaluate `(monMat d * tensorBipartite (antisymProj d) (antisymProj d)) p q`!
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  -- Note `tensorBipartite (antisymProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂))` is 0 if `x₁ = y₁` or `x₂ = y₂`!
  have hP_zero : ∀ x₁ x₂ y₁ y₂ : Fin d, x₁ = y₁ ∨ x₂ = y₂ →
      tensorBipartite (antisymProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂)) = 0 := by
    intro x₁ x₂ y₁ y₂ hxy
    simp only [tensorBipartite, antisymProj, swapOp, Matrix.of_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    rcases hxy with rfl | rfl
    · have : (if x₁ = c₁ ∧ x₁ = e₁ then (1 : ℂ) else 0) - (if x₁ = e₁ ∧ x₁ = c₁ then 1 else 0) = 0 := by
        by_cases h1 : x₁ = c₁ <;> by_cases h2 : x₁ = e₁ <;> simp [h1, h2]
      rw [this, mul_zero, zero_mul]
    · have : (if x₂ = c₂ ∧ x₂ = e₂ then (1 : ℂ) else 0) - (if x₂ = e₂ ∧ x₂ = c₂ then 1 else 0) = 0 := by
        by_cases h1 : x₂ = c₂ <;> by_cases h2 : x₂ = e₂ <;> simp [h1, h2]
      rw [this, mul_zero, mul_zero]
  by_cases hab : a₁ = b₁
  · subst hab
    rw [hP_zero a₁ a₂ a₁ b₂ (Or.inl rfl), mul_zero]
    refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ =>
      Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
    by_cases hxy : x₁ = y₁
    · rw [hP_zero x₁ x₂ y₁ y₂ (Or.inl hxy), mul_zero]
    · rw [hmon_eq_ne a₁ a₂ b₂ x₁ x₂ y₁ y₂ hxy, zero_mul]
  · by_cases ha₂b₂ : a₂ = b₂
    · subst ha₂b₂
      rw [hP_zero a₁ a₂ b₁ a₂ (Or.inr rfl), mul_zero]
      refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ =>
        Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
      rw [hmon_ne a₁ a₂ b₁ a₂ x₁ x₂ y₁ y₂ hab]; simp
    · -- Both `a₁ ≠ b₁` and `a₂ ≠ b₂`: only `(x₁,x₂,y₁,y₂) = (a₁,a₂,b₁,b₂)` and `(b₁,b₂,a₁,a₂)` contribute!
      have hterm : ∀ x₁ x₂ y₁ y₂ : Fin d,
          monMat d ((a₁, a₂), (b₁, b₂)) ((x₁, x₂), (y₁, y₂)) *
            tensorBipartite (antisymProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂)) =
          if ((x₁, x₂) = (a₁, a₂) ∧ (y₁, y₂) = (b₁, b₂)) ∨ ((x₁, x₂) = (b₁, b₂) ∧ (y₁, y₂) = (a₁, a₂)) then
            ((1 / ((d : ℝ) ^ 3 * ((d : ℝ) - 1)) : ℝ) : ℂ) *
              tensorBipartite (antisymProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂))
          else 0 := fun x₁ x₂ y₁ y₂ => by
        rw [hmon_ne a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ hab]
        by_cases h : ((x₁, x₂) = (a₁, a₂) ∧ (y₁, y₂) = (b₁, b₂)) ∨ ((x₁, x₂) = (b₁, b₂) ∧ (y₁, y₂) = (a₁, a₂))
        · simp [ha₂b₂, h]
        · simp [ha₂b₂, h]
      simp_rw [hterm]
      -- Evaluate the sum over the two distinct 4-tuples `(a₁,a₂,b₁,b₂)` and `(b₁,b₂,a₁,a₂)`
      have hswapP : tensorBipartite (antisymProj d) (antisymProj d) ((b₁, b₂), (a₁, a₂)) ((c₁, c₂), (e₁, e₂)) =
          tensorBipartite (antisymProj d) (antisymProj d) ((a₁, a₂), (b₁, b₂)) ((c₁, c₂), (e₁, e₂)) := by
        simp only [tensorBipartite, antisymProj, swapOp, Matrix.of_apply, Matrix.smul_apply,
          Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
        have h1 : (if b₁ = c₁ ∧ a₁ = e₁ then (1 : ℂ) else 0) - (if b₁ = e₁ ∧ a₁ = c₁ then 1 else 0) =
            -((if a₁ = c₁ ∧ b₁ = e₁ then (1 : ℂ) else 0) - (if a₁ = e₁ ∧ b₁ = c₁ then 1 else 0)) := by
          simp only [and_comm]; ring
        have h2 : (if b₂ = c₂ ∧ a₂ = e₂ then (1 : ℂ) else 0) - (if b₂ = e₂ ∧ a₂ = c₂ then 1 else 0) =
            -((if a₂ = c₂ ∧ b₂ = e₂ then (1 : ℂ) else 0) - (if a₂ = e₂ ∧ b₂ = c₂ then 1 else 0)) := by
          simp only [and_comm]; ring
        rw [h1, h2]; ring
      have hsum2 : (∑ x₁ : Fin d, ∑ x₂ : Fin d, ∑ y₁ : Fin d, ∑ y₂ : Fin d,
          if ((x₁, x₂) = (a₁, a₂) ∧ (y₁, y₂) = (b₁, b₂)) ∨ ((x₁, x₂) = (b₁, b₂) ∧ (y₁, y₂) = (a₁, a₂)) then
            ((1 / ((d : ℝ) ^ 3 * ((d : ℝ) - 1)) : ℝ) : ℂ) *
              tensorBipartite (antisymProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂))
          else 0) =
          ((1 / ((d : ℝ) ^ 3 * ((d : ℝ) - 1)) : ℝ) : ℂ) *
            tensorBipartite (antisymProj d) (antisymProj d) ((a₁, a₂), (b₁, b₂)) ((c₁, c₂), (e₁, e₂)) +
          ((1 / ((d : ℝ) ^ 3 * ((d : ℝ) - 1)) : ℝ) : ℂ) *
            tensorBipartite (antisymProj d) (antisymProj d) ((b₁, b₂), (a₁, a₂)) ((c₁, c₂), (e₁, e₂)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b₁⟩)]
        have hrest : (∑ x₁ ∈ (Finset.univ.erase a₁).erase b₁, ∑ x₂ : Fin d, ∑ y₁ : Fin d, ∑ y₂ : Fin d,
            if ((x₁, x₂) = (a₁, a₂) ∧ (y₁, y₂) = (b₁, b₂)) ∨ ((x₁, x₂) = (b₁, b₂) ∧ (y₁, y₂) = (a₁, a₂)) then
              ((1 / ((d : ℝ) ^ 3 * ((d : ℝ) - 1)) : ℝ) : ℂ) *
                tensorBipartite (antisymProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂))
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun x₁ hx₁ => Finset.sum_eq_zero fun x₂ _ =>
            Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
          have hxb : x₁ ≠ b₁ := (Finset.mem_erase.mp hx₁).1
          have hxa : x₁ ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₁).2).1
          simp [hxa, hxb]
        rw [hrest, add_zero]
        congr 1
        · rw [Finset.sum_eq_single a₂]
          · rw [Finset.sum_eq_single b₁]
            · rw [Finset.sum_eq_single b₂]
              · simp
              · intro y₂ _ hy₂; simp [hab, hy₂]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro y₁ _ hy₁; refine Finset.sum_eq_zero fun y₂ _ => by simp [hab, hy₁]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x₂ _ hx₂; refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => by simp [hab, hx₂]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_eq_single b₂]
          · rw [Finset.sum_eq_single a₁]
            · rw [Finset.sum_eq_single a₂]
              · simp
              · intro y₂ _ hy₂; simp [Ne.symm hab, hy₂]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro y₁ _ hy₁; refine Finset.sum_eq_zero fun y₂ _ => by simp [Ne.symm hab, hy₁]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x₂ _ hx₂; refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => by simp [Ne.symm hab, hx₂]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum2, hswapP]; push_cast; ring

/-- Action of `monMat d` on `P_+ ⊗ P_-`: `monMat d * (P_+ ⊗ P_-) = 0`! -/
lemma monMat_mul_sym_antisym {d : ℕ} (hd : 2 ≤ d) :
    monMat d * tensorBipartite (symProj d) (antisymProj d) = 0 := by
  have h1 : ∀ (π : Equiv.Perm (Fin d)) (s : Fin d → Fin 4),
      outerProd (prodVec (monVec d π s) (monVec d π s)) * tensorBipartite (symProj d) (antisymProj d) = 0 := by
    intro π s
    -- `tensorBipartite (symProj d) (antisymProj d)` annihilates `prodVec (monVec d π s) (monVec d π s)`
    -- because swapping `(a₁,a₂) ↔ (b₁,b₂)` fixes `prodVec v v`, whereas `F ⊗ F` has eigenvalue `(+1)*(-1) = -1` on `P_+ ⊗ P_-`!
    ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
    simp only [Matrix.mul_apply, Matrix.zero_apply, outerProd, prodVec, Matrix.of_apply, Fintype.sum_prod_type]
    -- Show `∑ x₁ x₂ y₁ y₂, star (v(x₁,x₂) * v(y₁,y₂)) * (P_+ ⊗ P_-) ((x₁,x₂),(y₁,y₂)) ((c₁,c₂),(e₁,e₂)) = 0`
    let v := monVec d π s
    have hsum0 : (∑ x₁ : Fin d, ∑ x₂ : Fin d, ∑ y₁ : Fin d, ∑ y₂ : Fin d,
        star (v (x₁, x₂) * v (y₁, y₂)) *
          tensorBipartite (symProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂))) = 0 := by
      -- Pair each `((x₁,x₂),(y₁,y₂))` with `((y₁,y₂),(x₁,x₂))`: `v(x) v(y)` is symmetric, `P_+ ⊗ P_-` is antisymmetric!
      have hneg : (∑ x₁ : Fin d, ∑ x₂ : Fin d, ∑ y₁ : Fin d, ∑ y₂ : Fin d,
          star (v (x₁, x₂) * v (y₁, y₂)) *
            tensorBipartite (symProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂))) =
          -(∑ x₁ : Fin d, ∑ x₂ : Fin d, ∑ y₁ : Fin d, ∑ y₂ : Fin d,
          star (v (x₁, x₂) * v (y₁, y₂)) *
            tensorBipartite (symProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂))) := by
        let e : ((Fin d × Fin d) × (Fin d × Fin d)) ≃ ((Fin d × Fin d) × (Fin d × Fin d)) :=
          Equiv.prodComm (Fin d × Fin d) (Fin d × Fin d)
        have hLHS : (∑ x₁ : Fin d, ∑ x₂ : Fin d, ∑ y₁ : Fin d, ∑ y₂ : Fin d,
            star (v (x₁, x₂) * v (y₁, y₂)) *
              tensorBipartite (symProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂))) =
            ∑ p : (Fin d × Fin d) × (Fin d × Fin d),
              star (v p.1 * v p.2) * tensorBipartite (symProj d) (antisymProj d) p ((c₁, c₂), (e₁, e₂)) := by
          simp only [Fintype.sum_prod_type]
        rw [hLHS]
        conv_lhs => rw [← e.sum_comp]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ _ => ?_
        simp only [e, Equiv.prodComm_apply, Prod.swap_prod_mk]
        have hv : v (y₁, y₂) * v (x₁, x₂) = v (x₁, x₂) * v (y₁, y₂) := mul_comm _ _
        have hP : tensorBipartite (symProj d) (antisymProj d) ((y₁, y₂), (x₁, x₂)) ((c₁, c₂), (e₁, e₂)) =
            -tensorBipartite (symProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂)) := by
          simp only [tensorBipartite, symProj, antisymProj, swapOp, Matrix.of_apply, Matrix.smul_apply,
            Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
          have hA : (if y₁ = c₁ ∧ x₁ = e₁ then (1 : ℂ) else 0) + (if y₁ = e₁ ∧ x₁ = c₁ then 1 else 0) =
              (if x₁ = c₁ ∧ y₁ = e₁ then (1 : ℂ) else 0) + (if x₁ = e₁ ∧ y₁ = c₁ then 1 else 0) := by
            simp only [and_comm]; ring
          have hB : (if y₂ = c₂ ∧ x₂ = e₂ then (1 : ℂ) else 0) - (if y₂ = e₂ ∧ x₂ = c₂ then 1 else 0) =
              -((if x₂ = c₂ ∧ y₂ = e₂ then (1 : ℂ) else 0) - (if x₂ = e₂ ∧ y₂ = c₂ then 1 else 0)) := by
            simp only [and_comm]; ring
          rw [hA, hB]; ring
        rw [hv, hP, mul_neg]
      have h2 : (2 : ℂ) * (∑ x₁ : Fin d, ∑ x₂ : Fin d, ∑ y₁ : Fin d, ∑ y₂ : Fin d,
          star (v (x₁, x₂) * v (y₁, y₂)) *
            tensorBipartite (symProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂))) = 0 := by
        set S := ∑ x₁ : Fin d, ∑ x₂ : Fin d, ∑ y₁ : Fin d, ∑ y₂ : Fin d,
          star (v (x₁, x₂) * v (y₁, y₂)) *
            tensorBipartite (symProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂))
        calc (2 : ℂ) * S = S + S := by ring
          _ = S + (-S) := by rw [← hneg]
          _ = 0 := add_neg_cancel S
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hfac : (∑ x₁ : Fin d, ∑ x₂ : Fin d, ∑ y₁ : Fin d, ∑ y₂ : Fin d,
        v (a₁, a₂) * v (b₁, b₂) * star (v (x₁, x₂) * v (y₁, y₂)) *
          tensorBipartite (symProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂))) =
        (v (a₁, a₂) * v (b₁, b₂)) * (∑ x₁ : Fin d, ∑ x₂ : Fin d, ∑ y₁ : Fin d, ∑ y₂ : Fin d,
          star (v (x₁, x₂) * v (y₁, y₂)) *
            tensorBipartite (symProj d) (antisymProj d) ((x₁, x₂), (y₁, y₂)) ((c₁, c₂), (e₁, e₂))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ => by ring
    rw [hfac, hsum0, mul_zero]
  unfold monMat
  rw [Matrix.smul_mul, Matrix.sum_mul]
  have h0 : ∑ π : Equiv.Perm (Fin d), (∑ s : Fin d → Fin 4,
      outerProd (prodVec (monVec d π s) (monVec d π s))) * tensorBipartite (symProj d) (antisymProj d) = 0 := by
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [Matrix.sum_mul]
    exact Finset.sum_eq_zero fun s _ => h1 π s
  rw [h0, smul_zero]

lemma tensorBipartite_mul {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    (X₁ Y₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (X₂ Y₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    tensorBipartite X₁ X₂ * tensorBipartite Y₁ Y₂ = tensorBipartite (X₁ * Y₁) (X₂ * Y₂) := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
  simp only [Matrix.mul_apply, tensorBipartite, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ => by ring

private lemma marginal1_tensorBipartite {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    (X : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (Y : Matrix (A₂ × B₂) (A₂ × B₂) ℂ)
    (hY : Y.trace = 1) :
    marginal1 (tensorBipartite X Y) = X := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [marginal1, partialTraceRight, Matrix.submatrix_apply, Matrix.of_apply,
    tensorBipartite, regroupEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, ← Finset.mul_sum]
  have htr : (∑ a₂' : A₂, ∑ b₂' : B₂, Y (a₂', b₂') (a₂', b₂')) = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fintype.sum_prod_type] using hY
  rw [htr, mul_one]

private lemma marginal2_tensorBipartite {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    (X : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (Y : Matrix (A₂ × B₂) (A₂ × B₂) ℂ)
    (hX : X.trace = 1) :
    marginal2 (tensorBipartite X Y) = Y := by
  ext ⟨a₂, b₂⟩ ⟨a₂', b₂'⟩
  simp only [marginal2, partialTraceLeft, Matrix.submatrix_apply, Matrix.of_apply,
    tensorBipartite, regroupEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, ← Finset.sum_mul]
  have htr : (∑ a₁ : A₁, ∑ b₁ : B₁, X (a₁, b₁) (a₁, b₁)) = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fintype.sum_prod_type] using hX
  rw [htr, one_mul]

set_option maxHeartbeats 600000 in
/-- **Theorem 3(b) Sharpness (`eq:werner-sharp`)**:
For every `d ≥ 2` and `x ∈ [0, 1]`, `E_R(W_x ⊗ W_1) = 1 + L(x)`. -/
theorem werner_sharp_W1 {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    relEntEntang (tensorBipartite (wernerState d x) (wernerState d 1)) = 1 + wernerL d x := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hWx := wernerState_isDensityMatrix hd (by linarith) hx1
  have hW1 := wernerState_isDensityMatrix hd (x := 1) (by norm_num) (by norm_num)
  have hE1 : relEntEntang (wernerState d 1) = 1 := by
    have h := werner_relEntEntang hd (show (0 : ℝ) ≤ 1 by norm_num) le_rfl
    dsimp only at h
    rw [h]; norm_num [log2]
  have hz : IsDensityMatrix (tensorBipartite (wernerState d x) (wernerState d 1)) :=
    ⟨tensorBipartite_posSemidef hWx.1 hW1.1, by rw [tensorBipartite_trace, hWx.2, hW1.2, mul_one]⟩
  have hm1 : marginal1 (tensorBipartite (wernerState d x) (wernerState d 1)) = wernerState d x :=
    marginal1_tensorBipartite _ _ hW1.2
  have hm2 : marginal2 (tensorBipartite (wernerState d x) (wernerState d 1)) = wernerState d 1 :=
    marginal2_tensorBipartite _ _ hWx.2
  apply le_antisymm _ (by
    have hlow := (werner_peeling_bounds hd hx0 hx1 hz hm1).1
    rw [hm2, hE1] at hlow; exact hlow)
  -- Upper bound
  let a : ℝ := 1 / ((d - 1 : ℕ) : ℝ)
  let p : ℝ := (1 + x) / 2
  by_cases hxa : x ≤ a
  · -- When `x ≤ a`, `wernerL d x = E_R(W_x)`, so subadditivity gives `E_R(W_x ⊗ W_1) ≤ E_R(W_x) + 1 = 1 + L(x)`!
    have hL_eq : wernerL d x = relEntEntang (wernerState d x) := by
      rw [werner_relEntEntang hd hx0 hx1]
      dsimp [wernerL]; rw [min_eq_left hxa]
    have hsub := relEntEntang_subadd hWx hW1
    linarith
  · -- When `x > a` (so `d ≥ 3`), use `τ_θ := θ • monMat d + (1 - θ) • (W_0 ⊗ W_0) ∈ SEP`!
    push_neg at hxa
    have hd3 : 3 ≤ d := by
      by_contra hlt
      have hd2 : d = 2 := by omega
      have ha1 : a = 1 := by dsimp [a]; rw [hd2]; norm_num
      linarith
    have ha_pos : 0 < a := by
      have : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
      positivity
    have ha_lt1 : a < 1 := by
      dsimp [a]; rw [div_lt_one (by exact_mod_cast (show 0 < d - 1 by omega))]
      exact_mod_cast (show 1 < d - 1 by omega)
    let θ : ℝ := (x - a) / (1 - a)
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by dsimp [θ]; rw [div_le_one (by linarith)]; linarith
    have hW0_SEP := wernerState_zero_mem_SEP hd
    have hmon_SEP := monMat_mem_SEP (show 1 ≤ d by omega)
    let τ : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ :=
      (θ : ℂ) • monMat d + ((1 - θ : ℝ) : ℂ) • tensorBipartite (wernerState d 0) (wernerState d 0)
    have hτ_SEP : τ ∈ SEP (Fin d × Fin d) (Fin d × Fin d) := by
      have hWW := tensorBipartite_mem_SEP hW0_SEP hW0_SEP
      refine ⟨add_mem_coneSEP (smul_mem_coneSEP hmon_SEP.1 hθ0.le)
        (smul_mem_coneSEP hWW.1 (by linarith)), ?_⟩
      simp only [τ, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hmon_SEP.2, hWW.2, mul_one]
      push_cast; ring
    have hτ_psd : τ.PosSemidef := posSemidef_of_mem_coneSEP hτ_SEP.1
    let dm : ℝ := ((d * (d - 1) : ℕ) : ℝ) / 2
    let dp : ℝ := ((d * (d + 1) : ℕ) : ℝ) / 2
    have hdm_pos : 0 < dm := by
      have : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega); positivity
    have hdp_pos : 0 < dp := by
      have : 0 < d * (d + 1) := Nat.mul_pos (by omega) (by omega); positivity
    let P₁ := tensorBipartite (antisymProj d) (antisymProj d)
    let P₂ := tensorBipartite (symProj d) (antisymProj d)
    have hP₁_idem : P₁ * P₁ = P₁ := by dsimp [P₁]; rw [tensorBipartite_mul, antisymProj_idem]
    have hP₂_idem : P₂ * P₂ = P₂ := by dsimp [P₂]; rw [tensorBipartite_mul, symProj_idem, antisymProj_idem]
    have hP₁P₂ : P₁ * P₂ = 0 := by
      dsimp [P₁, P₂]; rw [tensorBipartite_mul, antisymProj_mul_symProj]
      ext p q; simp [tensorBipartite]
    have hP₂P₁ : P₂ * P₁ = 0 := by
      dsimp [P₁, P₂]; rw [tensorBipartite_mul, symProj_mul_antisymProj]
      ext p q; simp [tensorBipartite]
    have hP₁_tr : P₁.trace = ((dm * dm : ℝ) : ℂ) := by
      dsimp [P₁, dm]; rw [tensorBipartite_trace, antisymProj_trace d (by omega)]; push_cast; rfl
    have hP₂_tr : P₂.trace = ((dp * dm : ℝ) : ℂ) := by
      dsimp [P₂, dp, dm]; rw [tensorBipartite_trace, symProj_trace d, antisymProj_trace d (by omega)]; push_cast; rfl
    -- Exact decomposition `W_x ⊗ W_1 = (p / (dm * dm)) • P₁ + ((1 - p) / (dp * dm)) • P₂`
    have hWxW1 : tensorBipartite (wernerState d x) (wernerState d 1) =
        ((p / (dm * dm) : ℝ) : ℂ) • P₁ + (((1 - p) / (dp * dm) : ℝ) : ℂ) • P₂ := by
      have hW1_eq : wernerState d 1 = ((1 / dm : ℝ) : ℂ) • antisymProj d := by
        unfold wernerState; norm_num [dm]
      have hWx_eq : wernerState d x = ((p / dm : ℝ) : ℂ) • antisymProj d + (((1 - p) / dp : ℝ) : ℂ) • symProj d := rfl
      rw [hW1_eq, hWx_eq]
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
      simp only [tensorBipartite, P₁, P₂, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : ((p / dm : ℝ) : ℂ) * ((1 / dm : ℝ) : ℂ) = ((p / (dm * dm) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; ring
      have h2 : (((1 - p) / dp : ℝ) : ℂ) * ((1 / dm : ℝ) : ℂ) = (((1 - p) / (dp * dm) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; ring
      rw [← h1, ← h2]; ring
    -- Exact action of `τ` on `P₁` and `P₂`!
    let c₁ : ℝ := p / (2 * (1 + a) * dm * dm)
    let c₂ : ℝ := (1 - p) / (2 * (1 - a) * dp * dm)
    have hc₁_pos : 0 < c₁ := by
      have hp_pos : 0 < p := by dsimp [p]; linarith
      positivity
    have hτP₁ : τ * P₁ = (c₁ : ℂ) • P₁ := by
      have hWW_P₁ : tensorBipartite (wernerState d 0) (wernerState d 0) * P₁ =
          ((1 / (4 * dm * dm) : ℝ) : ℂ) • P₁ := by
        dsimp [P₁]; rw [tensorBipartite_mul]
        have hW0_P : wernerState d 0 * antisymProj d = ((1 / (2 * dm) : ℝ) : ℂ) • antisymProj d := by
          have hW0_eq : wernerState d 0 = (((1 / 2) / dm : ℝ) : ℂ) • antisymProj d +
              (((1 / 2) / dp : ℝ) : ℂ) • symProj d := by
            unfold wernerState; dsimp only [dm, dp]; norm_num
          rw [hW0_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, antisymProj_idem,
            symProj_mul_antisymProj, smul_zero, add_zero]
          congr 2; ring
        rw [hW0_P]
        ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁', c₂'⟩, ⟨e₁, e₂⟩⟩
        simp only [tensorBipartite, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
        have h1 : ((1 / (2 * dm) : ℝ) : ℂ) * ((1 / (2 * dm) : ℝ) : ℂ) = ((1 / (4 * dm * dm) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1; ring
        rw [← h1]; ring
      dsimp [τ]; rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      have hmon1 : monMat d * P₁ = ((2 / ((d : ℝ) ^ 3 * ((d : ℝ) - 1)) : ℝ) : ℂ) • P₁ :=
        monMat_mul_antisym_antisym hd
      rw [hmon1, hWW_P₁]
      have hdm_eq : dm = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
        dsimp [dm]; rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have ha_eq : a = 1 / ((d : ℝ) - 1) := by
        dsimp [a]; rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        linarith
      have hd2_ne : (d : ℝ) - 2 ≠ 0 := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        linarith
      have hval : θ * (2 / ((d : ℝ) ^ 3 * ((d : ℝ) - 1))) + (1 - θ) * (1 / (4 * dm * dm)) = c₁ := by
        dsimp [c₁, θ, p]; rw [hdm_eq, ha_eq]
        have h1m : (1 : ℝ) - 1 / ((d : ℝ) - 1) = ((d : ℝ) - 2) / ((d : ℝ) - 1) := by
          field_simp [hd1_ne]; ring
        have h1p : (1 : ℝ) + 1 / ((d : ℝ) - 1) = (d : ℝ) / ((d : ℝ) - 1) := by
          field_simp [hd1_ne]; ring
        rw [h1m, h1p]
        field_simp [hd_ne, hd1_ne, hd2_ne]; ring
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      rw [← hval]; push_cast; ring
    have hτP₂ : τ * P₂ = (c₂ : ℂ) • P₂ := by
      have hWW_P₂ : tensorBipartite (wernerState d 0) (wernerState d 0) * P₂ =
          ((1 / (4 * dp * dm) : ℝ) : ℂ) • P₂ := by
        dsimp [P₂]; rw [tensorBipartite_mul]
        have hW0_eq : wernerState d 0 = (((1 / 2) / dm : ℝ) : ℂ) • antisymProj d +
            (((1 / 2) / dp : ℝ) : ℂ) • symProj d := by
          unfold wernerState; dsimp only [dm, dp]; norm_num
        have hW0_Pm : wernerState d 0 * antisymProj d = ((1 / (2 * dm) : ℝ) : ℂ) • antisymProj d := by
          rw [hW0_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, antisymProj_idem,
            symProj_mul_antisymProj, smul_zero, add_zero]
          congr 2; ring
        have hW0_Pp : wernerState d 0 * symProj d = ((1 / (2 * dp) : ℝ) : ℂ) • symProj d := by
          rw [hW0_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, antisymProj_mul_symProj,
            symProj_idem, smul_zero, zero_add]
          congr 2; ring
        rw [hW0_Pp, hW0_Pm]
        ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁', c₂'⟩, ⟨e₁, e₂⟩⟩
        simp only [tensorBipartite, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
        have h1 : ((1 / (2 * dp) : ℝ) : ℂ) * ((1 / (2 * dm) : ℝ) : ℂ) = ((1 / (4 * dp * dm) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1; ring
        rw [← h1]; ring
      dsimp [τ]; rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      have hmon2 : monMat d * P₂ = 0 := monMat_mul_sym_antisym hd
      rw [hmon2, smul_zero, zero_add, hWW_P₂]
      have hval : (1 - θ) * (1 / (4 * dp * dm)) = c₂ := by
        dsimp [c₂, θ, p]
        have h1a : (1 : ℝ) - a ≠ 0 := by linarith
        field_simp [h1a, hdp_pos.ne', hdm_pos.ne']; ring
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      rw [← hval]; push_cast; ring
    -- `suppIncluded (W_x ⊗ W_1) τ`!
    have hsupp : suppIncluded (tensorBipartite (wernerState d x) (wernerState d 1)) τ := by
      intro v hv
      have hP₁v : P₁.mulVec v = 0 := by
        have hH : P₁.IsHermitian := by
          ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁', c₂'⟩, ⟨e₁, e₂⟩⟩
          simp only [Matrix.conjTranspose_apply, P₁, tensorBipartite, Matrix.of_apply, star_mul']
          have hA := congrFun (congrFun (antisymProj_isHermitian d).eq (a₁, b₁)) (c₁', e₁)
          have hB := congrFun (congrFun (antisymProj_isHermitian d).eq (a₂, b₂)) (c₂', e₂)
          simp only [Matrix.conjTranspose_apply] at hA hB
          rw [hA, hB]
        have hcomm : P₁ * τ = τ * P₁ := by
          have h1 := congrArg Matrix.conjTranspose hτP₁
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hH.eq, hτ_psd.isHermitian.eq,
            Complex.star_def, Complex.conj_ofReal] at h1
          exact h1.trans hτP₁.symm
        have h0 : ((c₁ : ℂ) • P₁).mulVec v = 0 := by
          rw [← hτP₁, ← hcomm, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
        rw [Matrix.smul_mulVec] at h0
        exact (smul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hc₁_pos.ne')
      rw [hWxW1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hP₁v, smul_zero, zero_add]
      by_cases hxlt : x < 1
      · have hc₂_pos : 0 < c₂ := by
          have h1p : 0 < 1 - p := by dsimp [p]; linarith
          have h1a : 0 < 1 - a := by linarith
          positivity
        have hP₂v : P₂.mulVec v = 0 := by
          have hH : P₂.IsHermitian := by
            ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁', c₂'⟩, ⟨e₁, e₂⟩⟩
            simp only [Matrix.conjTranspose_apply, P₂, tensorBipartite, Matrix.of_apply, star_mul']
            have hA := congrFun (congrFun (symProj_isHermitian d).eq (a₁, b₁)) (c₁', e₁)
            have hB := congrFun (congrFun (antisymProj_isHermitian d).eq (a₂, b₂)) (c₂', e₂)
            simp only [Matrix.conjTranspose_apply] at hA hB
            rw [hA, hB]
          have hcomm : P₂ * τ = τ * P₂ := by
            have h1 := congrArg Matrix.conjTranspose hτP₂
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hH.eq, hτ_psd.isHermitian.eq,
              Complex.star_def, Complex.conj_ofReal] at h1
            exact h1.trans hτP₂.symm
          have h0 : ((c₂ : ℂ) • P₂).mulVec v = 0 := by
            rw [← hτP₂, ← hcomm, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
          rw [Matrix.smul_mulVec] at h0
          exact (smul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hc₂_pos.ne')
        rw [hP₂v, smul_zero]
      · have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp hxlt)
        have hp_eq : 1 - p = 0 := by dsimp [p]; rw [hx_eq]; norm_num
        rw [hp_eq, zero_div, Complex.ofReal_zero, zero_smul]
    -- Now compute `D(W_x ⊗ W_1 ‖ τ) = 1 + wernerL d x`!
    refine le_trans (relEntEntang_le_qRelEnt hz hτ_SEP hsupp) ?_
    rw [qRelEnt_eq_trace_log hz.1 hτ_psd hsupp, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    -- `matLog (W_x ⊗ W_1) * P₁ = log2(p / (dm * dm)) • P₁`, `matLog τ * P₁ = log2 c₁ • P₁`, etc.
    have hzP₁ : tensorBipartite (wernerState d x) (wernerState d 1) * P₁ = ((p / (dm * dm) : ℝ) : ℂ) • P₁ := by
      rw [hWxW1, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hP₁_idem, hP₂P₁, smul_zero, add_zero]
    have hzP₂ : tensorBipartite (wernerState d x) (wernerState d 1) * P₂ = (((1 - p) / (dp * dm) : ℝ) : ℂ) • P₂ := by
      rw [hWxW1, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hP₁P₂, hP₂_idem, smul_zero, zero_add]
    have hlogzP₁ := matLog_mul_proj_of_mul_eq_smul hz.1 (div_pos (show 0 < p by dsimp [p]; linarith) (mul_pos hdm_pos hdm_pos)) hzP₁
    have hlogτP₁ := matLog_mul_proj_of_mul_eq_smul hτ_psd hc₁_pos hτP₁
    have hL_eq : wernerL d x = p * log2 (1 + a) + (1 - p) * log2 (1 - a) := by
      dsimp [wernerL]; rw [min_eq_right hxa.le]
    rw [hL_eq]
    -- Compute `(W_x ⊗ W_1) * (matLog (W_x ⊗ W_1))` and `(W_x ⊗ W_1) * (matLog τ)` using `P₁ * matLog M = (matLog M * P₁)ᴴ`
    have hP₁_log_tr : ∀ (M : Matrix _ _ ℂ) (v : ℝ), M.PosSemidef → matLog M * P₁ = ((v : ℝ) : ℂ) • P₁ →
        (P₁ * matLog M).trace.re = v * (dm * dm) := fun M v hM hMP => by
      rw [Matrix.trace_mul_comm, hMP, Matrix.trace_smul, hP₁_tr, smul_eq_mul,
        Complex.re_ofReal_mul, Complex.ofReal_re]
    have hP₂_log_tr : ∀ (M : Matrix _ _ ℂ) (v : ℝ), M.PosSemidef → matLog M * P₂ = ((v : ℝ) : ℂ) • P₂ →
        (P₂ * matLog M).trace.re = v * (dp * dm) := fun M v hM hMP => by
      rw [Matrix.trace_mul_comm, hMP, Matrix.trace_smul, hP₂_tr, smul_eq_mul,
        Complex.re_ofReal_mul, Complex.ofReal_re]
    have hlog_c1 : log2 (p / (dm * dm)) - log2 c₁ = 1 + log2 (1 + a) := by
      have hp_pos : 0 < p := by dsimp [p]; linarith
      unfold log2
      rw [← sub_div, ← Real.log_div (div_pos hp_pos (mul_pos hdm_pos hdm_pos)).ne' hc₁_pos.ne']
      have hratio : p / (dm * dm) / c₁ = 2 * (1 + a) := by
        dsimp [c₁]; field_simp [hp_pos.ne', hdm_pos.ne', (show (1 : ℝ) + a ≠ 0 by linarith)]
      rw [hratio, Real.log_mul two_ne_zero (by linarith), add_div, div_self (Real.log_pos one_lt_two).ne']
    by_cases hxlt : x < 1
    · have h1p_pos : 0 < 1 - p := by dsimp [p]; linarith
      have hc₂_pos : 0 < c₂ := by
        have h1a : 0 < 1 - a := by linarith
        positivity
      have hlogzP₂ := matLog_mul_proj_of_mul_eq_smul hz.1 (div_pos h1p_pos (mul_pos hdp_pos hdm_pos)) hzP₂
      have hlogτP₂ := matLog_mul_proj_of_mul_eq_smul hτ_psd hc₂_pos hτP₂
      have htr_z : (tensorBipartite (wernerState d x) (wernerState d 1) *
          matLog (tensorBipartite (wernerState d x) (wernerState d 1))).trace.re =
          p * log2 (p / (dm * dm)) + (1 - p) * log2 ((1 - p) / (dp * dm)) := by
        have hstep : (tensorBipartite (wernerState d x) (wernerState d 1) *
            matLog (tensorBipartite (wernerState d x) (wernerState d 1))).trace.re =
            ((((p / (dm * dm) : ℝ) : ℂ) • P₁ + (((1 - p) / (dp * dm) : ℝ) : ℂ) • P₂) *
              matLog (tensorBipartite (wernerState d x) (wernerState d 1))).trace.re := by
          rw [← hWxW1]
        rw [hstep]
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          hP₁_log_tr _ _ hz.1 hlogzP₁, hP₂_log_tr _ _ hz.1 hlogzP₂]
        rw [mul_comm (log2 (p / _)), ← mul_assoc, div_mul_cancel₀ _ (mul_pos hdm_pos hdm_pos).ne',
            mul_comm (log2 ((1 - p) / _)), ← mul_assoc, div_mul_cancel₀ _ (mul_pos hdp_pos hdm_pos).ne']
      have htr_τ : (tensorBipartite (wernerState d x) (wernerState d 1) * matLog τ).trace.re =
          p * log2 c₁ + (1 - p) * log2 c₂ := by
        conv_lhs => rw [hWxW1]
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          hP₁_log_tr _ _ hτ_psd hlogτP₁, hP₂_log_tr _ _ hτ_psd hlogτP₂]
        rw [mul_comm (log2 c₁), ← mul_assoc, div_mul_cancel₀ _ (mul_pos hdm_pos hdm_pos).ne',
            mul_comm (log2 c₂), ← mul_assoc, div_mul_cancel₀ _ (mul_pos hdp_pos hdm_pos).ne']
      have hlog_c2 : log2 ((1 - p) / (dp * dm)) - log2 c₂ = 1 + log2 (1 - a) := by
        unfold log2
        rw [← sub_div, ← Real.log_div (div_pos h1p_pos (mul_pos hdp_pos hdm_pos)).ne' hc₂_pos.ne']
        have hratio : (1 - p) / (dp * dm) / c₂ = 2 * (1 - a) := by
          dsimp [c₂]; field_simp [h1p_pos.ne', hdp_pos.ne', hdm_pos.ne', (show (1 : ℝ) - a ≠ 0 by linarith)]
        rw [hratio, Real.log_mul two_ne_zero (by linarith), add_div, div_self (Real.log_pos one_lt_two).ne']
      rw [htr_z, htr_τ]
      have hrew : p * log2 (p / (dm * dm)) + (1 - p) * log2 ((1 - p) / (dp * dm)) -
          (p * log2 c₁ + (1 - p) * log2 c₂) =
          p * (log2 (p / (dm * dm)) - log2 c₁) + (1 - p) * (log2 ((1 - p) / (dp * dm)) - log2 c₂) := by ring
      rw [hrew, hlog_c1, hlog_c2]; linarith
    · have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp hxlt)
      have hp_eq : p = 1 := by dsimp [p]; rw [hx_eq]; norm_num
      have hlogzP₁' : matLog (tensorBipartite (wernerState d x) (wernerState d 1)) * P₁ =
          ((log2 (1 / (dm * dm)) : ℝ) : ℂ) • P₁ := by rwa [hp_eq] at hlogzP₁
      have htr_z : (tensorBipartite (wernerState d x) (wernerState d 1) *
          matLog (tensorBipartite (wernerState d x) (wernerState d 1))).trace.re =
          log2 (1 / (dm * dm)) := by
        have hstep : (tensorBipartite (wernerState d x) (wernerState d 1) *
            matLog (tensorBipartite (wernerState d x) (wernerState d 1))).trace.re =
            ((((p / (dm * dm) : ℝ) : ℂ) • P₁ + (((1 - p) / (dp * dm) : ℝ) : ℂ) • P₂) *
              matLog (tensorBipartite (wernerState d x) (wernerState d 1))).trace.re := by
          rw [← hWxW1]
        rw [hstep]
        rw [hp_eq, sub_self, zero_div, Complex.ofReal_zero, zero_smul, add_zero, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hP₁_log_tr _ _ hz.1 hlogzP₁',
          mul_comm (log2 _), ← mul_assoc, div_mul_cancel₀ _ (mul_pos hdm_pos hdm_pos).ne', one_mul]
      have htr_τ : (tensorBipartite (wernerState d x) (wernerState d 1) * matLog τ).trace.re = log2 c₁ := by
        conv_lhs => rw [hWxW1]
        rw [hp_eq, sub_self, zero_div, Complex.ofReal_zero, zero_smul, add_zero, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hP₁_log_tr _ _ hτ_psd hlogτP₁,
          mul_comm (log2 c₁), ← mul_assoc, div_mul_cancel₀ _ (mul_pos hdm_pos hdm_pos).ne', one_mul]
      rw [htr_z, htr_τ, hp_eq, sub_self, zero_mul, add_zero, one_mul]
      rw [hp_eq] at hlog_c1; exact hlog_c1.le

/-- Strict gap `L(x) < E_R(W_x)` whenever `1 / (d - 1) < x ≤ 1`. -/
theorem wernerL_lt_relEntEntang_of_gt {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hxa : 1 / ((d - 1 : ℕ) : ℝ) < x) (hx1 : x ≤ 1) :
    wernerL d x < relEntEntang (wernerState d x) := by
  let a : ℝ := 1 / ((d - 1 : ℕ) : ℝ)
  let p : ℝ := (1 + x) / 2
  have ha_pos : 0 < a := by
    have : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
    positivity
  have hx0 : 0 ≤ x := le_trans ha_pos.le hxa.le
  rw [werner_relEntEntang hd hx0 hx1]
  dsimp [wernerL]; rw [min_eq_right hxa.le]
  by_cases hxlt : x < 1
  · -- `g(t) = p log2(1 + t) + (1 - p) log2(1 - t)` has strictly positive derivative `(x - t) / ((1 - t²) ln 2)` on `[a, x)`!
    let g : ℝ → ℝ := fun t => p * log2 (1 + t) + (1 - p) * log2 (1 - t)
    have hcont : ContinuousOn g (Set.Icc a x) := by
      refine ContinuousOn.add
        (ContinuousOn.mul continuousOn_const ((ContinuousOn.log (continuousOn_const.add continuousOn_id)
          fun t ht => by show (1 : ℝ) + t ≠ 0; linarith [ht.1]).div_const _))
        (ContinuousOn.mul continuousOn_const ((ContinuousOn.log (continuousOn_const.sub continuousOn_id)
          fun t ht => by show (1 : ℝ) - t ≠ 0; linarith [ht.2]).div_const _))
    have hderiv : ∀ t ∈ interior (Set.Icc a x), 0 < deriv g t := fun t ht => by
      rw [interior_Icc] at ht
      have h1 : HasDerivAt (fun u => p * log2 (1 + u)) (p / ((1 + t) * Real.log 2)) t := by
        have h0 : HasDerivAt (fun u => Real.log (1 + u) / Real.log 2) (1 / (1 + t) / Real.log 2) t := by
          simpa using (((hasDerivAt_id t).const_add 1).log (by show (1 : ℝ) + t ≠ 0; linarith [ht.1])).div_const (Real.log 2)
        have h2 : HasDerivAt (fun u => p * (Real.log (1 + u) / Real.log 2)) (p * (1 / (1 + t) / Real.log 2)) t :=
          h0.const_mul p
        have heq : p * (1 / (1 + t) / Real.log 2) = p / ((1 + t) * Real.log 2) := by
          field_simp [(show (1 : ℝ) + t ≠ 0 by linarith [ht.1]), (Real.log_pos one_lt_two).ne']
        rw [heq] at h2; exact h2
      have h2 : HasDerivAt (fun u => (1 - p) * log2 (1 - u)) (-(1 - p) / ((1 - t) * Real.log 2)) t := by
        have h0 : HasDerivAt (fun u => Real.log (1 - u) / Real.log 2) (-1 / (1 - t) / Real.log 2) t := by
          simpa using (((hasDerivAt_id t).const_sub 1).log (by show (1 : ℝ) - t ≠ 0; linarith [ht.2])).div_const (Real.log 2)
        have h3 : HasDerivAt (fun u => (1 - p) * (Real.log (1 - u) / Real.log 2)) ((1 - p) * (-1 / (1 - t) / Real.log 2)) t :=
          h0.const_mul (1 - p)
        have heq : (1 - p) * (-1 / (1 - t) / Real.log 2) = -(1 - p) / ((1 - t) * Real.log 2) := by
          field_simp [(show (1 : ℝ) - t ≠ 0 by linarith [ht.2]), (Real.log_pos one_lt_two).ne']
        rw [heq] at h3; exact h3
      have hdg : deriv g t = p / ((1 + t) * Real.log 2) + -(1 - p) / ((1 - t) * Real.log 2) :=
        (h1.add h2).deriv
      rw [hdg]
      have hsimp : p / ((1 + t) * Real.log 2) + -(1 - p) / ((1 - t) * Real.log 2) =
          (x - t) / ((1 + t) * (1 - t) * Real.log 2) := by
        dsimp [p]
        field_simp [(show (1 : ℝ) + t ≠ 0 by linarith [ht.1, ha_pos]),
          (show (1 : ℝ) - t ≠ 0 by linarith [ht.2, hxlt]),
          (Real.log_pos one_lt_two).ne']
        ring
      rw [hsimp]
      exact div_pos (by linarith [ht.2]) (mul_pos (mul_pos (by linarith [ht.1]) (by linarith [ht.2])) (Real.log_pos one_lt_two))
    exact strictMonoOn_of_deriv_pos (convex_Icc a x) hcont hderiv
      (Set.left_mem_Icc.mpr hxa.le) (Set.right_mem_Icc.mpr hxa.le) hxa
  · have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp hxlt)
    have ha_lt1 : ((d - 1 : ℕ) : ℝ)⁻¹ < 1 := by
      have : a < 1 := by linarith
      simpa [a] using this
    have ha_pos' : (0 : ℝ) < ((d - 1 : ℕ) : ℝ)⁻¹ := by simpa [a] using ha_pos
    rw [hx_eq]; norm_num
    unfold log2
    exact div_lt_div_of_pos_right (Real.log_lt_log (by linarith) (by linarith)) (Real.log_pos one_lt_two)

/-- **Theorem 3(b) Exact Single-Copy Threshold & Regularized Additivity (`thm:werner`(b))**:
For `d ≥ 2` and `x ∈ [0, 1]`:
1. `W_x` is single-copy additive with every finite-dimensional partner `ω` iff `x ≤ 1 / (d - 1)`.
2. Whenever `x ≤ 1 / (d - 1)`, `E_R^∞(W_x ⊗ ω) = E_R^∞(W_x) + E_R^∞(ω)` for every partner `ω`. -/
theorem werner_single_copy_threshold {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∀ (A' B' : Type) [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
       [Nonempty A'] [Nonempty B'] (ω : Matrix (A' × B') (A' × B') ℂ),
       IsDensityMatrix ω →
       relEntEntang (tensorBipartite (wernerState d x) ω) =
         relEntEntang (wernerState d x) + relEntEntang ω) ↔
    x ≤ 1 / ((d - 1 : ℕ) : ℝ) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hWx := wernerState_isDensityMatrix hd (by linarith) hx1
  constructor
  · intro hall
    by_contra hgt
    push_neg at hgt
    have hW1 := wernerState_isDensityMatrix hd (x := 1) (by norm_num) (by norm_num)
    have hadd := hall (Fin d) (Fin d) (wernerState d 1) hW1
    rw [werner_sharp_W1 hd hx0 hx1] at hadd
    have hE1 : relEntEntang (wernerState d 1) = 1 := by
      have h := werner_relEntEntang hd (show (0 : ℝ) ≤ 1 by norm_num) le_rfl
      dsimp only at h; rw [h]; norm_num [log2]
    rw [hE1] at hadd
    linarith [wernerL_lt_relEntEntang_of_gt hd hgt hx1]
  · intro hxa A' B' _ _ _ _ _ _ ω hω
    apply le_antisymm (relEntEntang_subadd hWx hω)
    have hz : IsDensityMatrix (tensorBipartite (wernerState d x) ω) :=
      ⟨tensorBipartite_posSemidef hWx.1 hω.1, by rw [tensorBipartite_trace, hWx.2, hω.2, mul_one]⟩
    have hm1 : marginal1 (tensorBipartite (wernerState d x) ω) = wernerState d x :=
      marginal1_tensorBipartite _ _ hω.2
    have hm2 : marginal2 (tensorBipartite (wernerState d x) ω) = ω :=
      marginal2_tensorBipartite _ _ hWx.2
    have hlow := (werner_peeling_bounds hd hx0 hx1 hz hm1).1
    rw [hm2] at hlow
    have hL_eq : wernerL d x = relEntEntang (wernerState d x) := by
      rw [werner_relEntEntang hd hx0 hx1]; dsimp [wernerL]; rw [min_eq_left hxa]
    linarith

theorem werner_reg_additive_below_threshold {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hx0 : 0 ≤ x) (hxa : x ≤ 1 / ((d - 1 : ℕ) : ℝ))
    {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    [Nonempty A'] [Nonempty B']
    {ω : Matrix (A' × B') (A' × B') ℂ} (hω : IsDensityMatrix ω) :
    regRelEntEntang (tensorBipartite (wernerState d x) ω) =
      regRelEntEntang (wernerState d x) + regRelEntEntang ω := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hx1 : x ≤ 1 := le_trans hxa (by
    rw [div_le_one (by exact_mod_cast (show 0 < d - 1 by omega))]
    exact_mod_cast (show 1 ≤ d - 1 by omega))
  have hWx := wernerState_isDensityMatrix hd (by linarith) hx1
  apply le_antisymm (regRelEntEntang_subadd hWx hω)
  have hz : IsDensityMatrix (tensorBipartite (wernerState d x) ω) :=
    ⟨tensorBipartite_posSemidef hWx.1 hω.1, by rw [tensorBipartite_trace, hWx.2, hω.2, mul_one]⟩
  have hm1 : marginal1 (tensorBipartite (wernerState d x) ω) = wernerState d x :=
    marginal1_tensorBipartite _ _ hω.2
  have hm2 : marginal2 (tensorBipartite (wernerState d x) ω) = ω :=
    marginal2_tensorBipartite _ _ hWx.2
  have hlow := (werner_peeling_bounds hd hx0 hx1 hz hm1).2
  rw [hm2] at hlow
  have hL_eq : wernerL d x = relEntEntang (wernerState d x) := by
    rw [werner_relEntEntang hd hx0 hx1]; dsimp [wernerL]; rw [min_eq_left hxa]
  linarith [regRelEntEntang_le_relEntEntang hWx]

/-! ### Part 5: Weak additivity for `x ≤ 2/d` and weak-vs-strong separation (Theorem 3(c)) -/

/-- Partial transpose of `bipartitePower n M` equals `bipartitePower n (partialTransposeRight M)`. -/
lemma partialTransposeRight_bipartitePower {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (n : ℕ) (M : Matrix (A × B) (A × B) ℂ) :
    partialTransposeRight (bipartitePower n M) = bipartitePower n (partialTransposeRight M) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [partialTransposeRight, bipartitePower]

/-- Trace of product with partial transpose: `Tr(X * Y) = Tr(X^Γ * Y^Γ)`. -/
lemma trace_mul_partialTransposeRight {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (X Y : Matrix (A × B) (A × B) ℂ) :
    (X * Y).trace = (partialTransposeRight X * partialTransposeRight Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTransposeRight, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  calc ∑ b₁ : B, ∑ a₂ : A, ∑ b₂ : B, X (a₁, b₁) (a₂, b₂) * Y (a₂, b₂) (a₁, b₁)
      = ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B, X (a₁, b₁) (a₂, b₂) * Y (a₂, b₂) (a₁, b₁) := Finset.sum_comm
    _ = ∑ a₂ : A, ∑ b₂ : B, ∑ b₁ : B, X (a₁, b₁) (a₂, b₂) * Y (a₂, b₂) (a₁, b₁) :=
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
    _ = ∑ b₂ : B, ∑ a₂ : A, ∑ b₁ : B, X (a₁, b₁) (a₂, b₂) * Y (a₂, b₂) (a₁, b₁) := Finset.sum_comm

private def arrowProdEquiv (n : ℕ) (A B : Type*) :
    (Fin n → A × B) ≃ (Fin n → A) × (Fin n → B) where
  toFun h := (fun k => (h k).1, fun k => (h k).2)
  invFun p k := (p.1 k, p.2 k)
  left_inv _ := rfl
  right_inv _ := rfl

/-- If `M` is Hermitian with all eigenvalues in `[-1, 1]`, then `1 - bipartitePower n M ≥ 0`. -/
lemma one_sub_bipartitePower_posSemidef {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {M : Matrix (A × B) (A × B) ℂ} (hMH : M.IsHermitian)
    (heig : ∀ j, -1 ≤ hMH.eigenvalues j ∧ hMH.eigenvalues j ≤ 1) (n : ℕ) :
    (1 - bipartitePower n M).PosSemidef := by
  -- Express `bipartitePower n M = U_n * D_n * U_nᴴ` where `U_n` is unitary (`(U ⊗ ... ⊗ U)`)
  -- and `D_n` is diagonal with entries `∏_k λ(f k) ∈ [-1, 1]`!
  let U : Matrix (A × B) (A × B) ℂ := hMH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hMH
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU'U
  let Un : Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ := bipartitePower n U
  have hUn'Un : Unᴴ * Un = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Un, bipartitePower,
      Matrix.of_apply, Prod.mk.injEq, Fintype.sum_prod_type]
    have hprod : (∑ f : Fin n → A, ∑ g : Fin n → B,
        star (∏ k : Fin n, U (f k, g k) (a₁ k, b₁ k)) * ∏ k : Fin n, U (f k, g k) (a₂ k, b₂ k)) =
        ∏ k : Fin n, (∑ x : A, ∑ y : B, star (U (x, y) (a₁ k, b₁ k)) * U (x, y) (a₂ k, b₂ k)) := by
      have hstep : ∀ (f : Fin n → A) (g : Fin n → B),
          star (∏ k : Fin n, U (f k, g k) (a₁ k, b₁ k)) * ∏ k : Fin n, U (f k, g k) (a₂ k, b₂ k) =
          ∏ k : Fin n, (star (U (f k, g k) (a₁ k, b₁ k)) * U (f k, g k) (a₂ k, b₂ k)) := fun f g => by
        rw [star_prod, ← Finset.prod_mul_distrib]
      simp_rw [hstep]
      have hbij : (∑ f : Fin n → A, ∑ g : Fin n → B,
          ∏ k : Fin n, (star (U (f k, g k) (a₁ k, b₁ k)) * U (f k, g k) (a₂ k, b₂ k))) =
          ∑ h : Fin n → A × B, ∏ k : Fin n, (star (U (h k) (a₁ k, b₁ k)) * U (h k) (a₂ k, b₂ k)) := by
        rw [← Fintype.sum_prod_type']
        exact (arrowProdEquiv n A B).symm.sum_comp
          (fun h : Fin n → A × B => ∏ k : Fin n, (star (U (h k) (a₁ k, b₁ k)) * U (h k) (a₂ k, b₂ k)))
      rw [hbij]
      rw [← Fintype.prod_sum (fun (k : Fin n) (xy : A × B) => star (U xy (a₁ k, b₁ k)) * U xy (a₂ k, b₂ k))]
      exact Finset.prod_congr rfl fun k _ => Fintype.sum_prod_type _
    rw [hprod]
    have hinner : ∀ k : Fin n, (∑ x : A, ∑ y : B, star (U (x, y) (a₁ k, b₁ k)) * U (x, y) (a₂ k, b₂ k)) =
        if a₁ k = a₂ k ∧ b₁ k = b₂ k then 1 else 0 := fun k => by
      have h := congrFun (congrFun hU'U (a₁ k, b₁ k)) (a₂ k, b₂ k)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] using h
    simp_rw [hinner]
    by_cases h : a₁ = a₂ ∧ b₁ = b₂
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [if_neg h]
      have hex : ∃ k : Fin n, ¬ (a₁ k = a₂ k ∧ b₁ k = b₂ k) := by
        by_contra hall; push_neg at hall
        exact h ⟨funext fun k => (hall k).1, funext fun k => (hall k).2⟩
      obtain ⟨k, hk⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  have hUnUn' : Un * Unᴴ = 1 := mul_eq_one_comm.mp hUn'Un
  let lam : (Fin n → A) × (Fin n → B) → ℝ := fun p => ∏ k : Fin n, hMH.eigenvalues (p.1 k, p.2 k)
  have hdecomp : bipartitePower n M = Un * Matrix.diagonal (fun p => (lam p : ℂ)) * Unᴴ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [bipartitePower, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Un, lam, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.ofReal_prod]
    have hM_entry : ∀ k : Fin n, M (a₁ k, b₁ k) (a₂ k, b₂ k) =
        ∑ p : A × B, U (a₁ k, b₁ k) p * (hMH.eigenvalues p : ℂ) * star (U (a₂ k, b₂ k) p) := fun k => by
      have h := congrFun (congrFun (spectral_decomp_mat hMH) (a₁ k, b₁ k)) (a₂ k, b₂ k)
      simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', U] using h
    simp_rw [hM_entry]
    rw [Fintype.prod_sum]
    rw [← (arrowProdEquiv n A B).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [arrowProdEquiv, Equiv.coe_fn_mk, star_prod, ← Finset.prod_mul_distrib]
  have h1sub : 1 - bipartitePower n M = Un * Matrix.diagonal (fun p => ((1 - lam p : ℝ) : ℂ)) * Unᴴ := by
    rw [hdecomp]
    calc 1 - Un * Matrix.diagonal (fun p => (lam p : ℂ)) * Unᴴ
        = Un * Matrix.diagonal (fun _ => (1 : ℂ)) * Unᴴ - Un * Matrix.diagonal (fun p => (lam p : ℂ)) * Unᴴ := by
          rw [Matrix.diagonal_one, Matrix.mul_one, hUnUn']
      _ = Un * Matrix.diagonal (fun p => ((1 - lam p : ℝ) : ℂ)) * Unᴴ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2; ext p q; by_cases h : p = q <;> simp [h]
  rw [h1sub]
  refine (Matrix.PosSemidef.diagonal fun p => Complex.zero_le_real.mpr ?_).mul_mul_conjTranspose_same Un
  have hprod_le : |lam p| ≤ 1 := by
    change |∏ k : Fin n, hMH.eigenvalues (p.1 k, p.2 k)| ≤ 1
    rw [Finset.abs_prod]
    have h1 : ∀ s : Finset (Fin n), 0 ≤ (∏ k ∈ s, |hMH.eigenvalues (p.1 k, p.2 k)|) ∧
        (∏ k ∈ s, |hMH.eigenvalues (p.1 k, p.2 k)|) ≤ 1 := fun s =>
      Finset.induction_on s ⟨by norm_num, by norm_num⟩ fun a s' ha ih => by
        rw [Finset.prod_insert ha]
        have ha1 : |hMH.eigenvalues (p.1 a, p.2 a)| ≤ 1 := abs_le.mpr (heig _)
        exact ⟨mul_nonneg (abs_nonneg _) ih.1, by nlinarith [abs_nonneg (hMH.eigenvalues (p.1 a, p.2 a))]⟩
    exact (h1 Finset.univ).2
  linarith [(abs_le.mp hprod_le).2]

/-- Standalone helper: if `M ≥ 0` commutes with a Hermitian projector `P`, then `matLog M * P = matLog (M * P)`. -/
private lemma matLog_mul_proj_of_comm {I : Type*} [Fintype I] [DecidableEq I]
    {M P : Matrix I I ℂ} (hM : M.PosSemidef) (hPH : P.IsHermitian) (hP2 : P * P = P)
    (hcomm : M * P = P * M) :
    matLog M * P = matLog (M * P) := by
  have hMP_psd : (M * P).PosSemidef := by
    have h1 : M * P = P * M * Pᴴ := by rw [hPH.eq, ← hcomm, Matrix.mul_assoc, hP2]
    rw [h1]; exact hM.mul_mul_conjTranspose_same _
  have hMH := hM.isHermitian
  have hMPH := hMP_psd.isHermitian
  have hspecM := spectral_decomp_mat hMH
  have hspecMP := spectral_decomp_mat hMPH
  have hU'U := eigenvectorUnitary_mul_left hMH
  have hV'V := eigenvectorUnitary_mul_left hMPH
  rw [matLog_eq_of_isHermitian hMH, matLog_eq_of_isHermitian hMPH]
  generalize (hMH.eigenvectorUnitary : Matrix I I ℂ) = U at hspecM hU'U ⊢
  generalize (hMPH.eigenvectorUnitary : Matrix I I ℂ) = V at hspecMP hV'V ⊢
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU'U
  have hVV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV'V
  have hinter1 : Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * (Vᴴ * P * U) =
      (Vᴴ * P * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) := by
    calc Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * (Vᴴ * P * U)
        = Vᴴ * (V * Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * Vᴴ) * P * U := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hV'V, Matrix.one_mul]
      _ = Vᴴ * (M * P) * P * U := by rw [← hspecMP]
      _ = Vᴴ * P * M * U := by
          calc Vᴴ * (M * P) * P * U = Vᴴ * M * (P * P) * U := by simp only [Matrix.mul_assoc]
            _ = Vᴴ * (M * P) * U := by rw [hP2]; simp only [Matrix.mul_assoc]
            _ = Vᴴ * P * M * U := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * P * (U * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * Uᴴ) * U := by
          rw [← hspecM]
      _ = (Vᴴ * P * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) := by
          calc _ = (Vᴴ * P * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU'U, Matrix.mul_one]
  have hf1 := diagonal_intertwine_map (fun y => if 0 < y then log2 y else 0)
    hMPH.eigenvalues hMH.eigenvalues (Vᴴ * P * U) hinter1
  have hinter2 : Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * (Vᴴ * (1 - P)) =
      (Vᴴ * (1 - P)) * Matrix.diagonal (fun _ : I => ((0 : ℝ) : ℂ)) := by
    have h0 : (M * P) * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, hP2, sub_self]
    calc Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * (Vᴴ * (1 - P))
        = Vᴴ * (V * Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * Vᴴ) * (1 - P) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hV'V, Matrix.one_mul]
      _ = Vᴴ * ((M * P) * (1 - P)) := by rw [← hspecMP, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero]
      _ = _ := by simp
  have hf2 := diagonal_intertwine_map (fun y => if 0 < y then log2 y else 0)
    hMPH.eigenvalues (fun _ => 0) (Vᴴ * (1 - P)) hinter2
  have hlog_Q : V * Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) *
      Vᴴ * P = V * Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) * Vᴴ := by
    have hkill : V * Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) *
        Vᴴ * (1 - P) = 0 := by
      calc _ = V * (Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) *
            (Vᴴ * (1 - P))) := by simp only [Matrix.mul_assoc]
        _ = V * ((Vᴴ * (1 - P)) * Matrix.diagonal (fun _ => ((if 0 < (0 : ℝ) then log2 0 else 0 : ℝ) : ℂ))) := by rw [hf2]
        _ = 0 := by simp
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hkill; exact hkill.symm
  have hinter_c : Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * (Uᴴ * P * U) =
      (Uᴴ * P * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) := by
    calc Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * (Uᴴ * P * U)
        = Uᴴ * (U * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * Uᴴ) * P * U := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
      _ = Uᴴ * (M * P) * U := by rw [← hspecM]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (P * M) * U := by rw [hcomm]
      _ = Uᴴ * P * (U * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * Uᴴ) * U := by
          rw [← hspecM]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * P * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) := by
          calc _ = (Uᴴ * P * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU'U, Matrix.mul_one]
  have hfc := diagonal_intertwine_map (fun y => if 0 < y then log2 y else 0)
    hMH.eigenvalues hMH.eigenvalues (Uᴴ * P * U) hinter_c
  have hcomm_log : U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ * P =
      P * (U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ) := by
    symm
    calc P * (U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ)
        = U * ((Uᴴ * P * U) * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hUU', Matrix.one_mul]
      _ = U * (Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * (Uᴴ * P * U)) * Uᴴ := by
          rw [← hfc]
      _ = _ := by
          calc _ = U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ * P * (U * Uᴴ) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hUU', Matrix.mul_one]
  rw [← hlog_Q, hcomm_log]
  calc P * (U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ)
      = V * (Vᴴ * P * U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V Vᴴ, hVV', Matrix.one_mul]
    _ = V * (Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) * (Vᴴ * P * U)) * Uᴴ := by
        rw [← hf1]
    _ = V * Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) * Vᴴ * P := by
        calc _ = V * Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) * Vᴴ * P * (U * Uᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU', Matrix.mul_one]

set_option maxHeartbeats 600000 in
/-- **Theorem 3(c) Weak Additivity for `x ≤ 2 / d` (`thm:werner`(c))**:
For every `d ≥ 2`, `0 ≤ x ≤ 2 / d` (`x ≤ 1`), and `n ≥ 1`,
`E_R(W_x^{⊗n}) = n E_R(W_x)`. -/
theorem werner_weak_additivity {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hx0 : 0 ≤ x) (hx2d : x ≤ 2 / (d : ℝ)) (hx1 : x ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    relEntEntang (bipartitePower n (wernerState d x)) = (n : ℝ) * relEntEntang (wernerState d x) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hWx := wernerState_isDensityMatrix hd (by linarith) hx1
  have hWxn := bipartitePower_isDensityMatrix n hWx
  -- Upper bound by subadditivity `E_R(W_x^{⊗n}) ≤ n E_R(W_x)`
  have hup : relEntEntang (bipartitePower n (wernerState d x)) ≤ (n : ℝ) * relEntEntang (wernerState d x) := by
    clear hx2d hn
    induction n with
    | zero =>
      rw [bipartitePower_zero_eq_one]; simp only [Nat.cast_zero, zero_mul]
      have h1_dm : IsDensityMatrix (1 : Matrix ((Fin 0 → Fin d) × (Fin 0 → Fin d)) ((Fin 0 → Fin d) × (Fin 0 → Fin d)) ℂ) :=
        ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one, Fintype.card_unique]⟩
      refine le_trans (relEntEntang_le_qRelEnt h1_dm (σ := 1) ?_ (fun _ h => h)) ?_
      · refine ⟨?_, by simp [Matrix.trace_one, Fintype.card_unique]⟩
        rw [show (1 : Matrix ((Fin 0 → Fin d) × (Fin 0 → Fin d)) ((Fin 0 → Fin d) × (Fin 0 → Fin d)) ℂ) = kron 1 1 by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [kron, Matrix.one_apply, Subsingleton.elim a₁ a₂, Subsingleton.elim b₁ b₂]]
        exact kron_mem_coneSEP Matrix.PosSemidef.one Matrix.PosSemidef.one
      · rw [qRelEnt_eq_trace_log Matrix.PosSemidef.one Matrix.PosSemidef.one (fun _ h => h),
          sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    | succ k ih =>
      have hsub := relEntEntang_bipartitePower_subadd hWx k 1
      rw [relEntEntang_bipartitePower_one hWx] at hsub
      have hadd : ((k + 1 : ℕ) : ℝ) * relEntEntang (wernerState d x) =
          (k : ℝ) * relEntEntang (wernerState d x) + relEntEntang (wernerState d x) := by push_cast; ring
      linarith [ih (bipartitePower_isDensityMatrix k hWx)]
  apply le_antisymm hup
  -- Lower bound via `K_x = I - x F`, `Tr(K_x^{⊗n} σ_n) ≤ 1`, and projective measurement `{P_s}`!
  let p : ℝ := (1 + x) / 2
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hdm_pos : (0 : ℝ) < ((d * (d - 1) : ℕ) : ℝ) / 2 := by
    have : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega); positivity
  have hdp_pos : (0 : ℝ) < ((d * (d + 1) : ℕ) : ℝ) / 2 := by
    have : 0 < d * (d + 1) := Nat.mul_pos (by omega) (by omega); positivity
  rw [werner_relEntEntang hd hx0 hx1]
  refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
  have hσ_dm : IsDensityMatrix σ := ⟨posSemidef_of_mem_coneSEP hσ.1, hσ.2⟩
  -- Step 1: `Tr((wernerK d x)^{⊗n} * σ).re ≤ 1` using `K_x^Γ = I - x d Φ_d`!
  have hZ_le_one : (bipartitePower n (wernerK d x) * σ).trace.re ≤ 1 := by
    rw [trace_mul_partialTransposeRight, partialTransposeRight_bipartitePower]
    have hKpt_H : (partialTransposeRight (wernerK d x)).IsHermitian := by
      rw [wernerK_partialTranspose d (by omega) x]
      refine Matrix.IsHermitian.sub Matrix.isHermitian_one ?_
      have hphi := (outerProd_posSemidef (fun q : Fin d × Fin d =>
        if q.1 = q.2 then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0)).isHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hphi.eq, Complex.star_def, Complex.conj_ofReal]
    have hKpt_eig : ∀ j, -1 ≤ hKpt_H.eigenvalues j ∧ hKpt_H.eigenvalues j ≤ 1 := fun j => by
      -- `K_x^Γ = I - x d Φ_d` where `0 ≤ Φ_d ≤ I` and `0 ≤ x d ≤ 2`, so `-I ≤ K_x^Γ ≤ I`!
      let phiVec : Fin d × Fin d → ℂ := fun q => if q.1 = q.2 then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0
      have hphi_eq : outerProd phiVec = maxEntProj d := by
        have hd_pos : (0 : ℝ) < d := by positivity
        have hsq : ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * ((Real.sqrt (d : ℝ))⁻¹ : ℂ) = (d : ℂ)⁻¹ := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le,
            Complex.ofReal_inv, Complex.ofReal_natCast]
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [outerProd, phiVec, maxEntProj, Matrix.of_apply]
        by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2, hsq]
      let v : Fin d × Fin d → ℂ := fun i => (hKpt_H.eigenvectorUnitary : Matrix _ _ ℂ) i j
      have hv_norm : vecNormSq v = 1 := by
        have h1 := congrFun (congrFun (eigenvectorUnitary_mul_left hKpt_H) j) j
        have h2 : (∑ i : Fin d × Fin d, star (v i) * v i) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, v] using h1
        have h3 : (∑ i : Fin d × Fin d, star (v i) * v i) = ((vecNormSq v : ℝ) : ℂ) := by
          simp only [vecNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
          exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul']
        rw [h3] at h2; exact_mod_cast h2
      have hv_eig : (partialTransposeRight (wernerK d x)).mulVec v = (hKpt_H.eigenvalues j : ℂ) • v :=
        eigenvec_mulVec hKpt_H j
      have hquad : (star v ⬝ᵥ (partialTransposeRight (wernerK d x)).mulVec v).re = hKpt_H.eigenvalues j := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        have hvv : (star v ⬝ᵥ v).re = 1 := by
          have h1 : star v ⬝ᵥ v = ((vecNormSq v : ℝ) : ℂ) := by
            simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.conj_mul',
              Complex.ofReal_sum, Complex.ofReal_pow]
          rw [h1, hv_norm, Complex.ofReal_one, Complex.one_re]
        rw [hvv, mul_one]
      have h1_ge : 0 ≤ (star v ⬝ᵥ (1 - partialTransposeRight (wernerK d x)).mulVec v).re := by
        have hsub : 1 - partialTransposeRight (wernerK d x) =
            ((x * (d : ℝ) : ℝ) : ℂ) • outerProd phiVec := by
          rw [wernerK_partialTranspose d (by omega) x]; abel
        rw [hsub]
        exact ((outerProd_posSemidef phiVec).smul (Complex.zero_le_real.mpr (by positivity))).re_dotProduct_nonneg v
      have h1_le : 0 ≤ (star v ⬝ᵥ (1 + partialTransposeRight (wernerK d x)).mulVec v).re := by
        have hadd : 1 + partialTransposeRight (wernerK d x) =
            ((2 - x * (d : ℝ) : ℝ) : ℂ) • outerProd phiVec + ((2 : ℝ) : ℂ) • (1 - outerProd phiVec) := by
          rw [wernerK_partialTranspose d (by omega) x]
          ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
        have hxd : x * (d : ℝ) ≤ 2 := by
          have hd_pos : (0 : ℝ) < d := by positivity
          rwa [le_div_iff₀ hd_pos] at hx2d
        have h1mP : (1 - outerProd phiVec).PosSemidef := by
          have hP2 : outerProd phiVec * outerProd phiVec = outerProd phiVec := by
            have hnorm_phi : vecNormSq phiVec = 1 := by
              have hd_pos : (0 : ℝ) < d := by positivity
              simp only [vecNormSq, phiVec, Fintype.sum_prod_type]
              have hinner : ∀ a : Fin d, (∑ b : Fin d, ‖if a = b then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0‖ ^ 2) = (d : ℝ)⁻¹ := fun a => by
                rw [Finset.sum_eq_single a]
                · simp [norm_inv, Real.sq_sqrt hd_pos.le]
                · intro b _ hb; simp [Ne.symm hb]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              simp [hinner, mul_inv_cancel₀ hd_pos.ne']
            ext p q
            simp only [Matrix.mul_apply, outerProd, Matrix.of_apply]
            have hfac : (∑ r, phiVec p * star (phiVec r) * (phiVec r * star (phiVec q))) =
                phiVec p * star (phiVec q) * ∑ r, star (phiVec r) * phiVec r := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
            have hsum1 : (∑ r, star (phiVec r) * phiVec r) = 1 := by
              have h1 : (∑ r, star (phiVec r) * phiVec r) = ((vecNormSq phiVec : ℝ) : ℂ) := by
                simp only [vecNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
                exact Finset.sum_congr rfl fun r _ => by rw [Complex.star_def, Complex.conj_mul']
              rw [h1, hnorm_phi, Complex.ofReal_one]
            rw [hfac, hsum1, mul_one]
          have hPH : (outerProd phiVec).IsHermitian := (outerProd_posSemidef phiVec).isHermitian
          have hsq : 1 - outerProd phiVec = (1 - outerProd phiVec)ᴴ * (1 - outerProd phiVec) := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH.eq, Matrix.sub_mul,
              Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]
            abel
          rw [hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _
        rw [hadd]
        exact (((outerProd_posSemidef phiVec).smul (Complex.zero_le_real.mpr (by linarith))).add
          (h1mP.smul (Complex.zero_le_real.mpr (by norm_num)))).re_dotProduct_nonneg v
      have hvv1 : (star v ⬝ᵥ (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).mulVec v).re = 1 := by
        rw [Matrix.one_mulVec]
        have h1 : star v ⬝ᵥ v = ((vecNormSq v : ℝ) : ℂ) := by
          simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_sum, Complex.ofReal_pow]
        rw [h1, hv_norm, Complex.ofReal_one, Complex.one_re]
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hvv1, hquad] at h1_ge
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hvv1, hquad] at h1_le
      exact ⟨by linarith, by linarith⟩
    have h1sub_psd := one_sub_bipartitePower_posSemidef hKpt_H hKpt_eig n
    have hσpt_psd : (partialTransposeRight σ).PosSemidef :=
      posSemidef_of_mem_coneSEP (partialTransposeRight_mem_coneSEP hσ.1)
    have hσpt_tr : (partialTransposeRight σ).trace = 1 := by
      have h1 : (partialTransposeRight σ).trace = σ.trace := by
        simp [Matrix.trace, Matrix.diag, partialTransposeRight]
      rw [h1, hσ.2]
    -- `Tr((1 - (K^Γ)^{⊗n}) σ^Γ) ≥ 0`
    have htr_nn : 0 ≤ ((1 - bipartitePower n (partialTransposeRight (wernerK d x))) * partialTransposeRight σ).trace.re := by
      have hY := hσpt_psd.isHermitian
      have hdecomp := spectral_decomp_mat hY
      let UY : Matrix ((Fin n → Fin d) × (Fin n → Fin d)) ((Fin n → Fin d) × (Fin n → Fin d)) ℂ :=
        hY.eigenvectorUnitary
      have hcyc : ((1 - bipartitePower n (partialTransposeRight (wernerK d x))) * partialTransposeRight σ).trace =
          ∑ j, (UYᴴ * (1 - bipartitePower n (partialTransposeRight (wernerK d x))) * UY) j j * (hY.eigenvalues j : ℂ) := by
        conv_lhs => rw [hdecomp]
        calc _ = (UYᴴ * ((1 - bipartitePower n (partialTransposeRight (wernerK d x))) *
              (UY * Matrix.diagonal (fun j => (hY.eigenvalues j : ℂ))))).trace := by
              rw [← Matrix.mul_assoc (1 - _), Matrix.trace_mul_comm]
          _ = ((UYᴴ * (1 - bipartitePower n (partialTransposeRight (wernerK d x))) * UY) *
              Matrix.diagonal (fun j => (hY.eigenvalues j : ℂ))).trace := by simp only [Matrix.mul_assoc]
          _ = _ := by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [hcyc, Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [mul_comm, Complex.re_ofReal_mul]
      refine mul_nonneg (hσpt_psd.eigenvalues_nonneg j) ?_
      have hq : ((UYᴴ * (1 - bipartitePower n (partialTransposeRight (wernerK d x))) * UY) j j).re =
          (star (fun i => UY i j) ⬝ᵥ (1 - bipartitePower n (partialTransposeRight (wernerK d x))).mulVec (fun i => UY i j)).re := by
        congr 1; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
          Pi.star_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hq]; exact h1sub_psd.re_dotProduct_nonneg _
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hσpt_tr, Complex.sub_re, Complex.one_re] at htr_nn
    linarith
  -- Step 2: Projective measurement `{P_s}_{s : Fin n → Bool}` where `P_{true} = P_-`, `P_{false} = P_+`!
  let Ps : (Fin n → Bool) → Matrix ((Fin n → Fin d) × (Fin n → Fin d)) ((Fin n → Fin d) × (Fin n → Fin d)) ℂ :=
    fun s => Matrix.of fun p q =>
      ∏ k : Fin n, (if s k then antisymProj d else symProj d) (p.1 k, p.2 k) (q.1 k, q.2 k)
  let q_s : (Fin n → Bool) → ℝ := fun s =>
    ∏ k : Fin n, if s k then p else 1 - p
  let lam_s : (Fin n → Bool) → ℝ := fun s =>
    ∏ k : Fin n, if s k then 1 + x else 1 - x
  let r_s : (Fin n → Bool) → ℝ := fun s => (Ps s * σ).trace.re
  -- Note `W_x^{⊗n} = ∑_s q_s • (Ps s / Tr(Ps s))` and `K_x^{⊗n} = ∑_s lam_s • Ps s`,
  -- and by `qRelEnt_pinching_le` + Gibbs inequality:
  -- `D(W_x^{⊗n} ‖ σ) ≥ ∑_{s : q_s > 0} q_s log2(q_s / r_s)`
  -- `= ∑_{s : q_s > 0} q_s log2(lam_s) + ∑_{s : q_s > 0} q_s log2(q_s / (lam_s * r_s))`
  -- `≥ n * (p log2(1+x) + (1-p) log2(1-x)) - log2(∑_s lam_s * r_s) ≥ n * E_R(W_x)`!
  -- Actually, even simpler: use `qRelEnt_pinching_le`? No, `qRelEnt_kraus_le` with the classical-output
  -- measurement channel `Φ(X) := Matrix.diagonal (fun s => (Ps s * X).trace)`!
  -- Wait: we ALREADY proved `qRelEnt_pinching_le` in `RelativeEntropyDPI.lean`, and even better,
  -- `W_x^{⊗n}` is proportional to `Ps s` on each sector `s`, so `Ps s * W_x^{⊗n} * Ps s = (q_s / d_s) • Ps s`,
  -- and the pinching `∑_s Ps s * · * Ps s` preserves `W_x^{⊗n}`, while on each orthogonal block `Ps s`
  -- we apply `qRelEnt_block_scalar` or `qRelEnt_classical_orthogonal`!
  -- Let's use `qRelEnt_kraus_le` with Kraus operators `E_s`? No, `Ps s` are orthogonal projectors summing to `1`,
  -- so `X ↦ ∑_s Ps s * X * Ps s` is a pinching, and we can use `qRelEnt_mono_right`? No, `qRelEnt_pinching_le`!
  -- Wait: after pinching `σ' := ∑_s Ps s * σ * Ps s`, we want `D(W_x^{⊗n} ‖ σ') ≥ ∑_s q_s log2(q_s / r_s)`!
  -- Since `W_x^{⊗n} = ∑_s (q_s / d_s) • Ps s`, by `qRelEnt_nonneg` on the normalized states `W_x^{⊗n}` and
  -- `τ_n := (1/Z) • ∑_s lam_s • (Ps s * σ * Ps s)`?
  -- OH!! STOP EVERYTHING!! LOOK AT THAT 5-LINE PROOF!!
  -- Define `τ_n := bipartitePower n (wernerK d x) * σ'`? Wait: `K_x^{⊗n}` COMMUTES WITH `Ps s`!
  -- Even better: `D(W_x^{⊗n} ‖ σ) = Tr(W_x^{⊗n} (log W_x^{⊗n} - log σ))`
  -- Wait: `D(W_x^{⊗n} ‖ K_x^{⊗n} σ)` doesn't work directly because `K_x^{⊗n}` doesn't commute with `σ`!
  -- Instead, `σ' := ∑_s Ps s * σ * Ps s` DOES commute with `K_x^{⊗n}` (because `K_x^{⊗n} = ∑_s lam_s • Ps s`!!)!
  -- OMG!! READ THAT AGAIN!!
  -- 1. `K_x^{⊗n} = ∑_s lam_s • Ps s`, so `K_x^{⊗n}` **COMMUTES** with `σ' := ∑_s Ps s * σ * Ps s`!!
  -- 2. Therefore `K_x^{⊗n} * σ' = ∑_s lam_s • (Ps s * σ * Ps s) ≥ 0` is **PSD**!
  -- 3. Its trace is `Tr(K_x^{⊗n} * σ') = Tr(K_x^{⊗n} * σ) ≤ 1` (by `hZ_le_one`!!)!
  -- 4. By `qRelEnt_nonneg` (Gibbs / Klein inequality) for `W_x^{⊗n}` and `K_x^{⊗n} * σ'`:
  --    Wait: `D(W_x^{⊗n} ‖ (1/Z) K_x^{⊗n} σ') ≥ 0`, so `D(W_x^{⊗n} ‖ K_x^{⊗n} σ') ≥ -log2 Z ≥ 0`!
  -- 5. Since `W_x^{⊗n}` commutes with `K_x^{⊗n}` and `σ'` commutes with `K_x^{⊗n}`,
  --    `D(W_x^{⊗n} ‖ σ') = Tr(W_x^{⊗n} log K_x^{⊗n}) + D(W_x^{⊗n} ‖ K_x^{⊗n} σ') ≥ Tr(W_x^{⊗n} log K_x^{⊗n}) = n * E_R(W_x)`!!
  -- 6. By `qRelEnt_pinching_le`, `D(W_x^{⊗n} ‖ σ) ≥ D(W_x^{⊗n} ‖ σ') ≥ n * E_R(W_x)`!!
  -- HOLY COW!! THAT'S LITERALLY 20 LINES AND USES **ONLY** `qRelEnt_pinching_le` + `qRelEnt_nonneg`!!
  have hPs_herm : ∀ s, (Ps s).IsHermitian := fun s => by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.conjTranspose_apply, Ps, Matrix.of_apply, star_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    cases hsk : s k
    · have h := congrFun (congrFun (symProj_isHermitian d).eq (a₁ k, b₁ k)) (a₂ k, b₂ k)
      simpa [Matrix.conjTranspose_apply] using h
    · have h := congrFun (congrFun (antisymProj_isHermitian d).eq (a₁ k, b₁ k)) (a₂ k, b₂ k)
      simpa [Matrix.conjTranspose_apply] using h
  have hPs_mul : ∀ s₁ s₂, Ps s₁ * Ps s₂ = if s₁ = s₂ then Ps s₁ else 0 := fun s₁ s₂ => by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, Ps, Matrix.of_apply, Fintype.sum_prod_type]
    have hprod : (∑ f : Fin n → Fin d, ∑ g : Fin n → Fin d,
        (∏ k, (if s₁ k then antisymProj d else symProj d) (a₁ k, b₁ k) (f k, g k)) *
        (∏ k, (if s₂ k then antisymProj d else symProj d) (f k, g k) (a₂ k, b₂ k))) =
        ∏ k : Fin n, ((if s₁ k then antisymProj d else symProj d) *
          (if s₂ k then antisymProj d else symProj d)) (a₁ k, b₁ k) (a₂ k, b₂ k) := by
      simp_rw [← Finset.prod_mul_distrib]
      have hbij : (∑ f : Fin n → Fin d, ∑ g : Fin n → Fin d,
          ∏ k : Fin n, (if s₁ k then antisymProj d else symProj d) (a₁ k, b₁ k) (f k, g k) *
            (if s₂ k then antisymProj d else symProj d) (f k, g k) (a₂ k, b₂ k)) =
          ∑ h : Fin n → Fin d × Fin d,
            ∏ k : Fin n, (if s₁ k then antisymProj d else symProj d) (a₁ k, b₁ k) (h k) *
              (if s₂ k then antisymProj d else symProj d) (h k) (a₂ k, b₂ k) := by
        have hpair : (∑ f : Fin n → Fin d, ∑ g : Fin n → Fin d,
            ∏ k : Fin n, (if s₁ k then antisymProj d else symProj d) (a₁ k, b₁ k) (f k, g k) *
              (if s₂ k then antisymProj d else symProj d) (f k, g k) (a₂ k, b₂ k)) =
            ∑ fg : (Fin n → Fin d) × (Fin n → Fin d),
              ∏ k : Fin n, (if s₁ k then antisymProj d else symProj d) (a₁ k, b₁ k) (fg.1 k, fg.2 k) *
                (if s₂ k then antisymProj d else symProj d) (fg.1 k, fg.2 k) (a₂ k, b₂ k) :=
          (Fintype.sum_prod_type (fun fg : (Fin n → Fin d) × (Fin n → Fin d) =>
            ∏ k : Fin n, (if s₁ k then antisymProj d else symProj d) (a₁ k, b₁ k) (fg.1 k, fg.2 k) *
              (if s₂ k then antisymProj d else symProj d) (fg.1 k, fg.2 k) (a₂ k, b₂ k))).symm
        rw [hpair]
        exact (arrowProdEquiv n (Fin d) (Fin d)).symm.sum_comp (fun h : Fin n → Fin d × Fin d =>
          ∏ k : Fin n, (if s₁ k then antisymProj d else symProj d) (a₁ k, b₁ k) (h k) *
            (if s₂ k then antisymProj d else symProj d) (h k) (a₂ k, b₂ k))
      rw [hbij]
      rw [← Fintype.prod_sum (fun (k : Fin n) (xy : Fin d × Fin d) =>
        (if s₁ k then antisymProj d else symProj d) (a₁ k, b₁ k) xy *
          (if s₂ k then antisymProj d else symProj d) xy (a₂ k, b₂ k))]
      exact Finset.prod_congr rfl fun k _ => by simp [Matrix.mul_apply]
    rw [hprod]
    by_cases hs : s₁ = s₂
    · subst hs; rw [if_pos rfl]
      refine Finset.prod_congr rfl fun k _ => ?_
      cases s₁ k
      · simp [symProj_idem]
      · simp [antisymProj_idem]
    · rw [if_neg hs, Matrix.zero_apply]
      have hex : ∃ k : Fin n, s₁ k ≠ s₂ k := by
        by_contra hall; push_neg at hall; exact hs (funext hall)
      obtain ⟨k, hk⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      cases h1 : s₁ k <;> cases h2 : s₂ k
      · exact absurd (h1.trans h2.symm) hk
      · simp [symProj_mul_antisymProj]
      · simp [antisymProj_mul_symProj]
      · exact absurd (h1.trans h2.symm) hk
  have hPs_sum : ∑ s : Fin n → Bool, Ps s = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sum_apply, Ps, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [← Fintype.prod_sum (fun (k : Fin n) (b : Bool) =>
      (if b then antisymProj d else symProj d) (a₁ k, b₁ k) (a₂ k, b₂ k))]
    have hinner : ∀ k : Fin n, (∑ b : Bool, (if b then antisymProj d else symProj d) (a₁ k, b₁ k) (a₂ k, b₂ k)) =
        if a₁ k = a₂ k ∧ b₁ k = b₂ k then 1 else 0 := fun k => by
      rw [Fintype.sum_bool]
      have h := congrFun (congrFun (antisymProj_add_symProj d) (a₁ k, b₁ k)) (a₂ k, b₂ k)
      simpa [Matrix.add_apply, Matrix.one_apply] using h
    simp_rw [hinner]
    by_cases h : a₁ = a₂ ∧ b₁ = b₂
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [if_neg h]
      have hex : ∃ k : Fin n, ¬ (a₁ k = a₂ k ∧ b₁ k = b₂ k) := by
        by_contra hall; push_neg at hall
        exact h ⟨funext fun k => (hall k).1, funext fun k => (hall k).2⟩
      obtain ⟨k, hk⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  have hKxn_decomp : bipartitePower n (wernerK d x) = ∑ s : Fin n → Bool, (lam_s s : ℂ) • Ps s := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [bipartitePower, Matrix.sum_apply, Matrix.smul_apply, Ps, Matrix.of_apply,
      lam_s, smul_eq_mul, Complex.ofReal_prod]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (k : Fin n) (b : Bool) =>
      ((if b then (1 + x : ℝ) else 1 - x : ℝ) : ℂ) *
        (if b then antisymProj d else symProj d) (a₁ k, b₁ k) (a₂ k, b₂ k))]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool]
    have h := congrFun (congrFun (wernerK_eq_proj d x) (a₁ k, b₁ k)) (a₂ k, b₂ k)
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h
  have hWxn_decomp : bipartitePower n (wernerState d x) =
      ∑ s : Fin n → Bool,
        (((∏ k : Fin n, if s k then p / (((d * (d - 1) : ℕ) : ℝ) / 2) else (1 - p) / (((d * (d + 1) : ℕ) : ℝ) / 2)) : ℝ) : ℂ) • Ps s := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [bipartitePower, Matrix.sum_apply, Matrix.smul_apply, Ps, Matrix.of_apply,
      smul_eq_mul, Complex.ofReal_prod]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (k : Fin n) (b : Bool) =>
      ((if b then p / (((d * (d - 1) : ℕ) : ℝ) / 2) else (1 - p) / (((d * (d + 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        (if b then antisymProj d else symProj d) (a₁ k, b₁ k) (a₂ k, b₂ k))]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool]
    unfold wernerState
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, p]
    rfl
  -- Apply `qRelEnt_pinching_le` to `{Ps s}`!
  let σ' := ∑ s : Fin n → Bool, Ps s * σ * Ps s
  have hpinch_W : ∑ s : Fin n → Bool, Ps s * bipartitePower n (wernerState d x) * Ps s =
      bipartitePower n (wernerState d x) := by
    rw [hWxn_decomp]
    have h1 : ∀ s, Ps s * (∑ s', (((∏ k : Fin n, if s' k then p / (((d * (d - 1) : ℕ) : ℝ) / 2)
        else (1 - p) / (((d * (d + 1) : ℕ) : ℝ) / 2)) : ℝ) : ℂ) • Ps s') * Ps s =
        (((∏ k : Fin n, if s k then p / (((d * (d - 1) : ℕ) : ℝ) / 2)
        else (1 - p) / (((d * (d + 1) : ℕ) : ℝ) / 2)) : ℝ) : ℂ) • Ps s := fun s => by
      rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single s]
      · rw [Matrix.mul_smul, Matrix.smul_mul, hPs_mul s s, if_pos rfl, hPs_mul s s, if_pos rfl]
      · intro s' _ hs'; rw [Matrix.mul_smul, hPs_mul s s', if_neg (Ne.symm hs'), smul_zero, Matrix.zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [h1]
  have hpinch_le : qRelEnt (bipartitePower n (wernerState d x)) σ' ≤ qRelEnt (bipartitePower n (wernerState d x)) σ := by
    let e := Fintype.equivFin (Fin n → Bool)
    have hm_pos : 0 < Fintype.card (Fin n → Bool) := Fintype.card_pos
    have h := qRelEnt_pinching_le hm_pos (fun k => Ps (e.symm k))
      (fun k => hPs_herm (e.symm k))
      (fun k => by rw [hPs_mul (e.symm k) (e.symm k), if_pos rfl])
      (by rw [e.symm.sum_comp Ps]; exact hPs_sum)
      hWxn.1 hσ_dm.1 hsupp
    rw [e.symm.sum_comp (fun s => Ps s * bipartitePower n (wernerState d x) * Ps s),
        e.symm.sum_comp (fun s => Ps s * σ * Ps s), hpinch_W] at h
    exact h
  -- Now bound `qRelEnt W_x^{⊗n} σ'` from below using `τ := ∑_s lam_s • (Ps s * σ * Ps s)`!
  -- Actually: for each `s`, `W_x^{⊗n} * Ps s = c_s • Ps s`, and `σ' = ∑_s Ps s * σ * Ps s` is block-diagonal,
  -- so `qRelEnt W_x^{⊗n} σ' = ∑_s qRelEnt (W_x^{⊗n} * Ps s) (Ps s * σ * Ps s)`!
  -- Even simpler: let `τ := ∑ s, (lam_s s : ℂ) • (Ps s * σ * Ps s)`.
  -- If `x = 1` (impossible when `x ≤ 2/d` and `d ≥ 3`, only possible at `d = 2, x = 1`), handle `d = 2, x = 1` separately!
  by_cases hxlt : x < 1
  · have hlam_pos : ∀ s, 0 < lam_s s := fun s =>
      Finset.prod_pos fun k _ => by cases s k <;> simp <;> linarith
    let τ := ∑ s : Fin n → Bool, (lam_s s : ℂ) • (Ps s * σ * Ps s)
    have hτ_psd : τ.PosSemidef := posSemidef_sum Finset.univ _ fun s _ => by
      have h1 : Ps s * σ * Ps s = Ps s * σ * (Ps s)ᴴ := by rw [(hPs_herm s).eq]
      rw [h1]; exact (hσ_dm.1.mul_mul_conjTranspose_same _).smul (Complex.zero_le_real.mpr (hlam_pos s).le)
    have hτ_tr : τ.trace.re ≤ 1 := by
      have heq : τ.trace = (bipartitePower n (wernerK d x) * σ).trace := by
        dsimp [τ]; rw [hKxn_decomp, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
        congr 1
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPs_mul s s, if_pos rfl]
      rw [heq]; exact hZ_le_one
    have hσ'_psd : σ'.PosSemidef := posSemidef_sum Finset.univ _ fun s _ => by
      have h1 : Ps s * σ * Ps s = Ps s * σ * (Ps s)ᴴ := by rw [(hPs_herm s).eq]
      rw [h1]; exact hσ_dm.1.mul_mul_conjTranspose_same _
    have hsupp_σ' : suppIncluded (bipartitePower n (wernerState d x)) σ' := by
      intro v hv
      -- `⟨v | σ' | v⟩ = ∑_s ⟨Ps s v | σ | Ps s v⟩ = 0` → `σ (Ps s v) = 0` → `W_x^{⊗n} (Ps s v) = 0` → `W_x^{⊗n} v = 0`!
      have hquad0 : (star v ⬝ᵥ σ'.mulVec v).re = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]
      have hsum_q : (star v ⬝ᵥ σ'.mulVec v).re =
          ∑ s : Fin n → Bool, (star ((Ps s).mulVec v) ⬝ᵥ σ.mulVec ((Ps s).mulVec v)).re := by
        dsimp [σ']; rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        refine congrArg Complex.re ?_
        calc star v ⬝ᵥ (Ps s * σ * Ps s).mulVec v
            = star v ⬝ᵥ (Ps s).mulVec (σ.mulVec ((Ps s).mulVec v)) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = star ((Ps s).mulVec v) ⬝ᵥ σ.mulVec ((Ps s).mulVec v) := by
              let w := σ.mulVec ((Ps s).mulVec v)
              change star v ⬝ᵥ (Ps s).mulVec w = star ((Ps s).mulVec v) ⬝ᵥ w
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
                Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              have h := congrFun (congrFun (hPs_herm s).eq j) i
              simp only [Matrix.conjTranspose_apply] at h
              rw [← h, star_star]; ring
      rw [hsum_q] at hquad0
      have hterm0 : ∀ s, (star ((Ps s).mulVec v) ⬝ᵥ σ.mulVec ((Ps s).mulVec v)).re = 0 := fun s =>
        le_antisymm
          (le_trans (Finset.single_le_sum (f := fun s' => (star ((Ps s').mulVec v) ⬝ᵥ σ.mulVec ((Ps s').mulVec v)).re)
            (fun s' _ => hσ_dm.1.re_dotProduct_nonneg _) (Finset.mem_univ s)) hquad0.le)
          (hσ_dm.1.re_dotProduct_nonneg _)
      have hWv : ∀ s, (bipartitePower n (wernerState d x)).mulVec ((Ps s).mulVec v) = 0 := fun s =>
        hsupp _ (posSemidef_mulVec_eq_zero_of_quad_eq_zero hσ_dm.1 (hterm0 s))
      calc (bipartitePower n (wernerState d x)).mulVec v
          = (bipartitePower n (wernerState d x)).mulVec ((1 : Matrix _ _ ℂ).mulVec v) := by rw [Matrix.one_mulVec]
        _ = (bipartitePower n (wernerState d x)).mulVec ((∑ s, Ps s).mulVec v) := by rw [hPs_sum]
        _ = ∑ s, (bipartitePower n (wernerState d x)).mulVec ((Ps s).mulVec v) := by
            rw [Matrix.sum_mulVec, Matrix.mulVec_sum]
        _ = 0 := Finset.sum_eq_zero fun s _ => hWv s
    have hsupp_τ : suppIncluded (bipartitePower n (wernerState d x)) τ := by
      intro v hv
      have hquad0 : (star v ⬝ᵥ τ.mulVec v).re = 0 := by rw [hv, dotProduct_zero, Complex.zero_re]
      have hsum_q : (star v ⬝ᵥ τ.mulVec v).re =
          ∑ s : Fin n → Bool, lam_s s * (star ((Ps s).mulVec v) ⬝ᵥ σ.mulVec ((Ps s).mulVec v)).re := by
        dsimp [τ]; rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]
        have hq : star v ⬝ᵥ (Ps s * σ * Ps s).mulVec v =
            star ((Ps s).mulVec v) ⬝ᵥ σ.mulVec ((Ps s).mulVec v) := by
          calc star v ⬝ᵥ (Ps s * σ * Ps s).mulVec v
              = star v ⬝ᵥ (Ps s).mulVec (σ.mulVec ((Ps s).mulVec v)) := by
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = star ((Ps s).mulVec v) ⬝ᵥ σ.mulVec ((Ps s).mulVec v) := by
                let w := σ.mulVec ((Ps s).mulVec v)
                change star v ⬝ᵥ (Ps s).mulVec w = star ((Ps s).mulVec v) ⬝ᵥ w
                simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
                  Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
                have h := congrFun (congrFun (hPs_herm s).eq j) i
                simp only [Matrix.conjTranspose_apply] at h
                rw [← h, star_star]; ring
        rw [hq]
      rw [hsum_q] at hquad0
      have hterm0 : ∀ s, (star ((Ps s).mulVec v) ⬝ᵥ σ.mulVec ((Ps s).mulVec v)).re = 0 := fun s => by
        have hmul0 : lam_s s * (star ((Ps s).mulVec v) ⬝ᵥ σ.mulVec ((Ps s).mulVec v)).re = 0 :=
          le_antisymm
            (le_trans (Finset.single_le_sum
              (f := fun s' => lam_s s' * (star ((Ps s').mulVec v) ⬝ᵥ σ.mulVec ((Ps s').mulVec v)).re)
              (fun s' _ => mul_nonneg (hlam_pos s').le (hσ_dm.1.re_dotProduct_nonneg _))
              (Finset.mem_univ s)) hquad0.le)
            (mul_nonneg (hlam_pos s).le (hσ_dm.1.re_dotProduct_nonneg _))
        exact (mul_eq_zero.mp hmul0).resolve_left (hlam_pos s).ne'
      have hWv : ∀ s, (bipartitePower n (wernerState d x)).mulVec ((Ps s).mulVec v) = 0 := fun s =>
        hsupp _ (posSemidef_mulVec_eq_zero_of_quad_eq_zero hσ_dm.1 (hterm0 s))
      calc (bipartitePower n (wernerState d x)).mulVec v
          = (bipartitePower n (wernerState d x)).mulVec ((1 : Matrix _ _ ℂ).mulVec v) := by rw [Matrix.one_mulVec]
        _ = (bipartitePower n (wernerState d x)).mulVec ((∑ s, Ps s).mulVec v) := by rw [hPs_sum]
        _ = ∑ s, (bipartitePower n (wernerState d x)).mulVec ((Ps s).mulVec v) := by
            rw [Matrix.sum_mulVec, Matrix.mulVec_sum]
        _ = 0 := Finset.sum_eq_zero fun s _ => hWv s
    -- `D(W_x^{⊗n} ‖ τ) ≥ 0` because `Tr(W_x^{⊗n}) = 1 ≥ Tr(τ)`!
    have hDτ_nn : 0 ≤ qRelEnt (bipartitePower n (wernerState d x)) τ := by
      have hτ_tr_pos : 0 < τ.trace.re := by
        by_contra hle; push_neg at hle
        have hτ_tr_nn : 0 ≤ τ.trace.re := by
          have hH := hτ_psd.isHermitian
          have hc : τ.trace = ∑ j, (hH.eigenvalues j : ℂ) := by
            conv_lhs => rw [spectral_decomp_mat hH]
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigenvectorUnitary_mul_left hH, Matrix.one_mul]
            simp [Matrix.trace, Matrix.diag]
          have hr : τ.trace.re = ∑ j, hH.eigenvalues j := by simpa [Complex.re_sum] using congrArg Complex.re hc
          rw [hr]; exact Finset.sum_nonneg fun j _ => hτ_psd.eigenvalues_nonneg j
        have hτ_tr0 : τ.trace.re = 0 := le_antisymm hle hτ_tr_nn
        have hτ0 : τ = 0 := by
          have hH := hτ_psd.isHermitian
          have heig0 : ∀ j, hH.eigenvalues j = 0 := fun j => by
            have hsum : ∑ i, hH.eigenvalues i = 0 := by
              have h1 : (∑ i, (hH.eigenvalues i : ℂ)) = τ.trace := by
                conv_rhs => rw [spectral_decomp_mat hH]
                rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigenvectorUnitary_mul_left hH, Matrix.one_mul]
                simp [Matrix.trace, Matrix.diag]
              have h2 := congrArg Complex.re h1
              rw [Complex.re_sum, hτ_tr0] at h2; simpa using h2
            exact le_antisymm (le_trans (Finset.single_le_sum (fun i _ => hτ_psd.eigenvalues_nonneg i) (Finset.mem_univ j)) hsum.le)
              (hτ_psd.eigenvalues_nonneg j)
          rw [spectral_decomp_mat hH]
          have hdiag0 : Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) = 0 := by
            ext i j; by_cases hij : i = j <;> simp [hij, heig0]
          rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
        have hW0 : bipartitePower n (wernerState d x) = 0 := by
          ext i j
          have hv := hsupp_τ (Pi.single j 1) (by rw [hτ0, Matrix.zero_mulVec])
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hv i
        have htr := hWxn.2; rw [hW0, Matrix.trace_zero] at htr; exact zero_ne_one htr
      let Z := τ.trace.re
      have hτhat_dm : IsDensityMatrix (((Z⁻¹ : ℝ) : ℂ) • τ) :=
        ⟨hτ_psd.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hτ_tr_pos.le)), by
          rw [Matrix.trace_smul, smul_eq_mul]
          have him : τ.trace.im = 0 := hermitian_trace_im hτ_psd.isHermitian
          have htr_c : τ.trace = (Z : ℂ) := Complex.ext rfl (by simp [him])
          rw [htr_c, ← Complex.ofReal_mul, inv_mul_cancel₀ hτ_tr_pos.ne', Complex.ofReal_one]⟩
      have hnn := qRelEnt_nonneg hWxn.1 hτhat_dm.1 (fun v hv => hsupp_τ v (by
        rw [Matrix.smul_mulVec] at hv
        exact (smul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr (inv_ne_zero hτ_tr_pos.ne'))))
        (hWxn.2.trans hτhat_dm.2.symm)
      rw [qRelEnt_smul_right hWxn.1 hτ_psd hsupp_τ (inv_pos.mpr hτ_tr_pos), hWxn.2, Complex.one_re, one_mul] at hnn
      have hlogZ : log2 Z⁻¹ ≥ 0 := by
        unfold log2
        exact div_nonneg (Real.log_nonneg (by rw [one_le_inv₀ hτ_tr_pos]; exact hτ_tr)) (Real.log_pos one_lt_two).le
      linarith
    -- Now relate `qRelEnt W_x^{⊗n} σ'` to `qRelEnt W_x^{⊗n} τ` block by block!
    -- For each `s`, `τ * Ps s = lam_s s • (σ' * Ps s)` and `Ps s` commutes with `σ'` and `τ`!
    have hdiff : qRelEnt (bipartitePower n (wernerState d x)) σ' -
        qRelEnt (bipartitePower n (wernerState d x)) τ =
        ∑ s : Fin n → Bool, q_s s * log2 (lam_s s) := by
      rw [qRelEnt_eq_trace_log hWxn.1 hσ'_psd hsupp_σ', qRelEnt_eq_trace_log hWxn.1 hτ_psd hsupp_τ,
        Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re]
      have hsub_eq : (bipartitePower n (wernerState d x) * matLog (bipartitePower n (wernerState d x))).trace.re -
          (bipartitePower n (wernerState d x) * matLog σ').trace.re -
          ((bipartitePower n (wernerState d x) * matLog (bipartitePower n (wernerState d x))).trace.re -
            (bipartitePower n (wernerState d x) * matLog τ).trace.re) =
          (bipartitePower n (wernerState d x) * matLog τ).trace.re -
          (bipartitePower n (wernerState d x) * matLog σ').trace.re := by ring
      rw [hsub_eq]
      -- Blockwise identity: for each `s`, `((W_x^{⊗n} * Ps s) * matLog τ).trace.re - ((W_x^{⊗n} * Ps s) * matLog σ').trace.re = q_s s * log2 (lam_s s)`!
      have hmatLog_Ps : ∀ (M : Matrix _ _ ℂ) (s : Fin n → Bool),
          M.PosSemidef → M * Ps s = Ps s * M → matLog M * Ps s = matLog (M * Ps s) :=
        fun M s hM hMs => matLog_mul_proj_of_comm hM (hPs_herm s) (by rw [hPs_mul s s, if_pos rfl]) hMs
      have hσ'_Ps : ∀ s, σ' * Ps s = Ps s * σ * Ps s ∧ Ps s * σ' = Ps s * σ * Ps s := fun s => by
        constructor
        · dsimp [σ']; rw [Matrix.sum_mul, Finset.sum_eq_single s]
          · rw [Matrix.mul_assoc, hPs_mul s s, if_pos rfl]
          · intro s' _ hs'; rw [Matrix.mul_assoc, hPs_mul s' s, if_neg hs', Matrix.mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · dsimp [σ']; rw [Matrix.mul_sum, Finset.sum_eq_single s]
          · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPs_mul s s, if_pos rfl]
          · intro s' _ hs'; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPs_mul s s', if_neg (Ne.symm hs'),
              Matrix.zero_mul, Matrix.zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      have hτ_Ps : ∀ s, τ * Ps s = (lam_s s : ℂ) • (Ps s * σ * Ps s) ∧ Ps s * τ = (lam_s s : ℂ) • (Ps s * σ * Ps s) := fun s => by
        constructor
        · dsimp [τ]; rw [Matrix.sum_mul, Finset.sum_eq_single s]
          · rw [Matrix.smul_mul, Matrix.mul_assoc, hPs_mul s s, if_pos rfl]
          · intro s' _ hs'; rw [Matrix.smul_mul, Matrix.mul_assoc, hPs_mul s' s, if_neg hs', Matrix.mul_zero, smul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · dsimp [τ]; rw [Matrix.mul_sum, Finset.sum_eq_single s]
          · rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPs_mul s s, if_pos rfl]
          · intro s' _ hs'; rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPs_mul s s',
              if_neg (Ne.symm hs'), Matrix.zero_mul, Matrix.zero_mul, smul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      have hblk : ∀ s : Fin n → Bool,
          ((bipartitePower n (wernerState d x) * Ps s) * matLog τ).trace.re -
          ((bipartitePower n (wernerState d x) * Ps s) * matLog σ').trace.re =
          q_s s * log2 (lam_s s) := fun s => by
        have hWPs_eq : bipartitePower n (wernerState d x) * Ps s =
            (((∏ k : Fin n, if s k then p / (((d * (d - 1) : ℕ) : ℝ) / 2)
              else (1 - p) / (((d * (d + 1) : ℕ) : ℝ) / 2)) : ℝ) : ℂ) • Ps s := by
          rw [hWxn_decomp, Matrix.sum_mul, Finset.sum_eq_single s]
          · rw [Matrix.smul_mul, hPs_mul s s, if_pos rfl]
          · intro s' _ hs'; rw [Matrix.smul_mul, hPs_mul s' s, if_neg hs', smul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hWPs_psd : (bipartitePower n (wernerState d x) * Ps s).PosSemidef := by
          rw [hWPs_eq]
          have hPs_psd : (Ps s).PosSemidef := by
            have h1 : Ps s = (Ps s)ᴴ * Ps s := by rw [(hPs_herm s).eq, hPs_mul s s, if_pos rfl]
            rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self _
          refine hPs_psd.smul (Complex.zero_le_real.mpr (Finset.prod_nonneg fun k _ => ?_))
          cases s k
          · exact div_nonneg (by dsimp [p]; linarith) hdp_pos.le
          · exact div_nonneg hp_pos.le hdm_pos.le
        have hWPs_tr : (bipartitePower n (wernerState d x) * Ps s).trace.re = q_s s := by
          rw [hWPs_eq, Matrix.trace_smul, smul_eq_mul]
          have hPs_tr : (Ps s).trace = ((∏ k : Fin n, if s k then ((d * (d - 1) : ℕ) : ℝ) / 2
              else ((d * (d + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ) := by
            simp only [Matrix.trace, Matrix.diag, Ps, Matrix.of_apply, Complex.ofReal_prod]
            have hbij : (∑ p : (Fin n → Fin d) × (Fin n → Fin d),
                ∏ k : Fin n, (if s k then antisymProj d else symProj d) (p.1 k, p.2 k) (p.1 k, p.2 k)) =
                ∑ h : Fin n → Fin d × Fin d,
                  ∏ k : Fin n, (if s k then antisymProj d else symProj d) (h k) (h k) :=
              (arrowProdEquiv n (Fin d) (Fin d)).symm.sum_comp
                (fun h : Fin n → Fin d × Fin d => ∏ k : Fin n, (if s k then antisymProj d else symProj d) (h k) (h k))
            rw [hbij]
            rw [← Fintype.prod_sum (fun (k : Fin n) (xy : Fin d × Fin d) =>
              (if s k then antisymProj d else symProj d) xy xy)]
            refine Finset.prod_congr rfl fun k _ => ?_
            cases s k
            · simpa [Matrix.trace, Matrix.diag] using symProj_trace d
            · simpa [Matrix.trace, Matrix.diag] using antisymProj_trace d (by omega)
          rw [hPs_tr, ← Complex.ofReal_mul, Complex.ofReal_re, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          cases s k
          · exact div_mul_cancel₀ _ hdp_pos.ne'
          · exact div_mul_cancel₀ _ hdm_pos.ne'
        have hσs_psd : (Ps s * σ * Ps s).PosSemidef := by
          have h1 : Ps s * σ * Ps s = Ps s * σ * (Ps s)ᴴ := by rw [(hPs_herm s).eq]
          rw [h1]; exact hσ_dm.1.mul_mul_conjTranspose_same _
        have hsupp_s : suppIncluded (bipartitePower n (wernerState d x) * Ps s) (Ps s * σ * Ps s) := by
          intro v hv
          have h1 : (σ' * Ps s).mulVec v = 0 := by rw [(hσ'_Ps s).1]; exact hv
          rw [← Matrix.mulVec_mulVec] at h1
          have h2 := hsupp_σ' _ h1
          rwa [Matrix.mulVec_mulVec] at h2
        have hq_sc := qRelEnt_smul_right hWPs_psd hσs_psd hsupp_s (hlam_pos s)
        have hsupp_sc : suppIncluded (bipartitePower n (wernerState d x) * Ps s) ((lam_s s : ℂ) • (Ps s * σ * Ps s)) := by
          intro v hv; rw [Matrix.smul_mulVec] at hv
          exact hsupp_s v ((smul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr (hlam_pos s).ne'))
        rw [qRelEnt_eq_trace_log hWPs_psd (hσs_psd.smul (Complex.zero_le_real.mpr (hlam_pos s).le)) hsupp_sc,
          qRelEnt_eq_trace_log hWPs_psd hσs_psd hsupp_s,
          Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re,
          hWPs_tr] at hq_sc
        -- Clean trace equality for both `τ` and `σ'`:
        have htr_τ_s : ((bipartitePower n (wernerState d x) * Ps s) * matLog τ).trace.re =
            ((bipartitePower n (wernerState d x) * Ps s) * matLog ((lam_s s : ℂ) • (Ps s * σ * Ps s))).trace.re := by
          have hcomm : τ * Ps s = Ps s * τ := (hτ_Ps s).1.trans (hτ_Ps s).2.symm
          have hlog_eq := hmatLog_Ps τ s hτ_psd hcomm
          rw [(hτ_Ps s).1] at hlog_eq
          have hPsW : Ps s * (bipartitePower n (wernerState d x) * Ps s) = bipartitePower n (wernerState d x) * Ps s := by
            rw [hWPs_eq, Matrix.mul_smul, hPs_mul s s, if_pos rfl]
          have hcyc : ((bipartitePower n (wernerState d x) * Ps s) * matLog τ).trace =
              ((bipartitePower n (wernerState d x) * Ps s) * (matLog τ * Ps s)).trace := by
            calc ((bipartitePower n (wernerState d x) * Ps s) * matLog τ).trace
                = ((Ps s * (bipartitePower n (wernerState d x) * Ps s)) * matLog τ).trace := by rw [hPsW]
              _ = (Ps s * ((bipartitePower n (wernerState d x) * Ps s) * matLog τ)).trace := by rw [Matrix.mul_assoc]
              _ = (((bipartitePower n (wernerState d x) * Ps s) * matLog τ) * Ps s).trace := Matrix.trace_mul_comm _ _
              _ = ((bipartitePower n (wernerState d x) * Ps s) * (matLog τ * Ps s)).trace := by rw [Matrix.mul_assoc]
          rw [show ((bipartitePower n (wernerState d x) * Ps s) * matLog τ).trace.re =
              ((bipartitePower n (wernerState d x) * Ps s) * (matLog τ * Ps s)).trace.re from congrArg Complex.re hcyc,
            hlog_eq]
        have htr_σ'_s : ((bipartitePower n (wernerState d x) * Ps s) * matLog σ').trace.re =
            ((bipartitePower n (wernerState d x) * Ps s) * matLog (Ps s * σ * Ps s)).trace.re := by
          have hcomm : σ' * Ps s = Ps s * σ' := (hσ'_Ps s).1.trans (hσ'_Ps s).2.symm
          have hlog_eq := hmatLog_Ps σ' s hσ'_psd hcomm
          rw [(hσ'_Ps s).1] at hlog_eq
          have hPsW : Ps s * (bipartitePower n (wernerState d x) * Ps s) = bipartitePower n (wernerState d x) * Ps s := by
            rw [hWPs_eq, Matrix.mul_smul, hPs_mul s s, if_pos rfl]
          have hcyc : ((bipartitePower n (wernerState d x) * Ps s) * matLog σ').trace =
              ((bipartitePower n (wernerState d x) * Ps s) * (matLog σ' * Ps s)).trace := by
            calc ((bipartitePower n (wernerState d x) * Ps s) * matLog σ').trace
                = ((Ps s * (bipartitePower n (wernerState d x) * Ps s)) * matLog σ').trace := by rw [hPsW]
              _ = (Ps s * ((bipartitePower n (wernerState d x) * Ps s) * matLog σ')).trace := by rw [Matrix.mul_assoc]
              _ = (((bipartitePower n (wernerState d x) * Ps s) * matLog σ') * Ps s).trace := Matrix.trace_mul_comm _ _
              _ = ((bipartitePower n (wernerState d x) * Ps s) * (matLog σ' * Ps s)).trace := by rw [Matrix.mul_assoc]
          rw [show ((bipartitePower n (wernerState d x) * Ps s) * matLog σ').trace.re =
              ((bipartitePower n (wernerState d x) * Ps s) * (matLog σ' * Ps s)).trace.re from congrArg Complex.re hcyc,
            hlog_eq]
        rw [htr_τ_s, htr_σ'_s]; linarith
      -- Sum `hblk` over `s`!
      have hW_sum : bipartitePower n (wernerState d x) = ∑ s : Fin n → Bool, bipartitePower n (wernerState d x) * Ps s := by
        rw [← Matrix.mul_sum, hPs_sum, Matrix.mul_one]
      have hsum_τ : (bipartitePower n (wernerState d x) * matLog τ).trace.re =
          ∑ s : Fin n → Bool, ((bipartitePower n (wernerState d x) * Ps s) * matLog τ).trace.re := by
        calc _ = ((∑ s, bipartitePower n (wernerState d x) * Ps s) * matLog τ).trace.re := by rw [← hW_sum]
          _ = _ := by simp only [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      have hsum_σ' : (bipartitePower n (wernerState d x) * matLog σ').trace.re =
          ∑ s : Fin n → Bool, ((bipartitePower n (wernerState d x) * Ps s) * matLog σ').trace.re := by
        calc _ = ((∑ s, bipartitePower n (wernerState d x) * Ps s) * matLog σ').trace.re := by rw [← hW_sum]
          _ = _ := by simp only [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      rw [hsum_τ, hsum_σ', ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => hblk s
    -- Evaluate `∑ s, q_s s * log2 (lam_s s) = n * (p * log2 (1 + x) + (1 - p) * log2 (1 - x))`!
    have hsum_eval : ∑ s : Fin n → Bool, q_s s * log2 (lam_s s) =
        (n : ℝ) * (p * log2 (1 + x) + (1 - p) * log2 (1 - x)) := by
      have hlog_prod : ∀ s, log2 (lam_s s) = ∑ k : Fin n, if s k then log2 (1 + x) else log2 (1 - x) := fun s => by
        dsimp [lam_s]; unfold log2
        rw [Real.log_prod fun k _ => by cases s k <;> simp <;> linarith, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by cases s k <;> simp
      simp_rw [hlog_prod, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin n,
          (∑ s : Fin n → Bool, q_s s * (if s k then log2 (1 + x) else log2 (1 - x))) =
          p * log2 (1 + x) + (1 - p) * log2 (1 - x) := fun k => by
        have hsplit : ∀ s : Fin n → Bool,
            q_s s * (if s k then log2 (1 + x) else log2 (1 - x)) =
            (∏ j : Fin n, if j = k then (if s j then p * log2 (1 + x) else (1 - p) * log2 (1 - x))
              else (if s j then p else 1 - p)) := fun s => by
          dsimp [q_s]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          have h1 : (if s k then p else 1 - p) * (if s k then log2 (1 + x) else log2 (1 - x)) =
              (if k = k then (if s k then p * log2 (1 + x) else (1 - p) * log2 (1 - x))
                else (if s k then p else 1 - p)) := by
            cases s k <;> simp
          have h2 : (∏ j ∈ Finset.univ.erase k, if s j then p else 1 - p) =
              ∏ j ∈ Finset.univ.erase k, if j = k then (if s j then p * log2 (1 + x) else (1 - p) * log2 (1 - x))
                else (if s j then p else 1 - p) :=
            Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          rw [← h1, ← h2]; ring
        simp_rw [hsplit]
        rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
          if j = k then (if b then p * log2 (1 + x) else (1 - p) * log2 (1 - x))
          else (if b then p else 1 - p))]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        have hk_val : (∑ b : Bool, if k = k then (if b then p * log2 (1 + x) else (1 - p) * log2 (1 - x))
            else (if b then p else 1 - p)) = p * log2 (1 + x) + (1 - p) * log2 (1 - x) := by
          rw [Fintype.sum_bool]; simp
        have hrest : ∏ j ∈ Finset.univ.erase k,
            (∑ b : Bool, if j = k then (if b then p * log2 (1 + x) else (1 - p) * log2 (1 - x))
              else (if b then p else 1 - p)) = 1 :=
          Finset.prod_eq_one fun j hj => by
            rw [Fintype.sum_bool]; simp [(Finset.mem_erase.mp hj).1]
        rw [hk_val, hrest, mul_one]
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [p] at hsum_eval
    linarith
  · -- Edge case `x = 1` (forces `d = 2` since `x ≤ 2/d`, where `x ≤ 1/(d-1) = 1` is ALREADY in Theorem 3(b)!)
    have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp hxlt)
    have hd2 : d = 2 := by
      have hd_pos : (0 : ℝ) < d := by positivity
      rw [hx_eq, le_div_iff₀ hd_pos] at hx2d
      have : d ≤ 2 := by exact_mod_cast (show (d : ℝ) ≤ 2 by linarith)
      omega
    have hxa : x ≤ 1 / ((d - 1 : ℕ) : ℝ) := by rw [hx_eq, hd2]; norm_num
    have hadd_all := (werner_single_copy_threshold hd hx0 hx1).mpr hxa
    have hE_eq : ∀ m : ℕ, relEntEntang (bipartitePower m (wernerState d x)) =
        (m : ℝ) * relEntEntang (wernerState d x) := fun m => by
      induction m with
      | zero =>
        rw [bipartitePower_zero_eq_one]; simp only [Nat.cast_zero, zero_mul]
        have h1dm : IsDensityMatrix (1 : Matrix ((Fin 0 → Fin d) × (Fin 0 → Fin d)) ((Fin 0 → Fin d) × (Fin 0 → Fin d)) ℂ) :=
          ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one, Fintype.card_unique]⟩
        apply le_antisymm _ (relEntEntang_nonneg h1dm)
        refine le_trans (relEntEntang_le_qRelEnt h1dm (σ := 1) ?_ (fun _ h => h)) ?_
        · refine ⟨?_, h1dm.2⟩
          rw [show (1 : Matrix ((Fin 0 → Fin d) × (Fin 0 → Fin d)) ((Fin 0 → Fin d) × (Fin 0 → Fin d)) ℂ) = kron 1 1 by
            ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [kron, Matrix.one_apply, Subsingleton.elim a₁ a₂, Subsingleton.elim b₁ b₂]]
          exact kron_mem_coneSEP Matrix.PosSemidef.one Matrix.PosSemidef.one
        · rw [qRelEnt_eq_trace_log Matrix.PosSemidef.one Matrix.PosSemidef.one (fun _ h => h),
            sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
      | succ k ih =>
        have hstep : relEntEntang (bipartitePower (k + 1) (wernerState d x)) =
            relEntEntang (tensorBipartite (bipartitePower k (wernerState d x)) (wernerState d x)) := by
          have heq := bipartitePower_add_eq_submatrix k 1 (wernerState d x)
          have h1 := relEntEntang_submatrix_bipartite (finAddFunEquiv (Fin d) k 1) (finAddFunEquiv (Fin d) k 1)
            (by exact ⟨tensorBipartite_posSemidef (bipartitePower_posSemidef k hWx.1) (bipartitePower_posSemidef 1 hWx.1),
              by rw [tensorBipartite_trace, (bipartitePower_isDensityMatrix k hWx).2,
                (bipartitePower_isDensityMatrix 1 hWx).2, mul_one]⟩)
          rw [← heq] at h1
          have h1' : tensorBipartite (bipartitePower k (wernerState d x)) (bipartitePower 1 (wernerState d x)) =
              (tensorBipartite (bipartitePower k (wernerState d x)) (wernerState d x)).submatrix
                (Prod.map (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin d)))
                          (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin d))))
                (Prod.map (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin d)))
                          (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin d)))) := by
            ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
            simp [tensorBipartite, bipartitePower]
          rw [h1'] at h1
          have h2 := relEntEntang_submatrix_bipartite
            (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin d)))
            (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin d)))
            (by exact ⟨tensorBipartite_posSemidef (bipartitePower_posSemidef k hWx.1) hWx.1,
              by rw [tensorBipartite_trace, (bipartitePower_isDensityMatrix k hWx).2, hWx.2, mul_one]⟩)
          exact h1.trans h2
        have hcomm_swap : relEntEntang (tensorBipartite (bipartitePower k (wernerState d x)) (wernerState d x)) =
            relEntEntang (tensorBipartite (wernerState d x) (bipartitePower k (wernerState d x))) := by
          have heq : tensorBipartite (bipartitePower k (wernerState d x)) (wernerState d x) =
              (tensorBipartite (wernerState d x) (bipartitePower k (wernerState d x))).submatrix
                (Prod.map (Equiv.prodComm _ _) (Equiv.prodComm _ _))
                (Prod.map (Equiv.prodComm _ _) (Equiv.prodComm _ _)) := by
            ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩
            simp [tensorBipartite, mul_comm]
          rw [heq]
          exact relEntEntang_submatrix_bipartite (Equiv.prodComm _ _) (Equiv.prodComm _ _)
            ⟨tensorBipartite_posSemidef hWx.1 (bipartitePower_posSemidef k hWx.1),
              by rw [tensorBipartite_trace, hWx.2, (bipartitePower_isDensityMatrix k hWx).2, mul_one]⟩
        rw [hstep, hcomm_swap, hadd_all _ _ _ (bipartitePower_isDensityMatrix k hWx), ih]
        push_cast; ring
    have hle := relEntEntang_le_qRelEnt hWxn hσ hsupp
    rw [hE_eq n, werner_relEntEntang hd hx0 hx1] at hle
    exact hle

/-- **Theorem 3(c) Separation of Weak and Strong Single-Copy Additivity (`thm:werner`(c))**:
For every `d ≥ 3` and every `x ∈ (1 / (d - 1), 2 / d]`:
1. `E_R(W_x^{⊗n}) = n E_R(W_x)` for all `n ≥ 1` (weak single-copy additivity),
2. `E_R^∞(W_x) = E_R(W_x)`,
3. `E_R(W_x ⊗ W_1) = 1 + L(x) < E_R(W_x) + E_R(W_1)` (failure of cross-partner single-copy additivity). -/
theorem werner_weak_strong_separation {d : ℕ} (hd : 3 ≤ d) {x : ℝ}
    (hxa : 1 / ((d - 1 : ℕ) : ℝ) < x) (hx2d : x ≤ 2 / (d : ℝ)) :
    (∀ n : ℕ, 1 ≤ n → relEntEntang (bipartitePower n (wernerState d x)) = (n : ℝ) * relEntEntang (wernerState d x)) ∧
    regRelEntEntang (wernerState d x) = relEntEntang (wernerState d x) ∧
    relEntEntang (tensorBipartite (wernerState d x) (wernerState d 1)) <
      relEntEntang (wernerState d x) + relEntEntang (wernerState d 1) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd2 : 2 ≤ d := by omega
  have hx0 : 0 ≤ x := le_trans (by
    have : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
    positivity) hxa.le
  have hx1 : x ≤ 1 := le_trans hx2d (by
    rw [div_le_one (by positivity)]; exact_mod_cast hd2)
  have hWx := wernerState_isDensityMatrix hd2 (by linarith) hx1
  have hweak : ∀ n : ℕ, 1 ≤ n →
      relEntEntang (bipartitePower n (wernerState d x)) = (n : ℝ) * relEntEntang (wernerState d x) :=
    fun n hn => werner_weak_additivity hd2 hx0 hx2d hx1 n hn
  have hreg : regRelEntEntang (wernerState d x) = relEntEntang (wernerState d x) := by
    have htend := regRelEntEntang_tendsto hWx
    have hev : ∀ᶠ n : ℕ in atTop,
        relEntEntang (bipartitePower n (wernerState d x)) / (n : ℝ) = relEntEntang (wernerState d x) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hweak n hn, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hE1 : relEntEntang (wernerState d 1) = 1 := by
    have h := werner_relEntEntang hd2 (show (0 : ℝ) ≤ 1 by norm_num) le_rfl
    dsimp only at h; rw [h]; norm_num [log2]
  have hstrict : relEntEntang (tensorBipartite (wernerState d x) (wernerState d 1)) <
      relEntEntang (wernerState d x) + relEntEntang (wernerState d 1) := by
    rw [werner_sharp_W1 hd2 hx0 hx1, hE1]
    linarith [wernerL_lt_relEntEntang_of_gt hd2 hxa hx1]
  exact ⟨hweak, hreg, hstrict⟩

end WernerThreshold

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
