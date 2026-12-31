import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.QuantumPrelim
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Section III (Theorem 1): Commuting-Projector QMDS Codes, Quantum Matchings, and Length Bounds

Formalizes Theorem 1 (`thm:commuting`) of `paper/quantum-mds-length-geometry-bounds/main.tex`:
- **Part (a)**:
  - `d4_boundary_qpm`: At `d = 4, n = Q + 2`, the weight-2 error projectors `E_{i, j}` form a
    quantum perfect matching of `K_{Q + 2}` on `H_rem` (Eq. (9)), with uniform rank `(Q - 1)^2 K`
    and uniform disjoint overlap `Tr(E_{i, j} E_{k, l}) = (Q - 1) K`.
  - `d_ge_5_boundary_povm_steiner`: At `5 ≤ d ≤ Q, n = Q + d - 2`, for any fixed pair `{a, b}`,
    the compressed operators `M_S = H_{a, b} E_S H_{a, b}` (`S ⊆ V' = [n] \ {a, b}, |S| = d - 2`)
    form a POVM Steiner system `S(d - 3, d - 2, Q + d - 4)` with `∑_{l ∈ V' \ T} M_{T ∪ {l}} = H_{a, b}`
    and `Tr(M_S) = (Q - 1) K` (Eq. (10)).
- **Part (b)**:
  - `commuting_length_bound_odd_q`: `n ≤ q^2 + d - 3` for every odd integer `q ≥ 3` and `d ≥ 4`.
  - `commuting_length_bound_not_div6`: `n ≤ q^2 + d - 3` for every integer `q ≥ 2` with `6 ∤ q`
    and `d ≥ 5`.
  - `commuting_length_bound_div6`: `n ≤ q^2 + d - 3` for every integer `q` with `6 ∣ q` and
    `d ≥ r_min + 2`, where `r_min` is the smallest prime factor of `q^2 - 1`.
  - `commuting_length_bound_even_not_div3`: `n ≤ q^2 + d - 4` for every even integer `q ≥ 2`
    with `3 ∤ q` and `d ≥ 5`.
- **Part (c)**:
  - `odd_q_d5_cycle_packing`: Odd-`q` (`q ≥ 3`, `Q = q^2 ≥ 9`) cycle-packing structure at
    `d = 5, n = Q + 2`: dimensions of `H_free` and `H_{d, e}`, vertex degrees in `{0, 2}` for
    uncovered graphs `M(w)` and `M'(v)`, exact overlap identities Eq. (11), exact means
    `(Q + 2)(Q + 1)^2 / (2(Q^2 + 1))` and `Q / 2`, and exact positive variance excess
    `Q(2Q - 1)(Q + 2)(Q^2 - 1) / (18(Q^2 + 1)^2) > 0` for all odd squares `Q = q^2 ≥ 9`.
-/

namespace InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds

set_option maxHeartbeats 800000

noncomputable section

open scoped BigOperators Matrix

/-! ### Part 1: Commuting-Projector QMDS & Algebraic Joint `0/1` Assignment -/

/-- A commuting-projector `((n, q^{n + 2 - 2d}, d))_q` QMDS code: a QMDS code whose
weight-`(d - 2)` lifted reduced-state projectors `{Π_Z : |Z| = d - 2}` pairwise commute. -/
structure IsCommutingQMDS (n q d : ℕ) (B : UnitaryErrorBasis q) (P : Op n q) : Prop
    extends IsQMDSCode n q d B P where
  comm : ∀ Z₁ Z₂ : Finset (Fin n), Z₁.card = d - 2 → Z₂.card = d - 2 →
    liftedReduced Z₁ P * liftedReduced Z₂ P = liftedReduced Z₂ P * liftedReduced Z₁ P

/-- Complementary projector idempotence `(1 - A)^2 = 1 - A` whenever `A^2 = A`. -/
lemma one_sub_idem {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℂ}
    (hA : A * A = A) : (1 - A) * (1 - A) = 1 - A := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, hA]; abel

/-- Polymorphic projector-compression algebra: if `H` and `{E_i}` are pairwise commuting
Hermitian projectors, then `{H * E_i}` are pairwise commuting Hermitian projectors
equal to `H * E_i * H` and commuting with `H`. -/
lemma proj_mul_comm_pack {α ι : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hHH : Hᴴ = H) (hHI : H * H = H)
    (E : ι → Matrix α α ℂ)
    (hEH : ∀ i, (E i)ᴴ = E i) (hEI : ∀ i, E i * E i = E i)
    (hE_comm : ∀ i j, E i * E j = E j * E i)
    (hHE_comm : ∀ i, H * E i = E i * H) :
    (∀ i, H * E i = H * E i * H) ∧
    (∀ i, (H * E i)ᴴ = H * E i) ∧
    (∀ i, (H * E i) * (H * E i) = H * E i) ∧
    (∀ i j, (H * E i) * (H * E j) = (H * E j) * (H * E i)) ∧
    (∀ i, (H * E i) * H = H * (H * E i)) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · calc H * E i = (H * H) * E i := by rw [hHI]
      _ = H * (H * E i) := by rw [Matrix.mul_assoc]
      _ = H * (E i * H) := by rw [hHE_comm i]
      _ = H * E i * H := by rw [Matrix.mul_assoc]
  · rw [Matrix.conjTranspose_mul, hEH i, hHH, ← hHE_comm i]
  · calc (H * E i) * (H * E i) = H * (E i * H) * E i := by simp only [Matrix.mul_assoc]
      _ = (H * H) * (E i * E i) := by rw [← hHE_comm i]; simp only [Matrix.mul_assoc]
      _ = H * E i := by rw [hHI, hEI i]
  · calc (H * E i) * (H * E j) = H * (E i * H) * E j := by simp only [Matrix.mul_assoc]
      _ = (H * H) * (E i * E j) := by rw [← hHE_comm i]; simp only [Matrix.mul_assoc]
      _ = (H * H) * (E j * E i) := by rw [hE_comm i j]
      _ = H * (H * E j) * E i := by simp only [Matrix.mul_assoc]
      _ = H * (E j * H) * E i := by rw [hHE_comm j]
      _ = (H * E j) * (H * E i) := by simp only [Matrix.mul_assoc]
  · calc (H * E i) * H = H * (E i * H) := by rw [Matrix.mul_assoc]
      _ = H * (H * E i) := by rw [← hHE_comm i]

/-- A Hermitian idempotent matrix with trace `0` is the zero matrix. -/
lemma proj_eq_zero_of_trace_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hH : Aᴴ = A) (hI : A * A = A) (htr : A.trace = 0) : A = 0 := by
  have h1 : (Aᴴ * A).trace.re = 0 := by rw [hH, hI, htr]; simp
  have hsum : ∑ i : α, ∑ j : α, normSqC (A i j) = 0 := by
    rw [← h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      complex_re_sum, normSqC]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    Finset.sum_nonneg fun b _ => normSqC_nonneg _)).mp hsum i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => normSqC_nonneg _)).mp hi j (Finset.mem_univ j)
  exact (normSqC_eq_zero_iff _).mp hj

/-- If `A` and `B` are Hermitian orthogonal projectors with `A * B = A` and `A.trace = B.trace`,
then `A = B`. -/
lemma proj_eq_of_le_of_trace_eq {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hAH : Aᴴ = A) (hAI : A * A = A)
    (hBH : Bᴴ = B) (hBI : B * B = B) (hAB : A * B = A) (htr : A.trace = B.trace) : A = B := by
  have hBA : B * A = A := by
    have := congr_arg Matrix.conjTranspose hAB
    simpa [Matrix.conjTranspose_mul, hAH, hBH] using this
  have hsubH : (B - A)ᴴ = B - A := by rw [Matrix.conjTranspose_sub, hBH, hAH]
  have hsubI : (B - A) * (B - A) = B - A := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hBI, hBA, hAB, hAI]; abel
  have hsubTr : (B - A).trace = 0 := by rw [Matrix.trace_sub, htr, sub_self]
  exact (sub_eq_zero.mp (proj_eq_zero_of_trace_eq_zero hsubH hsubI hsubTr)).symm

/-- Purely algebraic simultaneous `0/1` assignment for any finite family `{F_i}` of pairwise
commuting Hermitian projectors commuting with a nonzero Hermitian projector `H`:
there exists a nonzero Hermitian projector `R ≤ H` and `lam : ι → ℕ` (`lam i ∈ {0, 1}`)
such that `F i * R = (lam i : ℂ) • R` for all `i`. -/
theorem exists_joint_proj_assignment {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι]
    (H : Matrix α α ℂ) (hH_ne : H ≠ 0) (hHH : Hᴴ = H) (hHI : H * H = H)
    (F : ι → Matrix α α ℂ)
    (hFH : ∀ i, (F i)ᴴ = F i) (hFI : ∀ i, F i * F i = F i)
    (hF_comm : ∀ i j, F i * F j = F j * F i)
    (hFH_comm : ∀ i, F i * H = H * F i) :
    ∃ (R : Matrix α α ℂ) (lam : ι → ℕ),
      R ≠ 0 ∧ Rᴴ = R ∧ R * R = R ∧ H * R = R ∧
      (∀ i, lam i = 0 ∨ lam i = 1) ∧
      (∀ i, F i * R = (lam i : ℂ) • R) := by
  -- Induct on subsets s ⊆ Finset.univ
  have hind : ∀ s : Finset ι, ∃ (R : Matrix α α ℂ) (lam : ι → ℕ),
      R ≠ 0 ∧ Rᴴ = R ∧ R * R = R ∧ H * R = R ∧
      (∀ j, F j * R = R * F j) ∧
      (∀ i, lam i = 0 ∨ lam i = 1) ∧
      (∀ i ∈ s, F i * R = (lam i : ℂ) • R) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨H, fun _ => 0, hH_ne, hHH, hHI, hHI, hFH_comm, fun _ => Or.inl rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert a s ha ih =>
      obtain ⟨R, lam, hRne, hRH, hRI, hHR, hRF, hlam01, hlam⟩ := ih
      by_cases h1 : F a * R ≠ 0
      · refine ⟨F a * R, fun i => if i = a then 1 else lam i, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Matrix.conjTranspose_mul, hRH, hFH a, hRF a]
        · calc (F a * R) * (F a * R) = F a * (R * F a) * R := by simp only [Matrix.mul_assoc]
            _ = (F a * F a) * (R * R) := by rw [← hRF a]; simp only [Matrix.mul_assoc]
            _ = F a * R := by rw [hFI a, hRI]
        · rw [← Matrix.mul_assoc, ← hFH_comm a, Matrix.mul_assoc, hHR]
        · intro j
          calc F j * (F a * R) = (F j * F a) * R := by rw [Matrix.mul_assoc]
            _ = (F a * F j) * R := by rw [hF_comm j a]
            _ = F a * (R * F j) := by rw [Matrix.mul_assoc, hRF j]
            _ = (F a * R) * F j := by rw [Matrix.mul_assoc]
        · intro i; by_cases hia : i = a <;> simp [hia, hlam01 i]
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | his
          · simp only [ite_true, Nat.cast_one, one_smul, ← Matrix.mul_assoc, hFI i]
          · have hia : i ≠ a := fun h => ha (h ▸ his)
            simp only [hia, ite_false]
            calc F i * (F a * R) = F a * (F i * R) := by
                  rw [← Matrix.mul_assoc, hF_comm i a, Matrix.mul_assoc]
              _ = F a * ((lam i : ℂ) • R) := by rw [hlam i his]
              _ = (lam i : ℂ) • (F a * R) := by rw [Matrix.mul_smul]
      · push Not at h1
        -- F a * R = 0, so keep R and set lam a = 0!
        refine ⟨R, fun i => if i = a then 0 else lam i, hRne, hRH, hRI, hHR, hRF, ?_, ?_⟩
        · intro i; by_cases hia : i = a <;> simp [hia, hlam01 i]
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | his
          · simp [h1]
          · have hia : i ≠ a := fun h => ha (h ▸ his)
            simp [hia, hlam i his]
  obtain ⟨R, lam, hRne, hRH, hRI, hHR, _, hlam01, hlam⟩ := hind Finset.univ
  exact ⟨R, lam, hRne, hRH, hRI, hHR, hlam01, fun i => hlam i (Finset.mem_univ i)⟩

/-- Extracting an integer identity from a projector sum identity on a joint projector `R ≠ 0`. -/
lemma sum_lam_eq_of_sum_proj_eq {α ι : Type*} [Fintype α] [DecidableEq α]
    {H R : Matrix α α ℂ} {F : ι → Matrix α α ℂ} {lam : ι → ℕ}
    (hRne : R ≠ 0) (hHR : H * R = R) (hlam : ∀ i, F i * R = (lam i : ℂ) • R)
    {s : Finset ι} {c : ℕ} (hsum : ∑ i ∈ s, F i = (c : ℂ) • H) :
    ∑ i ∈ s, lam i = c := by
  have h1 : (∑ i ∈ s, F i) * R = ((∑ i ∈ s, lam i : ℕ) : ℂ) • R := by
    rw [Finset.sum_mul]
    trans ∑ i ∈ s, (lam i : ℂ) • R
    · exact Finset.sum_congr rfl fun i _ => hlam i
    · rw [← Finset.sum_smul, Nat.cast_sum]
  have h2 : (∑ i ∈ s, F i) * R = (c : ℂ) • R := by
    rw [hsum, Matrix.smul_mul, hHR]
  have h3 : (((∑ i ∈ s, lam i : ℕ) : ℂ) - (c : ℂ)) • R = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  have h4 : ((∑ i ∈ s, lam i : ℕ) : ℂ) - (c : ℂ) = 0 :=
    (smul_eq_zero.mp h3).resolve_right hRne
  exact_mod_cast sub_eq_zero.mp h4

/-- Simultaneous orthogonal decomposition of a Hermitian projector `H` into joint `0/1`
eigenprojectors of a finite commuting family `{F_i : i ∈ ι}` of Hermitian projectors
commuting with `H`. -/
lemma exists_joint_proj_decomp {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι]
    (H : Matrix α α ℂ) (hHH : Hᴴ = H) (hHI : H * H = H)
    (F : ι → Matrix α α ℂ)
    (hFH : ∀ i, (F i)ᴴ = F i) (hFI : ∀ i, F i * F i = F i)
    (hF_comm : ∀ i j, F i * F j = F j * F i)
    (hFH_comm : ∀ i, F i * H = H * F i) :
    ∃ P : (ι → Bool) → Matrix α α ℂ,
      (∀ ω, (P ω)ᴴ = P ω ∧ P ω * P ω = P ω ∧ H * P ω = P ω) ∧
      (∑ ω : ι → Bool, P ω = H) ∧
      (∀ ω i, F i * P ω = (if ω i then (1 : ℂ) else 0) • P ω) := by
  -- Induct on s : Finset ι, keeping P supported on functions that are false outside s
  have hind : ∀ s : Finset ι, ∃ P : (ι → Bool) → Matrix α α ℂ,
      (∀ ω, (P ω)ᴴ = P ω ∧ P ω * P ω = P ω ∧ H * P ω = P ω ∧ ∀ j, F j * P ω = P ω * F j) ∧
      (∀ ω, (∃ i ∉ s, ω i = true) → P ω = 0) ∧
      (∑ ω : ι → Bool, P ω = H) ∧
      (∀ ω, ∀ i ∈ s, F i * P ω = (if ω i then (1 : ℂ) else 0) • P ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun ω => if ω = (fun _ => false) then H else 0, ?_, ?_, ?_, ?_⟩
      · intro ω; by_cases h : ω = (fun _ => false)
        · simp [h, hHH, hHI, hFH_comm]
        · simp [h]
      · intro ω ⟨i, _, hi⟩
        have hne : ω ≠ (fun _ => false) := fun h => by rw [h] at hi; simp at hi
        simp [hne]
      · simp
      · intro _ _ h; exact absurd h (Finset.notMem_empty _)
    | @insert a s ha ih =>
      obtain ⟨P, hPprops, hPsupp, hPsum, hPeig⟩ := ih
      let Q : (ι → Bool) → Matrix α α ℂ := fun ω =>
        let ω0 := Function.update ω a false
        if ω a then F a * P ω0 else (1 - F a) * P ω0
      refine ⟨Q, ?_, ?_, ?_, ?_⟩
      · intro ω
        set ω0 := Function.update ω a false
        have h0 := hPprops ω0
        by_cases hwa : ω a = true
        · simp only [Q, hwa, ite_true]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Matrix.conjTranspose_mul, h0.1, hFH a, h0.2.2.2 a]
          · calc (F a * P ω0) * (F a * P ω0) = F a * (P ω0 * F a) * P ω0 := by simp only [Matrix.mul_assoc]
              _ = (F a * F a) * (P ω0 * P ω0) := by rw [← h0.2.2.2 a]; simp only [Matrix.mul_assoc]
              _ = F a * P ω0 := by rw [hFI a, h0.2.1]
          · rw [← Matrix.mul_assoc, ← hFH_comm a, Matrix.mul_assoc, h0.2.2.1]
          · intro j
            calc F j * (F a * P ω0) = (F j * F a) * P ω0 := by rw [Matrix.mul_assoc]
              _ = (F a * F j) * P ω0 := by rw [hF_comm j a]
              _ = F a * (P ω0 * F j) := by rw [Matrix.mul_assoc, h0.2.2.2 j]
              _ = (F a * P ω0) * F j := by rw [Matrix.mul_assoc]
        · have hwa' : ω a = false := Bool.eq_false_iff.mpr hwa
          simp only [Q, hwa', Bool.false_eq_true, ite_false]
          have h1H : (1 - F a)ᴴ = 1 - F a := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hFH a]
          have h1I : (1 - F a) * (1 - F a) = 1 - F a := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hFI a]; abel
          have h1P : (1 - F a) * P ω0 = P ω0 * (1 - F a) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h0.2.2.2 a]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Matrix.conjTranspose_mul, h0.1, h1H, ← h1P]
          · calc ((1 - F a) * P ω0) * ((1 - F a) * P ω0)
                = (1 - F a) * (P ω0 * (1 - F a)) * P ω0 := by simp only [Matrix.mul_assoc]
              _ = ((1 - F a) * (1 - F a)) * (P ω0 * P ω0) := by rw [← h1P]; simp only [Matrix.mul_assoc]
              _ = (1 - F a) * P ω0 := by rw [h1I, h0.2.1]
          · calc H * ((1 - F a) * P ω0) = (H * (1 - F a)) * P ω0 := (Matrix.mul_assoc _ _ _).symm
              _ = ((1 - F a) * H) * P ω0 := by
                  congr 1; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hFH_comm a]
              _ = (1 - F a) * P ω0 := by rw [Matrix.mul_assoc, h0.2.2.1]
          · intro j
            have h1Fj : F j * (1 - F a) = (1 - F a) * F j := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hF_comm j a]
            calc F j * ((1 - F a) * P ω0) = (F j * (1 - F a)) * P ω0 := by rw [Matrix.mul_assoc]
              _ = (1 - F a) * (F j * P ω0) := by rw [h1Fj, Matrix.mul_assoc]
              _ = (1 - F a) * (P ω0 * F j) := by rw [h0.2.2.2 j]
              _ = ((1 - F a) * P ω0) * F j := by rw [Matrix.mul_assoc]
      · intro ω ⟨i, hi, hwi⟩
        have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
        have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
        have h0 : P (Function.update ω a false) = 0 :=
          hPsupp _ ⟨i, his, by simp [hia, hwi]⟩
        by_cases hwa : ω a = true <;> simp [Q, hwa, h0]
      · -- ∑ ω, Q ω = ∑_{ω : ω a = false} (Q (update ω a true) + Q ω) = ∑_{ω : ω a = false} P ω = H!
        have hsplit : ∑ ω : ι → Bool, Q ω =
            (∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω a = true), Q ω) +
            (∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω a = false), Q ω) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : ι → Bool => ω a = true)]
          refine congr_arg (_ + ·) (Finset.sum_congr (by ext ω; simp) (fun _ _ => rfl))
        rw [hsplit]
        have hbij : ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω a = true), Q ω =
            ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω a = false), F a * P ω := by
          refine Finset.sum_bij (fun ω _ => Function.update ω a false) ?_ ?_ ?_ ?_
          · intro ω _; simp
          · intro ω₁ h₁ ω₂ h₂ heq
            funext i; by_cases hia : i = a
            · rw [hia, (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
            · have := congr_fun heq i; simpa [hia] using this
          · intro ω hω
            refine ⟨Function.update ω a true, by simp, ?_⟩
            funext i; by_cases hia : i = a
            · rw [hia, (Finset.mem_filter.mp hω).2]; simp
            · simp [hia]
          · intro ω hω; simp [Q, (Finset.mem_filter.mp hω).2]
        have hfalse : ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω a = false), Q ω =
            ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω a = false), (1 - F a) * P ω := by
          refine Finset.sum_congr rfl fun ω hω => ?_
          have hwf : ω a = false := (Finset.mem_filter.mp hω).2
          have hupd : Function.update ω a false = ω := by
            funext i; by_cases hia : i = a <;> simp [hia, hwf]
          simp [Q, hwf, hupd]
        rw [hbij, hfalse, ← Finset.sum_add_distrib]
        have hcomb : ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω a = false),
            (F a * P ω + (1 - F a) * P ω) =
            ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ω a = false), P ω := by
          refine Finset.sum_congr rfl fun ω _ => by
            rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
        rw [hcomb, ← hPsum]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun ω _ hnot => ?_
        have hwt : ω a = true := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at hnot
          exact hnot
        exact hPsupp ω ⟨a, ha, hwt⟩
      · intro ω i hi
        set ω0 := Function.update ω a false
        rcases Finset.mem_insert.mp hi with rfl | his
        · by_cases hwa : ω i = true
          · simp only [Q, hwa, ite_true, one_smul, ← Matrix.mul_assoc, hFI i]
          · have hwa' : ω i = false := Bool.eq_false_iff.mpr hwa
            simp only [Q, hwa', Bool.false_eq_true, ite_false, zero_smul, ← Matrix.mul_assoc,
              Matrix.mul_sub, Matrix.mul_one, hFI i, sub_self, Matrix.zero_mul]
        · have hia : i ≠ a := fun h => ha (h ▸ his)
          have hwi : ω0 i = ω i := by simp [ω0, hia]
          by_cases hwa : ω a = true
          · simp only [Q, hwa, ite_true]
            calc F i * (F a * P ω0) = F a * (F i * P ω0) := by
                  rw [← Matrix.mul_assoc, hF_comm i a, Matrix.mul_assoc]
              _ = F a * ((if ω0 i then (1 : ℂ) else 0) • P ω0) := by rw [hPeig ω0 i his]
              _ = (if ω i then (1 : ℂ) else 0) • (F a * P ω0) := by rw [hwi, Matrix.mul_smul]
          · have hwa' : ω a = false := Bool.eq_false_iff.mpr hwa
            simp only [Q, hwa', Bool.false_eq_true, ite_false]
            have h1Fj : F i * (1 - F a) = (1 - F a) * F i := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hF_comm i a]
            calc F i * ((1 - F a) * P ω0) = (1 - F a) * (F i * P ω0) := by
                  rw [← Matrix.mul_assoc, h1Fj, Matrix.mul_assoc]
              _ = (1 - F a) * ((if ω0 i then (1 : ℂ) else 0) • P ω0) := by rw [hPeig ω0 i his]
              _ = (if ω i then (1 : ℂ) else 0) • ((1 - F a) * P ω0) := by rw [hwi, Matrix.mul_smul]
  obtain ⟨P, hPprops, _, hPsum, hPeig⟩ := hind Finset.univ
  exact ⟨P, fun ω => ⟨(hPprops ω).1, (hPprops ω).2.1, (hPprops ω).2.2.1⟩, hPsum,
    fun ω i => hPeig ω i (Finset.mem_univ i)⟩

/-- Imaginary part commutes with finite sums. -/
lemma complex_im_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-- If `H = ∑_ω P_ω` is a decomposition into Hermitian projectors, `A * P_ω = (c ω : ℂ) • P_ω`
with real `c ω ≥ 0` whenever `P_ω ≠ 0`, and `(A * H).trace = 0`, then `A * H = 0`. -/
lemma op_mul_proj_eq_zero_of_trace_zero {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω]
    {A H : Matrix α α ℂ} {P : Ω → Matrix α α ℂ} {c : Ω → ℝ}
    (hP : ∀ ω, (P ω)ᴴ = P ω ∧ P ω * P ω = P ω)
    (hsum : ∑ ω : Ω, P ω = H)
    (heig : ∀ ω, A * P ω = (c ω : ℂ) • P ω)
    (hnn : ∀ ω, P ω ≠ 0 → 0 ≤ c ω)
    (htr : (A * H).trace = 0) : A * H = 0 := by
  have htr_re : ∑ ω : Ω, c ω * (P ω).trace.re = 0 := by
    have h1 : (A * H).trace = ∑ ω : Ω, (c ω : ℂ) * (P ω).trace := by
      rw [← hsum, Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun ω _ => by rw [heig ω, Matrix.trace_smul, smul_eq_mul]
    rw [htr] at h1
    have h2 := congr_arg Complex.re h1.symm
    simpa [complex_re_sum] using h2
  have hPtr_nn : ∀ ω, 0 ≤ (P ω).trace.re := fun ω => by
    have h1 : (P ω).trace.re = ((P ω)ᴴ * P ω).trace.re := by rw [(hP ω).1, (hP ω).2]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, complex_re_sum]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      rw [mul_comm]; exact normSqC_nonneg _
  have hterm_nn : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ c ω * (P ω).trace.re := fun ω _ => by
    by_cases h0 : P ω = 0
    · simp [h0]
    · exact mul_nonneg (hnn ω h0) (hPtr_nn ω)
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [heig ω]
  by_cases h0 : P ω = 0
  · simp [h0]
  · have hprod0 : c ω * (P ω).trace.re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp htr_re ω (Finset.mem_univ ω)
    have htr_ne : (P ω).trace.re ≠ 0 := by
      intro htr0
      have htr_im : (P ω).trace.im = 0 := by
        have h1 : (P ω).trace = ((P ω)ᴴ * P ω).trace := by rw [(hP ω).1, (hP ω).2]
        rw [h1]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
        have hre : ∀ i j, ((star (P ω j i)) * P ω j i).im = 0 := fun i j => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj]; simp
        rw [complex_im_sum]
        refine Finset.sum_eq_zero fun i _ => by
          rw [complex_im_sum]; exact Finset.sum_eq_zero fun j _ => hre i j
      exact h0 (proj_eq_zero_of_trace_eq_zero (hP ω).1 (hP ω).2 (Complex.ext htr0 htr_im))
    have hc0 : c ω = 0 := (mul_eq_zero.mp hprod0).resolve_right htr_ne
    simp [hc0]

/-! ### Part 2: Exact-Support Layer Orthogonality, Rank, and Universal Overlap Trace Formula -/

/-- Disjointness of exact-support layers inside any `Z` of size `≤ d - 1`:
if `|S₁ ∪ S₂| ≤ d - 1` and `S₁ ≠ S₂`, then `E_{S₁}(P) * E_{S₂}(P) = 0`. -/
lemma exactErrorOp_mul_eq_zero {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) {S₁ S₂ : Finset (Fin n)}
    (hU : (S₁ ∪ S₂).card ≤ d - 1) (hne : S₁ ≠ S₂) :
    exactErrorOp B S₁ P * exactErrorOp B S₂ P = 0 := by
  set Z := S₁ ∪ S₂
  -- Every α with opSupp α = S₁ and β with opSupp β = S₂ satisfies α ≠ β and supp ⊆ Z!
  obtain ⟨_, hZidem, _⟩ := qmds_twirl_proj hP Z hU
  rw [← subset_twirl_eq B Z P] at hZidem
  let FZ := Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ Z)
  have hT_proj : ∀ α : BasisIdx n q,
      (tensorOp B α * P * (tensorOp B α)ᴴ)ᴴ = tensorOp B α * P * (tensorOp B α)ᴴ ∧
      (tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B α * P * (tensorOp B α)ᴴ) =
        tensorOp B α * P * (tensorOp B α)ᴴ := fun α =>
    ⟨by simp [Matrix.conjTranspose_mul, hP.herm, Matrix.mul_assoc], by
      calc (tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B α * P * (tensorOp B α)ᴴ)
          = tensorOp B α * P * ((tensorOp B α)ᴴ * tensorOp B α) * P * (tensorOp B α)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = tensorOp B α * P * (tensorOp B α)ᴴ := by
            rw [tensorOp_unitary_left, Matrix.mul_one, Matrix.mul_assoc (tensorOp B α), hP.idem]⟩
  have htr_off : ∑ α ∈ FZ, ∑ β ∈ FZ.erase α,
      ((tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ)).trace.re = 0 := by
    have h1' := congr_arg (fun M => M.trace.re) hZidem
    rw [Finset.sum_mul, Matrix.trace_sum, complex_re_sum] at h1'
    simp_rw [Finset.mul_sum, Matrix.trace_sum, complex_re_sum] at h1'
    have hsplit : ∑ α ∈ FZ, ∑ β ∈ FZ,
        ((tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ)).trace.re =
        (∑ α ∈ FZ, (tensorOp B α * P * (tensorOp B α)ᴴ).trace.re) +
        (∑ α ∈ FZ, ∑ β ∈ FZ.erase α,
          ((tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ)).trace.re) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [← Finset.add_sum_erase _ _ hα, (hT_proj α).2]
    rw [hsplit] at h1'; linarith
  have hnn : ∀ α ∈ FZ, ∀ β ∈ FZ.erase α,
      0 ≤ ((tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ)).trace.re := by
    intro α _ β _
    set Tα := tensorOp B α * P * (tensorOp B α)ᴴ
    set Tβ := tensorOp B β * P * (tensorOp B β)ᴴ
    rw [trace_T_proj_mul_eq_normSq (hT_proj α).1 (hT_proj α).2 (hT_proj β).1 (hT_proj β).2]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, complex_re_sum]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rw [mul_comm]; exact normSqC_nonneg _
  simp only [exactErrorOp]
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun α hα => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun β hβ => ?_
  have hαF : α ∈ FZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2 ▸ Finset.subset_union_left⟩
  have hβF : β ∈ FZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hβ).2 ▸ Finset.subset_union_right⟩
  have hαβ : α ≠ β := fun h => hne ((Finset.mem_filter.mp hα).2.symm.trans (h ▸ (Finset.mem_filter.mp hβ).2))
  have h1' := (Finset.sum_eq_zero_iff_of_nonneg (fun a ha => Finset.sum_nonneg (hnn a ha))).mp htr_off α hαF
  have htr0 := (Finset.sum_eq_zero_iff_of_nonneg (hnn α hαF)).mp h1' β (Finset.mem_erase.mpr ⟨hαβ.symm, hβF⟩)
  set Tα := tensorOp B α * P * (tensorOp B α)ᴴ
  set Tβ := tensorOp B β * P * (tensorOp B β)ᴴ
  have htr0' : ((Tα * Tβ)ᴴ * (Tα * Tβ)).trace.re = 0 := by
    rw [← trace_T_proj_mul_eq_normSq (hT_proj α).1 (hT_proj α).2 (hT_proj β).1 (hT_proj β).2]
    exact htr0
  have hsum_sq : ∑ i : QConfig n q, ∑ j : QConfig n q, normSqC ((Tα * Tβ) i j) = 0 := by
    rw [← htr0']
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, complex_re_sum, normSqC]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  ext i j
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    Finset.sum_nonneg fun b _ => normSqC_nonneg _)).mp hsum_sq i (Finset.mem_univ i)
  have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => normSqC_nonneg _)).mp ha j (Finset.mem_univ j)
  exact (normSqC_eq_zero_iff _).mp hb

/-- Exact-support error layer `E_S(P)` for `|S| ≤ d - 1` is a Hermitian orthogonal projector
of trace `K * (q^2 - 1)^|S|`. -/
lemma exactErrorOp_proj {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) {S : Finset (Fin n)} (hS : S.card ≤ d - 1) :
    (exactErrorOp B S P)ᴴ = exactErrorOp B S P ∧
    exactErrorOp B S P * exactErrorOp B S P = exactErrorOp B S P ∧
    (exactErrorOp B S P).trace = ((qmdsK n q d * (q * q - 1) ^ S.card : ℕ) : ℂ) := by
  have h1 : (exactErrorOp B S P)ᴴ = exactErrorOp B S P := by
    simp only [exactErrorOp, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP.herm, Matrix.mul_assoc]
  -- Idempotence: Π_S = ∑_{U ⊆ S} E_U, and distinct E_U are pairwise orthogonal; also E_S² = E_S
  -- from Π_S² = Π_S and pairwise orthogonality of distinct T_α!
  have h2 : exactErrorOp B S P * exactErrorOp B S P = exactErrorOp B S P := by
    obtain ⟨_, hZidem, _⟩ := qmds_twirl_proj hP S hS
    rw [← subset_twirl_eq B S P] at hZidem
    let FZ := Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ S)
    have hT_proj : ∀ α : BasisIdx n q,
        (tensorOp B α * P * (tensorOp B α)ᴴ)ᴴ = tensorOp B α * P * (tensorOp B α)ᴴ ∧
        (tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B α * P * (tensorOp B α)ᴴ) =
          tensorOp B α * P * (tensorOp B α)ᴴ := fun α =>
      ⟨by simp [Matrix.conjTranspose_mul, hP.herm, Matrix.mul_assoc], by
        calc (tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B α * P * (tensorOp B α)ᴴ)
            = tensorOp B α * P * ((tensorOp B α)ᴴ * tensorOp B α) * P * (tensorOp B α)ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = tensorOp B α * P * (tensorOp B α)ᴴ := by
              rw [tensorOp_unitary_left, Matrix.mul_one, Matrix.mul_assoc (tensorOp B α), hP.idem]⟩
    have htr_off : ∑ α ∈ FZ, ∑ β ∈ FZ.erase α,
        ((tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ)).trace.re = 0 := by
      have h1' := congr_arg (fun M => M.trace.re) hZidem
      rw [Finset.sum_mul, Matrix.trace_sum, complex_re_sum] at h1'
      simp_rw [Finset.mul_sum, Matrix.trace_sum, complex_re_sum] at h1'
      have hsplit : ∑ α ∈ FZ, ∑ β ∈ FZ,
          ((tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ)).trace.re =
          (∑ α ∈ FZ, (tensorOp B α * P * (tensorOp B α)ᴴ).trace.re) +
          (∑ α ∈ FZ, ∑ β ∈ FZ.erase α,
            ((tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ)).trace.re) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [← Finset.add_sum_erase _ _ hα, (hT_proj α).2]
      rw [hsplit] at h1'; linarith
    have hnn : ∀ α ∈ FZ, ∀ β ∈ FZ.erase α,
        0 ≤ ((tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ)).trace.re := by
      intro α _ β _
      set Tα := tensorOp B α * P * (tensorOp B α)ᴴ
      set Tβ := tensorOp B β * P * (tensorOp B β)ᴴ
      rw [trace_T_proj_mul_eq_normSq (hT_proj α).1 (hT_proj α).2 (hT_proj β).1 (hT_proj β).2]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, complex_re_sum]
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      rw [mul_comm]; exact normSqC_nonneg _
    simp only [exactErrorOp]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single α]
    · exact (hT_proj α).2
    · intro β hβ hne
      have hαF : α ∈ FZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2 ▸ le_rfl⟩
      have hβF : β ∈ FZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hβ).2 ▸ le_rfl⟩
      have h1' := (Finset.sum_eq_zero_iff_of_nonneg (fun a ha => Finset.sum_nonneg (hnn a ha))).mp htr_off α hαF
      have htr0 := (Finset.sum_eq_zero_iff_of_nonneg (hnn α hαF)).mp h1' β (Finset.mem_erase.mpr ⟨hne, hβF⟩)
      set Tα := tensorOp B α * P * (tensorOp B α)ᴴ
      set Tβ := tensorOp B β * P * (tensorOp B β)ᴴ
      have htr0' : ((Tα * Tβ)ᴴ * (Tα * Tβ)).trace.re = 0 := by
        rw [← trace_T_proj_mul_eq_normSq (hT_proj α).1 (hT_proj α).2 (hT_proj β).1 (hT_proj β).2]
        exact htr0
      have hsum_sq : ∑ i : QConfig n q, ∑ j : QConfig n q, normSqC ((Tα * Tβ) i j) = 0 := by
        rw [← htr0']
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, complex_re_sum, normSqC]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
      ext i j
      have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => normSqC_nonneg _)).mp hsum_sq i (Finset.mem_univ i)
      have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => normSqC_nonneg _)).mp ha j (Finset.mem_univ j)
      exact (normSqC_eq_zero_iff _).mp hb
    · intro h; exact absurd hα h
  have h3 : (exactErrorOp B S P).trace = ((qmdsK n q d * (q * q - 1) ^ S.card : ℕ) : ℂ) := by
    simp only [exactErrorOp, Matrix.trace_sum]
    have hterm : ∀ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α = S),
        (tensorOp B α * P * (tensorOp B α)ᴴ).trace = (qmdsK n q d : ℂ) := by
      intro α _
      calc (tensorOp B α * P * (tensorOp B α)ᴴ).trace
          = ((tensorOp B α)ᴴ * (tensorOp B α * P)).trace := Matrix.trace_mul_comm _ _
        _ = (((tensorOp B α)ᴴ * tensorOp B α) * P).trace := by rw [Matrix.mul_assoc]
        _ = P.trace := by rw [tensorOp_unitary_left, Matrix.one_mul]
        _ = (qmdsK n q d : ℂ) := hP.trace_eq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    -- Count {α : BasisIdx n q | opSupp α = S} = (q * q - 1) ^ S.card
    have hcard : (Finset.univ.filter (fun α : BasisIdx n q => opSupp α = S)).card = (q * q - 1) ^ S.card := by
      let eIdx : ({i : Fin n // i ∈ S} → {a : Fin (q * q) // a.1 ≠ 0}) ≃
          {α : BasisIdx n q // opSupp α = S} :=
        { toFun := fun f => ⟨fun i => if h : i ∈ S then (f ⟨i, h⟩).1 else ⟨0, by nlinarith [B.hq]⟩, by
            ext i; simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ S
            · simp [hi, (f ⟨i, hi⟩).2]
            · simp [hi]⟩
          invFun := fun α i => ⟨α.1 i.1, by
            have : i.1 ∈ opSupp α.1 := α.2.symm ▸ i.2
            exact (Finset.mem_filter.mp this).2⟩
          left_inv := fun f => by ext i; simp [i.2]
          right_inv := fun α => by
            ext i; by_cases hi : i ∈ S
            · simp [hi]
            · simp only [hi, ↓reduceDIte]
              have h0 : (α.1 i).1 = 0 := by
                by_contra hne
                exact hi (α.2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
              exact h0.symm }
      have h1' := Fintype.card_congr eIdx
      have hnz : Fintype.card {a : Fin (q * q) // a.1 ≠ 0} = q * q - 1 := by
        rw [Fintype.card_subtype]
        have hf : (Finset.univ.filter (fun a : Fin (q * q) => a.1 ≠ 0)) =
            Finset.univ.erase ⟨0, by nlinarith [B.hq]⟩ := by
          ext a; simp [Fin.ext_iff]
        rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp only [Fintype.card_pi, hnz, Finset.prod_const, Finset.card_univ, Fintype.card_coe] at h1'
      rw [Fintype.card_subtype] at h1'
      exact h1'.symm
    rw [hcard]; push_cast; ring
  exact ⟨h1, h2, h3⟩

/-- `exactErrorOp B ∅ P = P`. -/
lemma exactErrorOp_empty {n q : ℕ} (B : UnitaryErrorBasis q) (P : Op n q) :
    exactErrorOp B ∅ P = P := by
  simp only [exactErrorOp]
  let α0 : BasisIdx n q := fun _ => ⟨0, by nlinarith [B.hq]⟩
  have hfilt : Finset.univ.filter (fun α : BasisIdx n q => opSupp α = ∅) = {α0} := by
    ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, opSupp,
      Finset.filter_eq_empty_iff]
    constructor
    · intro h; ext i; exact by_contra fun hne => h True.intro hne
    · rintro rfl i _; simp [α0]
  rw [hfilt, Finset.sum_singleton, tensorOp_zero]; simp

lemma P_mul_exactErrorOp_eq_zero {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) {S : Finset (Fin n)} (hS : S.card ≤ d - 1) (hne : S ≠ ∅) :
    P * exactErrorOp B S P = 0 := by
  have h := exactErrorOp_mul_eq_zero hP (S₁ := ∅) (S₂ := S) (by simpa using hS) hne.symm
  rwa [exactErrorOp_empty] at h

lemma exactErrorOp_mul_P_eq_zero {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) {S : Finset (Fin n)} (hS : S.card ≤ d - 1) (hne : S ≠ ∅) :
    exactErrorOp B S P * P = 0 := by
  have h := exactErrorOp_mul_eq_zero hP (S₁ := S) (S₂ := ∅) (by simpa using hS) hne
  rwa [exactErrorOp_empty] at h

/-- **Universal QMDS Lifted-Projector Overlap Trace Formula**:
For ANY `((n, K, d))_q` QMDS code and ANY two subsets `Z₁, Z₂ ⊆ Fin n` with
`d - 1 ≤ (Z₁ ∪ Z₂).card`,
`Tr(Π_{Z₁} * Π_{Z₂}) = (K^2 * Q^{|Z₁| + |Z₂|}) / q^n`. -/
theorem trace_liftedReduced_mul_of_union_ge {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) (Z₁ Z₂ : Finset (Fin n))
    (hU : d - 1 ≤ (Z₁ ∪ Z₂).card) :
    (liftedReduced Z₁ P * liftedReduced Z₂ P).trace =
      ((qmdsK n q d : ℂ) ^ 2 * ((q * q : ℂ) ^ (Z₁.card + Z₂.card))) / (q : ℂ) ^ n := by
  have hq0 : (q : ℂ) ≠ 0 := by have := B.hq; exact_mod_cast (by omega : q ≠ 0)
  -- Express Π_{Z₁} * Π_{Z₂} trace directly via partialTrace over Z₁ ∪ Z₂ and qmds_flat_marginal!
  set U := Z₁ ∪ Z₂
  have hUc_le : Uᶜ.card ≤ qmdsMc n d := by
    rw [Finset.card_compl, Fintype.card_fin]; dsimp [qmdsMc]; have := hP.hd; omega
  have hflat := qmds_flat_marginal hP Uᶜ hUc_le
  have htr_cc : (partialTrace U P * partialTrace U P).trace =
      (partialTrace Uᶜᶜ P * partialTrace Uᶜᶜ P).trace := by
    have hEq : ∀ V₁ V₂ : Finset (Fin n), V₁ = V₂ →
        (partialTrace V₁ P * partialTrace V₁ P).trace =
        (partialTrace V₂ P * partialTrace V₂ P).trace := by rintro V _ rfl; rfl
    exact hEq U Uᶜᶜ (compl_compl U).symm
  -- Compute Tr(Π_{Z₁} * Π_{Z₂}) directly:
  -- Tr((q^{|Z₁|} Tr_{Z₁} P ⊗ I_{Z₁})(q^{|Z₂|} Tr_{Z₂} P ⊗ I_{Z₂}))
  -- = q^{|Z₁| + |Z₂| + |Z₁ ∩ Z₂|} * Tr((partialTrace U P) * (partialTrace U P))!
  have htr_eq : (liftedReduced Z₁ P * liftedReduced Z₂ P).trace =
      (q : ℂ) ^ (Z₁.card + Z₂.card + (Z₁ ∩ Z₂).card) * (partialTrace U P * partialTrace U P).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, liftedReduced, liftOp, partialTrace,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    -- Factor out q^{|Z₁|} * q^{|Z₂|}
    have hpull : ∑ x : QConfig n q, ∑ y : QConfig n q,
        ((q : ℂ) ^ Z₁.card * ((if ∀ i : {i // i ∈ Z₁}, x i.1 = y i.1 then 1 else 0) *
          ∑ z₁ : SubConfig Z₁ q, P (glueConfig Z₁ z₁ (fun i => x i.1)) (glueConfig Z₁ z₁ (fun i => y i.1)))) *
        ((q : ℂ) ^ Z₂.card * ((if ∀ i : {i // i ∈ Z₂}, y i.1 = x i.1 then 1 else 0) *
          ∑ z₂ : SubConfig Z₂ q, P (glueConfig Z₂ z₂ (fun i => y i.1)) (glueConfig Z₂ z₂ (fun i => x i.1)))) =
        (q : ℂ) ^ (Z₁.card + Z₂.card) *
        ∑ x : QConfig n q, ∑ y : QConfig n q,
          (if ∀ i : {i // i ∈ U}, x i.1 = y i.1 then (1 : ℂ) else 0) *
          ((∑ z₁ : SubConfig Z₁ q, P (glueConfig Z₁ z₁ (fun i => x i.1)) (glueConfig Z₁ z₁ (fun i => y i.1))) *
           (∑ z₂ : SubConfig Z₂ q, P (glueConfig Z₂ z₂ (fun i => y i.1)) (glueConfig Z₂ z₂ (fun i => x i.1)))) := by
      rw [pow_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxyU : ∀ i : {i // i ∈ U}, x i.1 = y i.1
      · have h1 : ∀ i : {i // i ∈ Z₁}, x i.1 = y i.1 := fun i => hxyU ⟨i.1, Finset.mem_union_left Z₂ i.2⟩
        have h2 : ∀ i : {i // i ∈ Z₂}, y i.1 = x i.1 := fun i => (hxyU ⟨i.1, Finset.mem_union_right Z₁ i.2⟩).symm
        rw [if_pos hxyU, if_pos h1, if_pos h2]; ring
      · rw [if_neg hxyU]
        by_cases h1 : ∀ i : {i // i ∈ Z₁}, x i.1 = y i.1
        · have h2 : ¬ ∀ i : {i // i ∈ Z₂}, y i.1 = x i.1 := by
            intro h2; apply hxyU; intro i
            rcases Finset.mem_union.mp i.2 with hi1 | hi2
            · exact h1 ⟨i.1, hi1⟩
            · exact (h2 ⟨i.1, hi2⟩).symm
          rw [if_neg h2]; ring
        · rw [if_neg h1]; ring
    rw [hpull]
    conv_rhs => rw [pow_add, mul_assoc]
    refine congr_arg ((q : ℂ) ^ (Z₁.card + Z₂.card) * ·) ?_
    -- Split x, y into (u ∈ U, xC ∈ Uᶜ) and (v ∈ U, yC ∈ Uᶜ); indicator forces v = u!
    -- Then split u ∈ U into (uI ∈ Z₁ ∩ Z₂, u12 ∈ Z₁ \ Z₂, u21 ∈ Z₂ \ Z₁):
    -- summing over u12 merges with z₂ (giving zU₂ ∈ U), summing over u21 merges with z₁ (giving zU₁ ∈ U),
    -- and uI is completely free (giving factor q^{|Z₁ ∩ Z₂|})!
    let eU : (SubConfig U q × SubConfig Uᶜ q) ≃ QConfig n q :=
      { toFun := fun p => glueConfig U p.1 p.2
        invFun := fun x => (fun i => x i.1, fun i => x i.1)
        left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by simp [glueConfig, i.2])
          (funext fun i => by simp [glueConfig, Finset.mem_compl.mp i.2])
        right_inv := fun x => funext fun i => by by_cases hi : i ∈ U <;> simp [glueConfig, hi] }
    rw [← Equiv.sum_comp eU, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp eU, Fintype.sum_prod_type]
    -- Collapse v = u!
    have hcol : ∀ (u : SubConfig U q) (xC : SubConfig Uᶜ q),
        ∑ v : SubConfig U q, ∑ yC : SubConfig Uᶜ q,
          (if ∀ i : {i // i ∈ U}, eU (u, xC) i.1 = eU (v, yC) i.1 then (1 : ℂ) else 0) *
          ((∑ z₁ : SubConfig Z₁ q, P (glueConfig Z₁ z₁ (fun i => eU (u, xC) i.1))
              (glueConfig Z₁ z₁ (fun i => eU (v, yC) i.1))) *
           (∑ z₂ : SubConfig Z₂ q, P (glueConfig Z₂ z₂ (fun i => eU (v, yC) i.1))
              (glueConfig Z₂ z₂ (fun i => eU (u, xC) i.1)))) =
        ∑ yC : SubConfig Uᶜ q,
          (∑ z₁ : SubConfig Z₁ q, P (glueConfig Z₁ z₁ (fun i => eU (u, xC) i.1))
              (glueConfig Z₁ z₁ (fun i => eU (u, yC) i.1))) *
          (∑ z₂ : SubConfig Z₂ q, P (glueConfig Z₂ z₂ (fun i => eU (u, yC) i.1))
              (glueConfig Z₂ z₂ (fun i => eU (u, xC) i.1))) := by
      intro u xC
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun yC _ => ?_
        have h1 : ∀ i : {i // i ∈ U}, eU (u, xC) i.1 = eU (u, yC) i.1 := fun i => by
          simp [eU, glueConfig, i.2]
        rw [if_pos h1, one_mul]
      · intro v _ hv
        refine Finset.sum_eq_zero fun yC _ => ?_
        have hnot : ¬ ∀ i : {i // i ∈ U}, eU (u, xC) i.1 = eU (v, yC) i.1 := by
          intro h; apply hv; funext i; have := h i; simp [eU, glueConfig, i.2] at this; exact this.symm
        rw [if_neg hnot, zero_mul]
      · intro h; exact absurd (Finset.mem_univ u) h
    simp_rw [hcol]
    -- Swap u inside xC, yC!
    rw [Finset.sum_comm]
    trans ∑ xC : SubConfig Uᶜ q, ∑ yC : SubConfig Uᶜ q, ∑ u : SubConfig U q,
        (∑ z₁ : SubConfig Z₁ q, P (glueConfig Z₁ z₁ (fun i => eU (u, xC) i.1))
            (glueConfig Z₁ z₁ (fun i => eU (u, yC) i.1))) *
        (∑ z₂ : SubConfig Z₂ q, P (glueConfig Z₂ z₂ (fun i => eU (u, yC) i.1))
            (glueConfig Z₂ z₂ (fun i => eU (u, xC) i.1)))
    · refine Finset.sum_congr rfl fun xC _ => Finset.sum_comm
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xC _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun yC _ => ?_
      -- Split u : SubConfig U q into (uI : SubConfig (Z₁ ∩ Z₂) q, u1 : SubConfig (Z₁ \ Z₂) q, u2 : SubConfig (Z₂ \ Z₁) q)
      let eSplit : (SubConfig (Z₁ ∩ Z₂) q × SubConfig (Z₁ \ Z₂) q × SubConfig (Z₂ \ Z₁) q) ≃ SubConfig U q :=
        { toFun := fun ⟨uI, u1, u2⟩ i =>
            if h1 : i.1 ∈ Z₁ then
              if h2 : i.1 ∈ Z₂ then uI ⟨i.1, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
              else u1 ⟨i.1, Finset.mem_sdiff.mpr ⟨h1, h2⟩⟩
            else u2 ⟨i.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp i.2).resolve_left h1, h1⟩⟩
          invFun := fun u =>
            (fun i => u ⟨i.1, Finset.mem_union_left Z₂ (Finset.mem_inter.mp i.2).1⟩,
             fun i => u ⟨i.1, Finset.mem_union_left Z₂ (Finset.mem_sdiff.mp i.2).1⟩,
             fun i => u ⟨i.1, Finset.mem_union_right Z₁ (Finset.mem_sdiff.mp i.2).1⟩)
          left_inv := fun ⟨uI, u1, u2⟩ => Prod.ext
            (funext fun i => by simp [(Finset.mem_inter.mp i.2).1, (Finset.mem_inter.mp i.2).2])
            (Prod.ext
              (funext fun i => by simp [(Finset.mem_sdiff.mp i.2).1, (Finset.mem_sdiff.mp i.2).2])
              (funext fun i => by simp [(Finset.mem_sdiff.mp i.2).2]))
          right_inv := fun u => funext fun i => by
            by_cases h1 : i.1 ∈ Z₁
            · by_cases h2 : i.1 ∈ Z₂ <;> simp [h1, h2]
            · simp [h1] }
      -- Note: the first factor depends ONLY on u2 (not on uI or u1!), and the second depends ONLY on u1!
      let eU1 : (SubConfig (Z₂ \ Z₁) q × SubConfig Z₁ q) ≃ SubConfig U q :=
        { toFun := fun ⟨u2, z₁⟩ i =>
            if h1 : i.1 ∈ Z₁ then z₁ ⟨i.1, h1⟩
            else u2 ⟨i.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp i.2).resolve_left h1, h1⟩⟩
          invFun := fun z =>
            (fun i => z ⟨i.1, Finset.mem_union_right Z₁ (Finset.mem_sdiff.mp i.2).1⟩,
             fun i => z ⟨i.1, Finset.mem_union_left Z₂ i.2⟩)
          left_inv := fun ⟨u2, z₁⟩ => Prod.ext
            (funext fun i => by simp [(Finset.mem_sdiff.mp i.2).2])
            (funext fun i => by simp [i.2])
          right_inv := fun z => funext fun i => by by_cases h1 : i.1 ∈ Z₁ <;> simp [h1] }
      let eU2 : (SubConfig (Z₁ \ Z₂) q × SubConfig Z₂ q) ≃ SubConfig U q :=
        { toFun := fun ⟨u1, z₂⟩ i =>
            if h2 : i.1 ∈ Z₂ then z₂ ⟨i.1, h2⟩
            else u1 ⟨i.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp i.2).resolve_right h2, h2⟩⟩
          invFun := fun z =>
            (fun i => z ⟨i.1, Finset.mem_union_left Z₂ (Finset.mem_sdiff.mp i.2).1⟩,
             fun i => z ⟨i.1, Finset.mem_union_right Z₁ i.2⟩)
          left_inv := fun ⟨u1, z₂⟩ => Prod.ext
            (funext fun i => by simp [(Finset.mem_sdiff.mp i.2).2])
            (funext fun i => by simp [i.2])
          right_inv := fun z => funext fun i => by by_cases h2 : i.1 ∈ Z₂ <;> simp [h2] }
      rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hterm_indep : ∀ (uI : SubConfig (Z₁ ∩ Z₂) q) (u1 : SubConfig (Z₁ \ Z₂) q) (u2 : SubConfig (Z₂ \ Z₁) q),
          (∑ z₁ : SubConfig Z₁ q,
              P (glueConfig Z₁ z₁ (fun i => eU (eSplit (uI, u1, u2), xC) i.1))
                (glueConfig Z₁ z₁ (fun i => eU (eSplit (uI, u1, u2), yC) i.1))) *
          (∑ z₂ : SubConfig Z₂ q,
              P (glueConfig Z₂ z₂ (fun i => eU (eSplit (uI, u1, u2), yC) i.1))
                (glueConfig Z₂ z₂ (fun i => eU (eSplit (uI, u1, u2), xC) i.1))) =
          (∑ z₁ : SubConfig Z₁ q, P (glueConfig U (eU1 (u2, z₁)) xC) (glueConfig U (eU1 (u2, z₁)) yC)) *
          (∑ z₂ : SubConfig Z₂ q, P (glueConfig U (eU2 (u1, z₂)) yC) (glueConfig U (eU2 (u1, z₂)) xC)) := by
        intro uI u1 u2
        congr 1
        · refine Finset.sum_congr rfl fun z₁ _ => ?_
          have hg : ∀ wC : SubConfig Uᶜ q,
              glueConfig Z₁ z₁ (fun i => eU (eSplit (uI, u1, u2), wC) i.1) = glueConfig U (eU1 (u2, z₁)) wC := by
            intro wC; funext i
            by_cases h1 : i ∈ Z₁
            · have hiU : i ∈ U := Finset.mem_union_left Z₂ h1
              simp [glueConfig, h1, hiU, eU1]
            · by_cases h2 : i ∈ Z₂
              · have hiU : i ∈ U := Finset.mem_union_right Z₁ h2
                simp [glueConfig, h1, hiU, eU, eSplit, eU1]
              · have hni : i ∉ U := fun h => (Finset.mem_union.mp h).elim h1 h2
                simp [glueConfig, h1, hni, eU]
          rw [hg xC, hg yC]
        · refine Finset.sum_congr rfl fun z₂ _ => ?_
          have hg : ∀ wC : SubConfig Uᶜ q,
              glueConfig Z₂ z₂ (fun i => eU (eSplit (uI, u1, u2), wC) i.1) = glueConfig U (eU2 (u1, z₂)) wC := by
            intro wC; funext i
            by_cases h2 : i ∈ Z₂
            · have hiU : i ∈ U := Finset.mem_union_right Z₁ h2
              simp [glueConfig, h2, hiU, eU2]
            · by_cases h1 : i ∈ Z₁
              · have hiU : i ∈ U := Finset.mem_union_left Z₂ h1
                simp [glueConfig, h2, h1, hiU, eU, eSplit, eU2]
              · have hni : i ∉ U := fun h => (Finset.mem_union.mp h).elim h1 h2
                simp [glueConfig, h2, hni, eU]
          rw [hg yC, hg xC]
      simp_rw [hterm_indep]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      congr 1
      -- Factor ∑ u1, ∑ u2, f u2 * g u1 = (∑ u2, f u2) * (∑ u1, g u1)
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      · rw [← Equiv.sum_comp eU1 (fun z => P (glueConfig U z xC) (glueConfig U z yC)), Fintype.sum_prod_type]
      · rw [← Equiv.sum_comp eU2 (fun z => P (glueConfig U z yC) (glueConfig U z xC)), Fintype.sum_prod_type]
  rw [htr_eq, htr_cc, hflat, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have hcard : Fintype.card (SubConfig Uᶜᶜᶜ q) = q ^ Uᶜ.card := by
    simp [SubConfig, Fintype.card_pi, Finset.card_compl, Fintype.card_fin]
  rw [hcard, Nat.cast_pow]
  have hUI : U.card + (Z₁ ∩ Z₂).card = Z₁.card + Z₂.card := Finset.card_union_add_card_inter Z₁ Z₂
  have hUc : Uᶜ.card + U.card = n := by
    rw [Finset.card_compl, Fintype.card_fin]
    have : U.card ≤ n := by simpa using Finset.card_le_univ U
    omega
  have hexp : Z₁.card + Z₂.card + (Z₁ ∩ Z₂).card + U.card = 2 * (Z₁.card + Z₂.card) := by omega
  have hqU : (q : ℂ) ^ Uᶜ.card * (q : ℂ) ^ U.card = (q : ℂ) ^ n := by rw [← pow_add, hUc]
  have hQpow : ((q * q : ℂ) ^ (Z₁.card + Z₂.card)) = (q : ℂ) ^ (2 * (Z₁.card + Z₂.card)) := by
    rw [show (q * q : ℂ) = (q : ℂ) ^ 2 by ring, ← pow_mul]
  rw [hQpow]
  have hmul : (q : ℂ) ^ (Z₁.card + Z₂.card + (Z₁ ∩ Z₂).card) * (q : ℂ) ^ U.card =
      (q : ℂ) ^ (2 * (Z₁.card + Z₂.card)) := by rw [← pow_add, hexp]
  field_simp [pow_ne_zero _ hq0]
  calc (q : ℂ) ^ (Z₁.card + Z₂.card + (Z₁ ∩ Z₂).card) * (qmdsK n q d : ℂ) ^ 2 * (q : ℂ) ^ n
      = (qmdsK n q d : ℂ) ^ 2 * ((q : ℂ) ^ (Z₁.card + Z₂.card + (Z₁ ∩ Z₂).card) * (q : ℂ) ^ U.card) *
          (q : ℂ) ^ Uᶜ.card := by rw [← hqU]; ring
    _ = (qmdsK n q d : ℂ) ^ 2 * (q : ℂ) ^ (2 * (Z₁.card + Z₂.card)) * (q : ℂ) ^ Uᶜ.card := by rw [hmul]
    _ = (qmdsK n q d : ℂ) ^ 2 * (q : ℂ) ^ Uᶜ.card * (q : ℂ) ^ (2 * (Z₁.card + Z₂.card)) := by ring

/-! ### Part 3: Theorem 1(a) — Quantum Perfect Matching (`d = 4`) & POVM Steiner System (`d ≥ 5`) -/

/-- **Theorem 1(a) (part 1 — `d = 4` Quantum Perfect Matching on `K_{Q + 2}`, Eq. (9))**:
For any `((Q + 2, q^{Q - 4}, 4))_q` QMDS code (`q ≥ 2, Q = q^2`), on
`P_rem := 1 - P - ∑_i E_{i}(P)` (trace `(Q + 1)(Q - 1)^2 K`):
1. Each `E_{i, j}` (`i ≠ j`) is a Hermitian orthogonal projector of trace `(Q - 1)^2 K`.
2. For fixed `i` and distinct `j ≠ k` (`j, k ≠ i`), `E_{i, j} * E_{i, k} = 0`.
3. For every `i`, `∑_{j ≠ i} E_{i, j} = P_rem` (Eq. (9)).
4. For disjoint pairs `{i, j} ∩ {k, l} = ∅`, `Tr(E_{i, j} * E_{k, l}) = (Q - 1) K`. -/
theorem d4_boundary_qpm {q : ℕ} {B : UnitaryErrorBasis q} {P : Op (q * q + 2) q}
    (hP : IsQMDSCode (q * q + 2) q 4 B P) :
    let Q := q * q
    let K := qmdsK (Q + 2) q 4
    let Prem : Op (q * q + 2) q := 1 - P - ∑ i : Fin (q * q + 2), exactErrorOp B {i} P
    Premᴴ = Prem ∧ Prem * Prem = Prem ∧
    Prem.trace = (((Q + 1) * (Q - 1) ^ 2 * K : ℕ) : ℂ) ∧
    (∀ i j : Fin (q * q + 2), i ≠ j →
      (exactErrorOp B {i, j} P)ᴴ = exactErrorOp B {i, j} P ∧
      exactErrorOp B {i, j} P * exactErrorOp B {i, j} P = exactErrorOp B {i, j} P ∧
      (exactErrorOp B {i, j} P).trace = (((Q - 1) ^ 2 * K : ℕ) : ℂ)) ∧
    (∀ i j k : Fin (q * q + 2), j ≠ i → k ≠ i → j ≠ k →
      exactErrorOp B {i, j} P * exactErrorOp B {i, k} P = 0) ∧
    (∀ i : Fin (q * q + 2), ∑ j ∈ Finset.univ.erase i, exactErrorOp B {i, j} P = Prem) ∧
    (∀ i j k l : Fin (q * q + 2), i ≠ j → k ≠ l → Disjoint ({i, j} : Finset (Fin (q * q + 2))) {k, l} →
      (exactErrorOp B {i, j} P * exactErrorOp B {k, l} P).trace = (((Q - 1) * K : ℕ) : ℂ)) := by
  intro Q K Prem
  have hQ4 : 4 ≤ Q := by have := B.hq; dsimp [Q]; nlinarith
  have hq0 : (q : ℂ) ≠ 0 := by have := B.hq; exact_mod_cast (by omega : q ≠ 0)
  have hqn : (q : ℂ) ^ (Q + 2) = (Q : ℂ) ^ 3 * (K : ℂ) := by
    simp only [K, qmdsK, Q]
    have hexp : q * q + 2 = 6 + (q * q + 2 + 2 - 2 * 4) := by omega
    conv_lhs => rw [hexp, pow_add]
    push_cast; ring
  -- Layer projectors and orthogonality
  have hG : ∀ i : Fin (q * q + 2),
      (exactErrorOp B {i} P)ᴴ = exactErrorOp B {i} P ∧
      exactErrorOp B {i} P * exactErrorOp B {i} P = exactErrorOp B {i} P ∧
      (exactErrorOp B {i} P).trace = (((Q - 1) * K : ℕ) : ℂ) := fun i => by
    have h := exactErrorOp_proj hP (S := {i}) (by simp)
    simpa [K, Q, mul_comm] using h
  have hE : ∀ i j : Fin (q * q + 2), i ≠ j →
      (exactErrorOp B {i, j} P)ᴴ = exactErrorOp B {i, j} P ∧
      exactErrorOp B {i, j} P * exactErrorOp B {i, j} P = exactErrorOp B {i, j} P ∧
      (exactErrorOp B {i, j} P).trace = (((Q - 1) ^ 2 * K : ℕ) : ℂ) := fun i j hij => by
    have hcard : ({i, j} : Finset (Fin (q * q + 2))).card = 2 := Finset.card_pair hij
    have h := exactErrorOp_proj hP (S := {i, j}) (by omega)
    rw [hcard] at h
    simpa [K, Q, mul_comm] using h
  have hPG : ∀ i, P * exactErrorOp B {i} P = 0 := fun i => by
    have h0 := exactErrorOp_mul_eq_zero hP (S₁ := ∅) (S₂ := {i}) (by simp) (by simp)
    rwa [exactErrorOp_empty] at h0
  have hGP : ∀ i, exactErrorOp B {i} P * P = 0 := fun i => by
    have := congr_arg Matrix.conjTranspose (hPG i)
    simpa [Matrix.conjTranspose_mul, hP.herm, (hG i).1] using this
  have hGG : ∀ i j, i ≠ j → exactErrorOp B {i} P * exactErrorOp B {j} P = 0 := fun i j hij => by
    have hU : (({i} : Finset (Fin (q * q + 2))) ∪ {j}).card ≤ 3 := by
      exact (Finset.card_union_le _ _).trans (by simp)
    exact exactErrorOp_mul_eq_zero hP hU (by intro h; exact hij (Finset.singleton_injective h))
  -- S0 := P + ∑ G_i is a Hermitian projector of trace (1 + (Q + 2)(Q - 1)) K
  set S0 : Op (q * q + 2) q := P + ∑ i : Fin (q * q + 2), exactErrorOp B {i} P
  have hPrem_eq : Prem = 1 - S0 := by simp [Prem, S0, sub_sub]
  have hS0H : S0ᴴ = S0 := by
    simp only [S0, Matrix.conjTranspose_add, hP.herm, Matrix.conjTranspose_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => (hG i).1
  have hS0I : S0 * S0 = S0 := by
    simp only [S0, Matrix.add_mul, Matrix.mul_add, hP.idem]
    rw [Finset.mul_sum, Finset.sum_mul]
    have h1 : ∑ i : Fin (q * q + 2), P * exactErrorOp B {i} P = 0 := Finset.sum_eq_zero fun i _ => hPG i
    have h2 : ∑ i : Fin (q * q + 2), exactErrorOp B {i} P * P = 0 := Finset.sum_eq_zero fun i _ => hGP i
    have h3 : (∑ i : Fin (q * q + 2), exactErrorOp B {i} P) * (∑ j : Fin (q * q + 2), exactErrorOp B {j} P) =
        ∑ i : Fin (q * q + 2), exactErrorOp B {i} P := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact (hG i).2.1
      · intro j _ hji; exact hGG i j hji.symm
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1, h2, h3, add_zero, zero_add]
  have hPremH : Premᴴ = Prem := by rw [hPrem_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS0H]
  have hPremI : Prem * Prem = Prem := by rw [hPrem_eq]; exact one_sub_idem hS0I
  have hPremTr : Prem.trace = (((Q + 1) * (Q - 1) ^ 2 * K : ℕ) : ℂ) := by
    rw [hPrem_eq, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_add, Matrix.trace_sum, hP.trace_eq]
    have hcard1 : Fintype.card (QConfig (q * q + 2) q) = q ^ (Q + 2) := by simp [QConfig, Q]
    rw [hcard1, Nat.cast_pow, hqn]
    have hsumG : ∑ i : Fin (q * q + 2), (exactErrorOp B {i} P).trace =
        ((Q + 2 : ℕ) : ℂ) * (((Q - 1) * K : ℕ) : ℂ) := by
      rw [Finset.sum_congr rfl fun i _ => (hG i).2.2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsumG]
    have hK_eq : ((q ^ (Q + 2 + 2 - 2 * 4) : ℕ) : ℂ) = (K : ℂ) := rfl
    rw [hK_eq]
    have hsubQ : ((Q - 1 : ℕ) : ℂ) = (Q : ℂ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [hsubQ]; ring
  -- Orthogonality of E_{i,j} and E_{i,k} (j ≠ k)
  have hE_orth : ∀ i j k : Fin (q * q + 2), j ≠ i → k ≠ i → j ≠ k →
      exactErrorOp B {i, j} P * exactErrorOp B {i, k} P = 0 := by
    intro i j k hji hki hjk
    have hU : (({i, j} : Finset (Fin (q * q + 2))) ∪ {i, k}).card ≤ 3 := by
      have : ({i, j} : Finset (Fin (q * q + 2))) ∪ {i, k} = {i, j, k} := by ext x; simp
      rw [this]; exact Finset.card_le_three
    have hne : ({i, j} : Finset (Fin (q * q + 2))) ≠ {i, k} := by
      intro heq
      have : j ∈ ({i, k} : Finset (Fin (q * q + 2))) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      simp [hji, hjk] at this
    exact exactErrorOp_mul_eq_zero hP hU hne
  -- Sum ∑_{j ≠ i} E_{i, j} = Prem via proj_eq_of_le_of_trace_eq!
  have hsum_E : ∀ i : Fin (q * q + 2), ∑ j ∈ Finset.univ.erase i, exactErrorOp B {i, j} P = Prem := by
    intro i
    set A : Op (q * q + 2) q := ∑ j ∈ Finset.univ.erase i, exactErrorOp B {i, j} P
    have hAH : Aᴴ = A := by
      simp only [A, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun j hj => (hE i j (Finset.ne_of_mem_erase hj).symm).1
    have hAI : A * A = A := by
      simp only [A, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · exact (hE i j (Finset.ne_of_mem_erase hj).symm).2.1
      · intro k hk hkj
        exact hE_orth i j k (Finset.ne_of_mem_erase hj) (Finset.ne_of_mem_erase hk) hkj.symm
      · intro h; exact absurd hj h
    have hAS0 : A * S0 = 0 := by
      simp only [A, S0, Matrix.mul_add, Finset.sum_mul]
      have h1 : ∑ j ∈ Finset.univ.erase i, exactErrorOp B {i, j} P * P = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have h0 := exactErrorOp_mul_eq_zero hP (S₁ := {i, j}) (S₂ := ∅)
          (by simp [Finset.card_pair (Finset.ne_of_mem_erase hj).symm]) (by simp)
        rwa [exactErrorOp_empty] at h0
      have h2 : ∑ j ∈ Finset.univ.erase i,
          exactErrorOp B {i, j} P * ∑ k : Fin (q * q + 2), exactErrorOp B {k} P = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hU : (({i, j} : Finset (Fin (q * q + 2))) ∪ {k}).card ≤ 3 :=
          (Finset.card_union_le _ _).trans (by rw [Finset.card_pair (Finset.ne_of_mem_erase hj).symm]; simp)
        have hne : ({i, j} : Finset (Fin (q * q + 2))) ≠ {k} := by
          intro heq
          have := congr_arg Finset.card heq
          rw [Finset.card_pair (Finset.ne_of_mem_erase hj).symm, Finset.card_singleton] at this
          omega
        exact exactErrorOp_mul_eq_zero hP hU hne
      rw [Finset.sum_add_distrib, h1, h2, add_zero]
    have hAPrem : A * Prem = A := by rw [hPrem_eq, Matrix.mul_sub, Matrix.mul_one, hAS0, sub_zero]
    have hAtr : A.trace = Prem.trace := by
      rw [hPremTr]
      simp only [A, Matrix.trace_sum]
      rw [Finset.sum_congr rfl fun j hj => (hE i j (Finset.ne_of_mem_erase hj).symm).2.2,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp only [Q]; push_cast; ring
    exact proj_eq_of_le_of_trace_eq hAH hAI hPremH hPremI hAPrem hAtr
  -- Disjoint overlap Tr(E_{i, j} * E_{k, l}) = (Q - 1) K!
  have hdisj_tr : ∀ i j k l : Fin (q * q + 2), i ≠ j → k ≠ l →
      Disjoint ({i, j} : Finset (Fin (q * q + 2))) {k, l} →
      (exactErrorOp B {i, j} P * exactErrorOp B {k, l} P).trace = (((Q - 1) * K : ℕ) : ℂ) := by
    intro i j k l hij hkl hdisj
    set Z₁ : Finset (Fin (q * q + 2)) := {i, j}
    set Z₂ : Finset (Fin (q * q + 2)) := {k, l}
    have hZ₁ : Z₁.card = 2 := Finset.card_pair hij
    have hZ₂ : Z₂.card = 2 := Finset.card_pair hkl
    have hU : 3 ≤ (Z₁ ∪ Z₂).card := by rw [Finset.card_union_of_disjoint hdisj, hZ₁, hZ₂]; omega
    have hPitr := trace_liftedReduced_mul_of_union_ge hP Z₁ Z₂ hU
    rw [hZ₁, hZ₂, hqn] at hPitr
    have hPi_val : (liftedReduced Z₁ P * liftedReduced Z₂ P).trace = (Q : ℂ) * (K : ℂ) := by
      have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (qmdsK_pos (n := Q + 2) (d := 4) B.hq)
      have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
      rw [hPitr]; field_simp [hK0, hQ0]; dsimp only [K, Q]; push_cast; ring
    -- Expand Π_{Z₁} = P + G_i + G_j + E_{i,j} and Π_{Z₂} = P + G_k + G_l + E_{k,l}!
    have hexp1 : liftedReduced Z₁ P = P + exactErrorOp B {i} P + exactErrorOp B {j} P + exactErrorOp B Z₁ P := by
      rw [liftedReduced_eq_sum_exactErrorOp B Z₁ P]
      have hpow : Z₁.powerset = {∅, {i}, {j}, {i, j}} := by
        ext S; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton, Z₁]
        constructor
        · intro hS
          by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
          · right; right; right; ext x; exact ⟨fun hx => hS hx, fun hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption⟩
          · right; left; ext x; exact ⟨fun hx => by
              have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl
              · exact Finset.mem_singleton_self _
              · exact absurd hx hj,
              fun hx => by rw [Finset.mem_singleton.mp hx]; exact hi⟩
          · right; right; left; ext x; exact ⟨fun hx => by
              have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl
              · exact absurd hx hi
              · exact Finset.mem_singleton_self _,
              fun hx => by rw [Finset.mem_singleton.mp hx]; exact hj⟩
          · left; ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
            have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> contradiction
        · rintro (rfl | rfl | rfl | rfl) <;> intro x hx <;> simp_all
      rw [hpow]
      have hne1 : (∅ : Finset (Fin (q * q + 2))) ∉ ({{i}, {j}, {i, j}} : Finset (Finset (Fin (q * q + 2)))) := by
        simp [Finset.ne_empty_of_mem, (Finset.insert_ne_empty _ _).symm]
      have hne2 : ({i} : Finset (Fin (q * q + 2))) ∉ ({{j}, {i, j}} : Finset (Finset (Fin (q * q + 2)))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hij (Finset.singleton_injective h), fun h => by
          have := congr_arg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hij] at this; omega⟩
      have hne3 : ({j} : Finset (Fin (q * q + 2))) ∉ ({{i, j}} : Finset (Finset (Fin (q * q + 2)))) := by
        simp only [Finset.mem_singleton]
        intro h; have := congr_arg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hij] at this; omega
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_singleton,
        exactErrorOp_empty]
      dsimp only [Z₁]; abel
    have hexp2 : liftedReduced Z₂ P = P + exactErrorOp B {k} P + exactErrorOp B {l} P + exactErrorOp B Z₂ P := by
      rw [liftedReduced_eq_sum_exactErrorOp B Z₂ P]
      have hpow : Z₂.powerset = {∅, {k}, {l}, {k, l}} := by
        ext S; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton, Z₂]
        constructor
        · intro hS
          by_cases hk : k ∈ S <;> by_cases hl : l ∈ S
          · right; right; right; ext x; exact ⟨fun hx => hS hx, fun hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption⟩
          · right; left; ext x; exact ⟨fun hx => by
              have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl
              · exact Finset.mem_singleton_self _
              · exact absurd hx hl,
              fun hx => by rw [Finset.mem_singleton.mp hx]; exact hk⟩
          · right; right; left; ext x; exact ⟨fun hx => by
              have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl
              · exact absurd hx hk
              · exact Finset.mem_singleton_self _,
              fun hx => by rw [Finset.mem_singleton.mp hx]; exact hl⟩
          · left; ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
            have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> contradiction
        · rintro (rfl | rfl | rfl | rfl) <;> intro x hx <;> simp_all
      rw [hpow]
      have hne1 : (∅ : Finset (Fin (q * q + 2))) ∉ ({{k}, {l}, {k, l}} : Finset (Finset (Fin (q * q + 2)))) := by
        simp [Finset.ne_empty_of_mem, (Finset.insert_ne_empty _ _).symm]
      have hne2 : ({k} : Finset (Fin (q * q + 2))) ∉ ({{l}, {k, l}} : Finset (Finset (Fin (q * q + 2)))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hkl (Finset.singleton_injective h), fun h => by
          have := congr_arg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hkl] at this; omega⟩
      have hne3 : ({l} : Finset (Fin (q * q + 2))) ∉ ({{k, l}} : Finset (Finset (Fin (q * q + 2)))) := by
        simp only [Finset.mem_singleton]
        intro h; have := congr_arg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hkl] at this; omega
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_singleton,
        exactErrorOp_empty]
      dsimp only [Z₂]; abel
    have hdisj' := Finset.disjoint_left.mp hdisj
    have hik : i ≠ k := fun h => hdisj' (Finset.mem_insert_self i _) (h ▸ Finset.mem_insert_self k _)
    have hil : i ≠ l := fun h => hdisj' (Finset.mem_insert_self i _) (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self l))
    have hjk : j ≠ k := fun h => hdisj' (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) (h ▸ Finset.mem_insert_self k _)
    have hjl : j ≠ l := fun h => hdisj' (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self l))
    have horth_pair : ∀ A C : Finset (Fin (q * q + 2)), (A ∪ C).card ≤ 3 → A ≠ C →
        exactErrorOp B A P * exactErrorOp B C P = 0 := fun A C hU' hne' =>
      exactErrorOp_mul_eq_zero hP hU' hne'
    have hPE2 : P * exactErrorOp B Z₂ P = 0 :=
      P_mul_exactErrorOp_eq_zero hP (by omega) (by simp [Z₂])
    have hE1P : exactErrorOp B Z₁ P * P = 0 :=
      exactErrorOp_mul_P_eq_zero hP (by omega) (by simp [Z₁])
    have hGE2 : ∀ x : Fin (q * q + 2), exactErrorOp B {x} P * exactErrorOp B Z₂ P = 0 := fun x =>
      horth_pair _ _ ((Finset.card_union_le _ _).trans (by rw [hZ₂]; simp)) (fun h => by
        have := congr_arg Finset.card h; rw [Finset.card_singleton, hZ₂] at this; omega)
    have hE1G : ∀ x : Fin (q * q + 2), exactErrorOp B Z₁ P * exactErrorOp B {x} P = 0 := fun x =>
      horth_pair _ _ ((Finset.card_union_le _ _).trans (by rw [hZ₁]; simp)) (fun h => by
        have := congr_arg Finset.card h; rw [hZ₁, Finset.card_singleton] at this; omega)
    have hprod : liftedReduced Z₁ P * liftedReduced Z₂ P = P + exactErrorOp B Z₁ P * exactErrorOp B Z₂ P := by
      rw [hexp1, hexp2]
      simp only [Matrix.add_mul, Matrix.mul_add, hP.idem, hPG, hGP, hPE2, hE1P, hGE2, hE1G,
        hGG i k hik, hGG i l hil, hGG j k hjk, hGG j l hjl, add_zero, zero_add]
    rw [hprod, Matrix.trace_add, hP.trace_eq] at hPi_val
    have hK_eq : ((q ^ (Q + 2 + 2 - 2 * 4) : ℕ) : ℂ) = (K : ℂ) := rfl
    rw [hK_eq] at hPi_val
    have hsubQ : ((Q - 1 : ℕ) : ℂ) = (Q : ℂ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [hsubQ]
    linear_combination hPi_val
  exact ⟨hPremH, hPremI, hPremTr, hE, hE_orth, hsum_E, hdisj_tr⟩

/-- **Theorem 1(a) (part 2 — `d ≥ 5` POVM Steiner System `S(d - 3, d - 2, Q + d - 4)`, Eq. (10))**:
For any `((Q + d - 2, q^{Q - d}, d))_q` QMDS code (`5 ≤ d ≤ Q`), any fixed pair `{a, b}` (`a ≠ b`),
and `V' = Finset.univ \ {a, b}`, the compressed operators `M_S := H_{a, b} * E_S * H_{a, b}`
(`S ⊆ V'`, `|S| = d - 2`) satisfy:
1. `M_Sᴴ = M_S`,
2. `∑_{l ∈ V' \ T} M_{insert l T} = H_{a, b}` for every `T ⊆ V'` with `|T| = d - 3` (Eq. (10)),
3. `Tr(M_S) = (Q - 1) K` for every `S ⊆ V'` with `|S| = d - 2` (Eq. (10)). -/
theorem d_ge_5_boundary_povm_steiner {q d : ℕ} {B : UnitaryErrorBasis q}
    {P : Op (q * q + d - 2) q} (hd5 : 5 ≤ d) (hdQ : d ≤ q * q)
    (hP : IsQMDSCode (q * q + d - 2) q d B P)
    (a b : Fin (q * q + d - 2)) (hab : a ≠ b) :
    let Q := q * q
    let n := Q + d - 2
    let K := qmdsK n q d
    let Hab : Op (q * q + d - 2) q := exactErrorOp B {a, b} P
    let V' : Finset (Fin (q * q + d - 2)) := Finset.univ \ {a, b}
    let M : Finset (Fin (q * q + d - 2)) → Op (q * q + d - 2) q := fun S => Hab * exactErrorOp B S P * Hab
    (∀ S : Finset (Fin (q * q + d - 2)), S ⊆ V' → S.card = d - 2 → (M S)ᴴ = M S) ∧
    (∀ T : Finset (Fin (q * q + d - 2)), T ⊆ V' → T.card = d - 3 →
      ∑ l ∈ V' \ T, M (insert l T) = Hab) ∧
    (∀ S : Finset (Fin (q * q + d - 2)), S ⊆ V' → S.card = d - 2 →
      (M S).trace = (((Q - 1) * K : ℕ) : ℂ)) := by
  intro Q n K Hab V' M
  have hQ5 : 5 ≤ Q := by omega
  have hq0 : (q : ℂ) ≠ 0 := by have := B.hq; exact_mod_cast (by omega : q ≠ 0)
  have hqn : (q : ℂ) ^ n = (Q : ℂ) ^ (d - 1) * (K : ℂ) := by
    simp only [K, qmdsK, n, Q]
    have hexp : q * q + d - 2 = 2 * (d - 1) + (q * q + d - 2 + 2 - 2 * d) := by omega
    conv_lhs => rw [hexp, pow_add]
    push_cast; rw [show (q : ℂ) * (q : ℂ) = (q : ℂ) ^ 2 by ring, ← pow_mul]
  have hHab_proj := exactErrorOp_proj hP (S := {a, b}) (by rw [Finset.card_pair hab]; omega)
  have hHabH : Habᴴ = Hab := hHab_proj.1
  have hHabI : Hab * Hab = Hab := hHab_proj.2.1
  -- Step 1: For any T ⊆ Fin n with |T| = d - 3, ∑_{l ∉ T} (Π_{insert l T} - Π_T) = 1 - Π_T!
  have hpart_T : ∀ T : Finset (Fin n), T.card = d - 3 →
      ∑ l ∈ Tᶜ, (liftedReduced (insert l T) P - liftedReduced T P) = 1 - liftedReduced T P := by
    intro T hT
    set Qt : Fin n → Op n q := fun l => liftedReduced (insert l T) P - liftedReduced T P
    have hPiT := qmds_twirl_proj hP T (by omega)
    have hQt_proj : ∀ l ∈ Tᶜ, (Qt l)ᴴ = Qt l ∧ Qt l * Qt l = Qt l ∧
        Qt l * liftedReduced T P = 0 ∧
        (Qt l).trace = ((K * Q ^ (d - 3) * (Q - 1) : ℕ) : ℂ) := by
      intro l hl
      have hlT : l ∉ T := Finset.mem_compl.mp hl
      have hcard : (insert l T).card = d - 2 := by rw [Finset.card_insert_of_notMem hlT, hT]; omega
      have hPil := qmds_twirl_proj hP (insert l T) (by omega)
      -- Π_{insert l T} = Π_T + ∑_{U ⊆ T} E_{insert l U}
      have hsub : liftedReduced (insert l T) P * liftedReduced T P = liftedReduced T P := by
        rw [liftedReduced_eq_sum_exactErrorOp B (insert l T) P, liftedReduced_eq_sum_exactErrorOp B T P,
          Finset.sum_mul]
        have h1 : ∀ U ∈ (insert l T).powerset,
            exactErrorOp B U P * ∑ V ∈ T.powerset, exactErrorOp B V P =
            if U ∈ T.powerset then exactErrorOp B U P else 0 := by
          intro U hU
          rw [Finset.mul_sum]
          by_cases hUT : U ∈ T.powerset
          · rw [if_pos hUT, Finset.sum_eq_single U]
            · exact (exactErrorOp_proj hP ((Finset.card_le_card (Finset.mem_powerset.mp hUT)).trans (by omega))).2.1
            · intro V hV hVU
              have hUV : (U ∪ V).card ≤ d - 1 := (Finset.card_le_card (Finset.union_subset
                (Finset.mem_powerset.mp hUT) (Finset.mem_powerset.mp hV))).trans (by omega)
              exact exactErrorOp_mul_eq_zero hP hUV hVU.symm
            · intro h; exact absurd hUT h
          · rw [if_neg hUT]
            refine Finset.sum_eq_zero fun V hV => ?_
            have hUV : (U ∪ V).card ≤ d - 1 := (Finset.card_le_card (Finset.union_subset
              (Finset.mem_powerset.mp hU) ((Finset.mem_powerset.mp hV).trans (Finset.subset_insert l T)))).trans (by omega)
            exact exactErrorOp_mul_eq_zero hP hUV (fun h => hUT (h ▸ hV))
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
        have hfilt : (insert l T).powerset.filter (fun U => U ∈ T.powerset) = T.powerset := by
          ext U; simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
          exact fun h => h.trans (Finset.subset_insert l T)
        rw [hfilt]
      have hsub' : liftedReduced T P * liftedReduced (insert l T) P = liftedReduced T P := by
        have := congr_arg Matrix.conjTranspose hsub
        simpa [Matrix.conjTranspose_mul, hPil.1, hPiT.1] using this
      refine ⟨by rw [Matrix.conjTranspose_sub, hPil.1, hPiT.1], ?_, ?_, ?_⟩
      · dsimp only [Qt]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPil.2.1, hsub, hsub', hPiT.2.1]; abel
      · rw [Matrix.sub_mul, hsub, hPiT.2.1, sub_self]
      · rw [Matrix.trace_sub, hPil.2.2, hPiT.2.2, hcard, hT]
        have hexp : d - 2 = (d - 3) + 1 := by omega
        rw [hexp, pow_succ]
        have hsubQ : ((Q - 1 : ℕ) : ℂ) = (Q : ℂ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        dsimp only [K, n, Q]; push_cast; rw [show ((q * q - 1 : ℕ) : ℂ) = (q : ℂ) * (q : ℂ) - 1 by
          rw [Nat.cast_sub (by nlinarith [B.hq])]; push_cast; rfl]; ring
    have hQt_orth : ∀ l₁ ∈ Tᶜ, ∀ l₂ ∈ Tᶜ, l₁ ≠ l₂ → Qt l₁ * Qt l₂ = 0 := by
      intro l₁ hl₁ l₂ hl₂ hne
      have h12 : liftedReduced (insert l₁ T) P * liftedReduced (insert l₂ T) P = liftedReduced T P :=
        (qmds_poly_recovery hP (by omega)).1 T l₁ l₂ (by omega)
          (Finset.mem_compl.mp hl₁) (Finset.mem_compl.mp hl₂) hne
      have hPiT := qmds_twirl_proj hP T (by omega)
      have hsub1 : liftedReduced (insert l₁ T) P * liftedReduced T P = liftedReduced T P := by
        have := (hQt_proj l₁ hl₁).2.2.1; rw [Matrix.sub_mul, hPiT.2.1, sub_eq_zero] at this; exact this
      have hsub2 : liftedReduced T P * liftedReduced (insert l₂ T) P = liftedReduced T P := by
        have := congr_arg Matrix.conjTranspose (show liftedReduced (insert l₂ T) P * liftedReduced T P = liftedReduced T P by
          have := (hQt_proj l₂ hl₂).2.2.1; rw [Matrix.sub_mul, hPiT.2.1, sub_eq_zero] at this; exact this)
        have hPil2 := qmds_twirl_proj hP (insert l₂ T) (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hl₂), hT]; omega)
        simpa [Matrix.conjTranspose_mul, hPil2.1, hPiT.1] using this
      simp only [Qt, Matrix.sub_mul, Matrix.mul_sub, h12, hsub1, hsub2, hPiT.2.1]; abel
    set A : Op n q := ∑ l ∈ Tᶜ, Qt l
    have hAH : Aᴴ = A := by
      simp only [A, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun l hl => (hQt_proj l hl).1
    have hAI : A * A = A := by
      simp only [A, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single l]
      · exact (hQt_proj l hl).2.1
      · intro l' hl' hne; exact hQt_orth l hl l' hl' hne.symm
      · intro h; exact absurd hl h
    have hAPi : A * liftedReduced T P = 0 := by
      simp only [A, Finset.sum_mul]
      exact Finset.sum_eq_zero fun l hl => (hQt_proj l hl).2.2.1
    have hAle : A * (1 - liftedReduced T P) = A := by
      rw [Matrix.mul_sub, Matrix.mul_one, hAPi, sub_zero]
    have h1H : (1 - liftedReduced T P)ᴴ = 1 - liftedReduced T P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPiT.1]
    have h1I : (1 - liftedReduced T P) * (1 - liftedReduced T P) = 1 - liftedReduced T P :=
      one_sub_idem hPiT.2.1
    have htr_eq : A.trace = (1 - liftedReduced T P).trace := by
      rw [Matrix.trace_sub, Matrix.trace_one, hPiT.2.2, hT]
      have hcard1 : Fintype.card (QConfig n q) = q ^ n := by simp [QConfig]
      rw [hcard1, Nat.cast_pow, hqn]
      simp only [A, Matrix.trace_sum]
      rw [Finset.sum_congr rfl fun l hl => (hQt_proj l hl).2.2.2, Finset.sum_const,
        Finset.card_compl, Fintype.card_fin, hT, nsmul_eq_mul]
      have hTc : n - (d - 3) = Q + 1 := by dsimp [n]; omega
      have hdm : d - 1 = (d - 3) + 2 := by omega
      rw [hTc, hdm, pow_add]
      have hsubQ : ((Q - 1 : ℕ) : ℂ) = (Q : ℂ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      dsimp only [K, n, Q]; push_cast; rw [show ((q * q - 1 : ℕ) : ℂ) = (q : ℂ) * (q : ℂ) - 1 by
        rw [Nat.cast_sub (by nlinarith [B.hq])]; push_cast; rfl]; ring
    exact proj_eq_of_le_of_trace_eq hAH hAI h1H h1I hAle htr_eq
  -- Step 2: Check all three parts!
  refine ⟨?_, ?_, ?_⟩
  · -- Hermiticity of M S
    intro S hS hScard
    have hES := (exactErrorOp_proj hP (S := S) (by omega)).1
    simp only [M, Matrix.conjTranspose_mul, hHabH, hES, Matrix.mul_assoc]
  · -- Sum ∑_{l ∈ V' \ T} M (insert l T) = Hab!
    intro T hT hTcard
    have h1 := hpart_T T hTcard
    -- Multiply on left and right by Hab:
    have hmul : Hab * (∑ l ∈ Tᶜ, (liftedReduced (insert l T) P - liftedReduced T P)) * Hab =
        Hab * (1 - liftedReduced T P) * Hab := by rw [h1]
    -- Show Hab * E_U = 0 whenever U ≠ {a, b} and |U| ≤ d - 3
    have hHab_E_zero' : ∀ U : Finset (Fin n), U.card ≤ d - 3 → U ≠ {a, b} → Hab * exactErrorOp B U P = 0 := by
      intro U hU hne
      exact exactErrorOp_mul_eq_zero hP
        ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair hab]; omega)) (Ne.symm hne)
    -- For U ⊆ T ⊆ V', a ∉ U so U ≠ {a, b} and |U| ≤ d - 3, hence Hab * Π_T = 0!
    have hHab_PiT : Hab * liftedReduced T P = 0 := by
      rw [liftedReduced_eq_sum_exactErrorOp B T P, Finset.mul_sum]
      refine Finset.sum_eq_zero fun U hU => ?_
      have hUT : U ⊆ T := Finset.mem_powerset.mp hU
      have hne : U ≠ {a, b} := by
        intro heq
        have haT : a ∈ T := hUT (heq ▸ Finset.mem_insert_self a _)
        exact (Finset.mem_sdiff.mp (hT haT)).2 (Finset.mem_insert_self a _)
      exact hHab_E_zero' U ((Finset.card_le_card hUT).trans (by omega)) hne
    -- RHS simplifies to Hab!
    have hRHS : Hab * (1 - liftedReduced T P) * Hab = Hab := by
      rw [Matrix.mul_sub, Matrix.mul_one, hHab_PiT, sub_zero, hHabI]
    -- On LHS: split Tᶜ = (V' \ T) ∪ {a, b} (disjoint since T ⊆ V' = univ \ {a, b})!
    have haT : a ∉ T := fun h => (Finset.mem_sdiff.mp (hT h)).2 (Finset.mem_insert_self a _)
    have hbT : b ∉ T := fun h => (Finset.mem_sdiff.mp (hT h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    -- For l ∈ {a, b}: every U ⊆ insert l T has |{a, b} ∪ U| ≤ d - 1 (since l ∈ {a, b}!) and U ≠ {a, b} (if U = {a, b} then both a, b ∈ insert l T, impossible since a, b ∉ T and a ≠ b)!
    have hHab_ab : ∀ l : Fin n, (l = a ∨ l = b) →
        Hab * (liftedReduced (insert l T) P - liftedReduced T P) * Hab = 0 := by
      intro l hl
      rw [Matrix.mul_sub, hHab_PiT, sub_zero, liftedReduced_eq_sum_exactErrorOp B (insert l T) P,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun U hU => ?_
      have hUsub : U ⊆ insert l T := Finset.mem_powerset.mp hU
      have hUcard : (({a, b} : Finset (Fin n)) ∪ U).card ≤ d - 1 := by
        have hsub : ({a, b} : Finset (Fin n)) ∪ U ⊆ {a, b} ∪ T := by
          intro x hx; rcases Finset.mem_union.mp hx with h1' | h2'
          · exact Finset.mem_union_left T h1'
          · rcases Finset.mem_insert.mp (hUsub h2') with rfl | hxT
            · exact Finset.mem_union_left T (by rcases hl with rfl | rfl <;> simp)
            · exact Finset.mem_union_right _ hxT
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (by rw [Finset.card_pair hab, hTcard]; omega))
      have hUne : U ≠ {a, b} := by
        intro heq
        rcases hl with hla | hlb
        · have hbU : b ∈ insert l T := hUsub (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          rcases Finset.mem_insert.mp hbU with hbl | hbT'
          · exact hab (hla.symm.trans hbl.symm)
          · exact hbT hbT'
        · have haU : a ∈ insert l T := hUsub (heq ▸ Finset.mem_insert_self a _)
          rcases Finset.mem_insert.mp haU with hal | haT'
          · exact hab (hal.trans hlb)
          · exact haT haT'
      rw [exactErrorOp_mul_eq_zero hP hUcard (Ne.symm hUne), Matrix.zero_mul]
    -- For l ∈ V' \ T: inside Π_{insert l T} - Π_T, every term U ⊂ insert l T with U ≠ insert l T has |U| ≤ d - 3 and U ≠ {a, b},
    -- so only U = insert l T survives!
    have hHab_l : ∀ l ∈ V' \ T,
        Hab * (liftedReduced (insert l T) P - liftedReduced T P) * Hab = M (insert l T) := by
      intro l hl
      have hlV' : l ∈ V' := (Finset.mem_sdiff.mp hl).1
      have hlT : l ∉ T := (Finset.mem_sdiff.mp hl).2
      rw [Matrix.mul_sub, hHab_PiT, sub_zero, liftedReduced_eq_sum_exactErrorOp B (insert l T) P,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_eq_single (insert l T)]
      · intro U hU hUne
        have hUsub : U ⊆ insert l T := Finset.mem_powerset.mp hU
        have hUlt : U.card < (insert l T).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUsub, hUne⟩)
        have hUle : U.card ≤ d - 3 := by rw [Finset.card_insert_of_notMem hlT, hTcard] at hUlt; omega
        have hUab : U ≠ {a, b} := by
          intro heq
          have haU : a ∈ insert l T := hUsub (heq ▸ Finset.mem_insert_self a _)
          rcases Finset.mem_insert.mp haU with hal | haT'
          · exact (Finset.mem_sdiff.mp hlV').2 (hal ▸ Finset.mem_insert_self a _)
          · exact haT haT'
        rw [hHab_E_zero' U hUle hUab, Matrix.zero_mul]
      · intro h; exact absurd (Finset.mem_powerset.mpr le_rfl) h
    -- Combine on Tᶜ = insert a (insert b (V' \ T))!
    have hTc_eq : Tᶜ = insert a (insert b (V' \ T)) := by
      ext x; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, V', Finset.mem_univ,
        Finset.mem_singleton, true_and]
      by_cases hxT : x ∈ T
      · have hxa : x ≠ a := fun h => haT (h ▸ hxT)
        have hxb : x ≠ b := fun h => hbT (h ▸ hxT)
        simp [hxT, hxa, hxb]
      · simp [hxT]; tauto
    have ha_not : a ∉ insert b (V' \ T) := by simp [hab, V']
    have hb_not : b ∉ V' \ T := by simp [V']
    rw [hRHS, hTc_eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_insert ha_not,
      Finset.sum_insert hb_not, hHab_ab a (Or.inl rfl), hHab_ab b (Or.inr rfl),
      zero_add, zero_add] at hmul
    rw [← Finset.sum_congr rfl hHab_l]
    exact hmul
  · -- Trace Tr(M S) = (Q - 1) K!
    intro S hS hScard
    have hdisj : Disjoint ({a, b} : Finset (Fin n)) S := by
      rw [Finset.disjoint_left]; intro x hx hxS
      exact (Finset.mem_sdiff.mp (hS hxS)).2 hx
    have hU : d - 1 ≤ (({a, b} : Finset (Fin n)) ∪ S).card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab, hScard]; omega
    have hPitr := trace_liftedReduced_mul_of_union_ge hP {a, b} S hU
    rw [Finset.card_pair hab, hScard, hqn] at hPitr
    have hPi_val : (liftedReduced {a, b} P * liftedReduced S P).trace = (Q : ℂ) * (K : ℂ) := by
      have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (qmdsK_pos (n := n) (d := d) B.hq)
      have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
      have h2d : 2 + (d - 2) = (d - 1) + 1 := by omega
      rw [hPitr, h2d, pow_succ]; field_simp [hK0, hQ0]; dsimp only [K, n, Q]; push_cast; ring
    -- Expand Π_{a,b} * Π_S = ∑_{U ⊆ {a,b}} ∑_{V ⊆ S} E_U * E_V:
    -- Since {a, b} ∩ S = ∅, every pair (U, V) except (∅, ∅) and ({a, b}, S) has |U ∪ V| ≤ d - 1 and U ≠ V,
    -- hence E_U * E_V = 0!!
    have hprod : liftedReduced {a, b} P * liftedReduced S P = P + Hab * exactErrorOp B S P := by
      rw [liftedReduced_eq_sum_exactErrorOp B {a, b} P, liftedReduced_eq_sum_exactErrorOp B S P,
        Finset.sum_mul]
      have hinner : ∀ U ∈ ({a, b} : Finset (Fin n)).powerset,
          exactErrorOp B U P * ∑ V ∈ S.powerset, exactErrorOp B V P =
          if U = ∅ then P else if U = {a, b} then Hab * exactErrorOp B S P else 0 := by
        intro U hU
        rw [Finset.mul_sum]
        have hUsub : U ⊆ {a, b} := Finset.mem_powerset.mp hU
        by_cases hU0 : U = ∅
        · rw [if_pos hU0, hU0, exactErrorOp_empty]
          rw [Finset.sum_eq_single ∅]
          · rw [exactErrorOp_empty, hP.idem]
          · intro V hV hVne
            exact P_mul_exactErrorOp_eq_zero hP
              ((Finset.card_le_card (Finset.mem_powerset.mp hV)).trans (by omega)) hVne
          · intro h; exact absurd (Finset.empty_mem_powerset S) h
        · rw [if_neg hU0]
          by_cases hUab : U = {a, b}
          · rw [if_pos hUab, hUab]
            rw [Finset.sum_eq_single S]
            · intro V hV hVne
              have hVsub : V ⊆ S := Finset.mem_powerset.mp hV
              have hVlt : V.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hVsub, hVne⟩)
              have hUV : (({a, b} : Finset (Fin n)) ∪ V).card ≤ d - 1 :=
                (Finset.card_union_le _ _).trans (by rw [Finset.card_pair hab]; omega)
              have hne : ({a, b} : Finset (Fin n)) ≠ V := fun h =>
                Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a _) (hVsub (h ▸ Finset.mem_insert_self a _))
              exact exactErrorOp_mul_eq_zero hP hUV hne
            · intro h; exact absurd (Finset.mem_powerset.mpr le_rfl) h
          · rw [if_neg hUab]
            have hUlt : U.card < ({a, b} : Finset (Fin n)).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUsub, hUab⟩)
            refine Finset.sum_eq_zero fun V hV => ?_
            have hVsub : V ⊆ S := Finset.mem_powerset.mp hV
            have hUV : (U ∪ V).card ≤ d - 1 :=
              (Finset.card_union_le _ _).trans (by rw [Finset.card_pair hab] at hUlt; have := Finset.card_le_card hVsub; omega)
            have hne : U ≠ V := by
              intro heq; obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hU0
              exact Finset.disjoint_left.mp hdisj (hUsub hx) (hVsub (heq ▸ hx))
            exact exactErrorOp_mul_eq_zero hP hUV hne
      rw [Finset.sum_congr rfl hinner]
      -- Only U = ∅ and U = {a, b} are nonzero in {a, b}.powerset!
      have hsub2 : ({∅, {a, b}} : Finset (Finset (Fin n))) ⊆ ({a, b} : Finset (Fin n)).powerset := by
        intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl <;> simp
      rw [← Finset.sum_subset hsub2]
      · have hne0ab : (∅ : Finset (Fin n)) ≠ {a, b} := (Finset.insert_ne_empty a {b}).symm
        rw [Finset.sum_pair hne0ab]
        simp [hne0ab.symm]
      · intro U _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2]
    -- Tr(M S) = Tr(Hab * E_S * Hab) = Tr(Hab² * E_S) = Tr(Hab * E_S)!
    have htrM : (M S).trace = (Hab * exactErrorOp B S P).trace := by
      simp only [M]
      calc (Hab * exactErrorOp B S P * Hab).trace
          = (Hab * (Hab * exactErrorOp B S P)).trace := Matrix.trace_mul_comm _ _
        _ = ((Hab * Hab) * exactErrorOp B S P).trace := by rw [Matrix.mul_assoc]
        _ = (Hab * exactErrorOp B S P).trace := by rw [hHabI]
    rw [hprod, Matrix.trace_add, hP.trace_eq] at hPi_val
    have hK_eq : ((q ^ (n + 2 - 2 * d) : ℕ) : ℂ) = (K : ℂ) := rfl
    rw [hK_eq] at hPi_val
    rw [htrM]
    have hsubQ : ((Q - 1 : ℕ) : ℂ) = (Q : ℂ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [hsubQ]
    linear_combination hPi_val

/-! ### Part 4: Theorem 1(b) — Commuting-Projector Length Bounds -/

/-- Helper: classical Steiner system `S(t, t + 1, v)` divisibility condition (Eq. (11)):
for every `1 ≤ j ≤ t`, `(j + 1) ∣ (v - (t - j)).choose j` (equivalently `(j + 1) ∣ (Q + j - 1).choose j`
when `v = Q + t - 1`). -/
lemma steiner_system_divisibility {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} (Bset : Finset (Finset α))
    (hcard : ∀ S ∈ Bset, S.card = t + 1)
    (hcover : ∀ T : Finset α, T.card = t → (Bset.filter (fun S => T ⊆ S)).card = 1)
    (j : ℕ) (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    (j + 1) ∣ (Fintype.card α - (t - j)).choose j := by
  -- Pick any (t - j)-subset R ⊆ Finset.univ (possible since t ≤ |α| when Bset is nonempty; if |α| < t + 1, handle vacuously)
  by_cases hle : t ≤ Fintype.card α
  · obtain ⟨R, _, hR⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α)) (n := t - j) (by
      rw [Finset.card_univ]; omega)
    -- Double-count pairs (T, S) with R ⊆ T ⊆ S, |T| = t, S ∈ Bset:
    -- Each T ∈ {T | R ⊆ T, |T| = t} lies in exactly 1 S ∈ Bset, and there are C(|α| - (t - j), j) such T!
    -- Each S ∈ Bset with R ⊆ S contains C((t + 1) - (t - j), j) = C(j + 1, j) = j + 1 such T!
    set Ts : Finset (Finset α) := (Finset.univ.powersetCard t).filter (fun T => R ⊆ T)
    set Bs : Finset (Finset α) := Bset.filter (fun S => R ⊆ S)
    have hTs_card : Ts.card = (Fintype.card α - (t - j)).choose j := by
      have hbij : Ts.card = (Rᶜ.powersetCard j).card := by
        refine Finset.card_bij (fun T _ => T \ R) ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
          rw [Finset.mem_powersetCard]
          exact ⟨fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2,
            by rw [Finset.card_sdiff_of_subset hT.2, hT.1.2, hR]; omega⟩
        · intro T₁ hT₁ T₂ hT₂ heq
          rw [Finset.mem_filter] at hT₁ hT₂
          rw [← Finset.sdiff_union_of_subset hT₁.2, ← Finset.sdiff_union_of_subset hT₂.2, heq]
        · intro U hU
          rw [Finset.mem_powersetCard] at hU
          have hdisj : Disjoint U R := by
            rw [Finset.disjoint_left]; intro x hx; exact Finset.mem_compl.mp (hU.1 hx)
          refine ⟨U ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hU.2, hR]; omega⟩,
            Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_compl, hR]
    -- Count pairs: ∑_{T ∈ Ts} |{S ∈ Bs | T ⊆ S}| = ∑_{S ∈ Bs} |{T ∈ Ts | T ⊆ S}|
    have hLHS : ∑ T ∈ Ts, (Bs.filter (fun S => T ⊆ S)).card = Ts.card := by
      trans ∑ _T ∈ Ts, 1
      · refine Finset.sum_congr rfl fun T hT => ?_
        have hT' := Finset.mem_filter.mp hT
        have hf : Bs.filter (fun S => T ⊆ S) = Bset.filter (fun S => T ⊆ S) := by
          ext S; simp only [Finset.mem_filter, Bs]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, hT'.2.trans h3⟩, h3⟩⟩
        rw [hf, hcover T (Finset.mem_powersetCard.mp hT'.1).2]
      · simp
    have hRHS : ∑ S ∈ Bs, (Ts.filter (fun T => T ⊆ S)).card = Bs.card * (j + 1) := by
      trans ∑ _S ∈ Bs, (j + 1)
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hS' := Finset.mem_filter.mp hS
        have hScard : S.card = t + 1 := hcard S hS'.1
        -- {T ∈ Ts | T ⊆ S} bijects with (S \ R).powersetCard j, which has card C(j + 1, j) = j + 1!
        have hbij : (Ts.filter (fun T => T ⊆ S)).card = ((S \ R).powersetCard j).card := by
          refine Finset.card_bij (fun T _ => T \ R) ?_ ?_ ?_
          · intro T hT
            rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hT
            rw [Finset.mem_powersetCard]
            exact ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hT.2 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩,
              by rw [Finset.card_sdiff_of_subset hT.1.2, hT.1.1.2, hR]; omega⟩
          · intro T₁ hT₁ T₂ hT₂ heq
            rw [Finset.mem_filter, Finset.mem_filter] at hT₁ hT₂
            rw [← Finset.sdiff_union_of_subset hT₁.1.2, ← Finset.sdiff_union_of_subset hT₂.1.2, heq]
          · intro U hU
            rw [Finset.mem_powersetCard] at hU
            have hdisj : Disjoint U R := by
              rw [Finset.disjoint_left]; intro x hx; exact (Finset.mem_sdiff.mp (hU.1 hx)).2
            have hUS : U ⊆ S := fun x hx => (Finset.mem_sdiff.mp (hU.1 hx)).1
            refine ⟨U ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hU.2, hR]; omega⟩,
              Finset.subset_union_right⟩, Finset.union_subset hUS hS'.2⟩, Finset.union_sdiff_cancel_right hdisj⟩
        rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hS'.2, hScard, hR,
          show t + 1 - (t - j) = j + 1 by omega, Nat.choose_succ_self_right]
      · simp
    have hswap : ∑ T ∈ Ts, (Bs.filter (fun S => T ⊆ S)).card =
        ∑ S ∈ Bs, (Ts.filter (fun T => T ⊆ S)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hLHS, hRHS, hTs_card] at hswap
    exact ⟨Bs.card, by linarith⟩
  · -- If Fintype.card α < t, then Fintype.card α - (t - j) < j, so choose = 0!
    rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero _

private lemma steiner_div_of_commuting_family {M : Type*} [Fintype M] [DecidableEq M]
    {n Q d : ℕ} (hn : n = Q + d - 2) (hd5 : 5 ≤ d) (hdQ : d ≤ Q)
    (a b : Fin n) (hab : a ≠ b)
    (Hab : Matrix M M ℂ) (hHab_ne : Hab ≠ 0) (hHabH : Habᴴ = Hab) (hHabI : Hab * Hab = Hab)
    (E : Finset (Fin n) → Matrix M M ℂ)
    (hEH : ∀ S : Finset (Fin n), S.card = d - 2 → (E S)ᴴ = E S)
    (hEI : ∀ S : Finset (Fin n), S.card = d - 2 → E S * E S = E S)
    (hE_comm : ∀ S₁ S₂ : Finset (Fin n), S₁.card = d - 2 → S₂.card = d - 2 → E S₁ * E S₂ = E S₂ * E S₁)
    (hHabE_comm : ∀ S : Finset (Fin n), S.card = d - 2 → Hab * E S = E S * Hab)
    (hSteiner_sum : ∀ T : Finset (Fin n), T ⊆ Finset.univ \ {a, b} → T.card = d - 3 →
      ∑ l ∈ (Finset.univ \ {a, b}) \ T, Hab * E (insert l T) * Hab = Hab) :
    ∀ j : ℕ, 1 ≤ j → j ≤ d - 3 → (j + 1) ∣ (Q + j - 1).choose j := by
  set V' : Finset (Fin n) := Finset.univ \ {a, b}
  let ι := {S : Finset (Fin n) // S ⊆ V' ∧ S.card = d - 2}
  let F : ι → Matrix M M ℂ := fun S => Hab * E S.1
  obtain ⟨hF_eq_M, hFH, hFI, hF_comm, hFH_comm⟩ :=
    proj_mul_comm_pack hHabH hHabI (fun S : ι => E S.1)
      (fun S => hEH S.1 S.2.2) (fun S => hEI S.1 S.2.2)
      (fun S₁ S₂ => hE_comm S₁.1 S₂.1 S₁.2.2 S₂.2.2)
      (fun S => hHabE_comm S.1 S.2.2)
  obtain ⟨R, lam, hRne, _, _, hHR, hlam01, hlam⟩ :=
    exists_joint_proj_assignment Hab hHab_ne hHabH hHabI F hFH hFI hF_comm hFH_comm
  let α := {x : Fin n // x ∈ V'}
  let toV' : Finset α → Finset (Fin n) := fun S => S.image Subtype.val
  have htoV'_sub : ∀ S : Finset α, toV' S ⊆ V' := fun S x hx => by
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
  have htoV'_card : ∀ S : Finset α, (toV' S).card = S.card := fun S =>
    Finset.card_image_of_injective S Subtype.val_injective
  let Bset : Finset (Finset α) :=
    (Finset.univ.powersetCard (d - 2)).filter fun S =>
      ∃ h : S.card = d - 2, lam ⟨toV' S, htoV'_sub S, (htoV'_card S).trans h⟩ = 1
  have hBcard : ∀ S ∈ Bset, S.card = (d - 3) + 1 := fun S hS => by
    have := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2; omega
  have hBcover : ∀ T : Finset α, T.card = d - 3 → (Bset.filter (fun S => T ⊆ S)).card = 1 := by
    intro T hT
    have hsumM : ∑ l ∈ V' \ toV' T, Hab * E (insert l (toV' T)) * Hab = Hab :=
      hSteiner_sum (toV' T) (htoV'_sub T) ((htoV'_card T).trans hT)
    let sT : Finset ι := (V' \ toV' T).attach.image fun l =>
      ⟨insert l.1 (toV' T), Finset.insert_subset (Finset.mem_sdiff.mp l.2).1 (htoV'_sub T), by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp l.2).2, htoV'_card T, hT]; omega⟩
    have hsumF : ∑ S ∈ sT, F S = ((1 : ℕ) : ℂ) • Hab := by
      rw [Nat.cast_one, one_smul, ← hsumM]
      rw [Finset.sum_image]
      · rw [← Finset.sum_attach (V' \ toV' T)]
        exact Finset.sum_congr rfl fun l _ => hF_eq_M _
      · intro l₁ _ l₂ _ heq
        apply Subtype.ext
        have h1' : insert l₁.1 (toV' T) = insert l₂.1 (toV' T) := congr_arg Subtype.val heq
        have hmem : l₁.1 ∈ insert l₂.1 (toV' T) := h1' ▸ Finset.mem_insert_self l₁.1 _
        exact (Finset.mem_insert.mp hmem).resolve_right (Finset.mem_sdiff.mp l₁.2).2
    have hsum_lam : ∑ S ∈ sT, lam S = 1 := sum_lam_eq_of_sum_proj_eq hRne hHR hlam hsumF
    have hcard_eq : (Bset.filter (fun S => T ⊆ S)).card = (sT.filter (fun S => lam S = 1)).card := by
      refine Finset.card_bij (fun S hS => ⟨toV' S, htoV'_sub S,
        (htoV'_card S).trans (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1).2⟩)
        ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter] at hS
        obtain ⟨hS_pow, hS_card, hS_lam⟩ := Finset.mem_filter.mp hS.1
        rw [Finset.mem_filter]
        refine ⟨?_, hS_lam⟩
        have hST_card : (S \ T).card = 1 := by
          rw [Finset.card_sdiff_of_subset hS.2, hS_card, hT]; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hST_card
        have hxS : x ∈ S := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
        have hxT : x ∉ T := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
        have hS_ins : S = insert x T := by
          ext y; simp only [Finset.mem_insert]
          constructor
          · intro hy; by_cases hyT : y ∈ T
            · exact Or.inr hyT
            · left; exact Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hy, hyT⟩)
          · rintro (rfl | hyT); exact hxS; exact hS.2 hyT
        have hx_mem : x.1 ∈ V' \ toV' T := Finset.mem_sdiff.mpr ⟨x.2, fun h => by
          rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩
          exact hxT (Subtype.ext hyx ▸ hy)⟩
        rw [Finset.mem_image]
        refine ⟨⟨x.1, hx_mem⟩, Finset.mem_attach _ _, ?_⟩
        apply Subtype.ext; dsimp [toV']; rw [hS_ins, Finset.image_insert]
      · intro S₁ _ S₂ _ heq
        have h1' : S₁.image Subtype.val = S₂.image Subtype.val := congr_arg Subtype.val heq
        ext x; constructor <;> intro hx
        · have : x.1 ∈ S₂.image Subtype.val := h1' ▸ Finset.mem_image_of_mem _ hx
          rcases Finset.mem_image.mp this with ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy
        · have : x.1 ∈ S₁.image Subtype.val := h1'.symm ▸ Finset.mem_image_of_mem _ hx
          rcases Finset.mem_image.mp this with ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy
      · intro S hS
        rw [Finset.mem_filter] at hS
        rcases Finset.mem_image.mp hS.1 with ⟨⟨l, hl⟩, _, hSeq⟩
        let x : α := ⟨l, (Finset.mem_sdiff.mp hl).1⟩
        have hxT : x ∉ T := fun h => (Finset.mem_sdiff.mp hl).2 (Finset.mem_image_of_mem Subtype.val h)
        refine ⟨insert x T, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
          have hcard_ins : (insert x T).card = d - 2 := by rw [Finset.card_insert_of_notMem hxT, hT]; omega
          have hto_eq : toV' (insert x T) = S.1 := by
            have := congr_arg Subtype.val hSeq
            simpa [toV', x, Finset.image_insert] using this
          refine ⟨⟨⟨Finset.subset_univ _, hcard_ins⟩, hcard_ins, ?_⟩, Finset.subset_insert x T⟩
          have hsub_eq : (⟨toV' (insert x T), htoV'_sub (insert x T), (htoV'_card (insert x T)).trans hcard_ins⟩ : ι) = S :=
            Subtype.ext hto_eq
          rw [hsub_eq]; exact hS.2
        · apply Subtype.ext; have := congr_arg Subtype.val hSeq
          simpa [toV', x, Finset.image_insert] using this
    rw [hcard_eq]
    have hsum_eq_card : ∑ S ∈ sT, lam S = (sT.filter (fun S => lam S = 1)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      rcases hlam01 S with h0 | h1
      · simp [h0]
      · simp [h1]
    omega
  intro j hj1 hjt
  have hdiv := steiner_system_divisibility (t := d - 3) Bset hBcard hBcover j hj1 hjt
  have hα_card : Fintype.card α = Q + d - 4 := by
    rw [Fintype.card_coe]; dsimp [V']
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab]
    omega
  rw [hα_card, show Q + d - 4 - (d - 3 - j) = Q + j - 1 by omega] at hdiv
  exact hdiv

/-- Helper: in any commuting-projector `((Q + d - 2, q^{Q - d}, d))_q` QMDS code with `5 ≤ d ≤ Q`,
for every `1 ≤ j ≤ d - 3`, `(j + 1) ∣ (Q + j - 1).choose j`. -/
lemma commuting_boundary_steiner_div {q d : ℕ} {B : UnitaryErrorBasis q}
    {P : Op (q * q + d - 2) q} (hd5 : 5 ≤ d) (hdQ : d ≤ q * q)
    (hP : IsCommutingQMDS (q * q + d - 2) q d B P) :
    ∀ j : ℕ, 1 ≤ j → j ≤ d - 3 → (j + 1) ∣ (q * q + j - 1).choose j := by
  let a : Fin (q * q + d - 2) := ⟨0, by omega⟩
  let b : Fin (q * q + d - 2) := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hSteiner := d_ge_5_boundary_povm_steiner hd5 hdQ hP.toIsQMDSCode a b hab
  dsimp only at hSteiner
  have hHab_proj := exactErrorOp_proj hP.toIsQMDSCode (S := {a, b}) (by rw [Finset.card_pair hab]; omega)
  have hHab_ne : exactErrorOp B {a, b} P ≠ 0 := by
    intro h0
    have htr := hHab_proj.2.2
    rw [h0, Matrix.trace_zero, Finset.card_pair hab] at htr
    have hpos : 0 < qmdsK (q * q + d - 2) q d * (q * q - 1) ^ 2 :=
      Nat.mul_pos (qmdsK_pos B.hq) (pow_pos (by omega) 2)
    exact absurd htr.symm (by exact_mod_cast (ne_of_gt hpos))
  have hcomm_E := ((qmds_poly_recovery hP.toIsQMDSCode (by omega)).2 hP.comm).2
  exact steiner_div_of_commuting_family rfl hd5 hdQ a b hab
    (exactErrorOp B {a, b} P) hHab_ne hHab_proj.1 hHab_proj.2.1
    (fun S => exactErrorOp B S P)
    (fun S hS => (exactErrorOp_proj hP.toIsQMDSCode (S := S) (by omega)).1)
    (fun S hS => (exactErrorOp_proj hP.toIsQMDSCode (S := S) (by omega)).2.1)
    (fun S₁ S₂ hS₁ hS₂ => hcomm_E S₁ S₂ (by omega) (by omega))
    (fun S hS => hcomm_E {a, b} S (by rw [Finset.card_pair hab]; omega) (by omega))
    hSteiner.2.1

/-- **Theorem 1(b) (part 1 — odd `q ≥ 3, d ≥ 4`)**:
No commuting-projector `((q^2 + d - 2, q^{q^2 - d}, d))_q` QMDS code exists for any odd `q ≥ 3`
and `d ≥ 4` (hence every commuting-projector QMDS code satisfies `n ≤ q^2 + d - 3`). -/
theorem commuting_length_bound_odd_q {q d : ℕ} {B : UnitaryErrorBasis q}
    {P : Op (q * q + d - 2) q} (hq_odd : Odd q) (hd4 : 4 ≤ d)
    (hP : IsCommutingQMDS (q * q + d - 2) q d B P) : False := by
  have hq3 : 3 ≤ q := by rcases hq_odd with ⟨k, rfl⟩; have := B.hq; omega
  have hQ9 : 9 ≤ q * q := by nlinarith
  have hQ_odd : Odd (q * q) := hq_odd.mul hq_odd
  -- Shorten b = d - 4 sites via Lemma 2(a) (qmds_shortening) to get a commuting-projector ((Q + 2, K', 4))_q code!
  obtain ⟨Bset, _, hBcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (q * q + d - 2)))) (n := d - 4) (by
    rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hrem_card : (q * q + d - 2) - Bset.card = q * q + 2 := by rw [hBcard]; omega
  have hcompl_card : Fintype.card {i : Fin (q * q + d - 2) // i ∈ Bsetᶜ} = (q * q + d - 2) - Bset.card := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  let e : Fin ((q * q + d - 2) - Bset.card) ≃ {i : Fin (q * q + d - 2) // i ∈ Bsetᶜ} :=
    (Fintype.equivOfCardEq (by simp [hcompl_card])).symm
  obtain ⟨hP'_qmds, _, hP'_comm⟩ := qmds_shortening hP.toIsQMDSCode (by omega) Bset (by omega) e
  have hd_eq : d - Bset.card = 4 := by omega
  -- Transport P' across hrem_card : n - Bset.card = q * q + 2 and hd_eq : d - Bset.card = 4
  have hcomm4 : ∀ (n' d' : ℕ) (P' : Op n' q), n' = q * q + 2 → d' = 4 →
      IsQMDSCode n' q d' B P' →
      (∀ S₁ S₂ : Finset (Fin n'), S₁.card = d' - 2 → S₂.card = d' - 2 →
        liftedReduced S₁ P' * liftedReduced S₂ P' = liftedReduced S₂ P' * liftedReduced S₁ P') → False := by
    rintro _ _ P' rfl rfl hP4 hcomm4'
    have hqpm := d4_boundary_qpm hP4
    set Prem : Op (q * q + 2) q := 1 - P' - ∑ i : Fin (q * q + 2), exactErrorOp B {i} P'
    have hPrem_ne : Prem ≠ 0 := by
      intro h0
      have htr : Prem.trace = (((q * q + 1) * (q * q - 1) ^ 2 * qmdsK (q * q + 2) q 4 : ℕ) : ℂ) := hqpm.2.2.1
      rw [h0, Matrix.trace_zero] at htr
      have hpos : 0 < (q * q + 1) * (q * q - 1) ^ 2 * qmdsK (q * q + 2) q 4 :=
        Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos (by omega) 2)) (qmdsK_pos B.hq)
      exact absurd htr.symm (by exact_mod_cast (ne_of_gt hpos))
    -- Commutativity of all E_{i, j} from Lemma 2(b)
    have hcomm_E := ((qmds_poly_recovery hP4 (by omega)).2 hcomm4').2
    -- Index pairs {i, j} by ι = {S : Finset (Fin (q*q+2)) // S.card = 2}
    let ι := {S : Finset (Fin (q * q + 2)) // S.card = 2}
    let F : ι → Op (q * q + 2) q := fun S => exactErrorOp B S.1 P'
    have hFH : ∀ S : ι, (F S)ᴴ = F S := fun S =>
      (exactErrorOp_proj hP4 (S := S.1) (by omega)).1
    have hFI : ∀ S : ι, F S * F S = F S := fun S =>
      (exactErrorOp_proj hP4 (S := S.1) (by omega)).2.1
    have hF_comm : ∀ S₁ S₂ : ι, F S₁ * F S₂ = F S₂ * F S₁ := fun S₁ S₂ =>
      hcomm_E S₁.1 S₂.1 (by omega) (by omega)
    have hFPrem_comm : ∀ S : ι, F S * Prem = Prem * F S := fun S => by
      have hSP : F S * P' = 0 :=
        exactErrorOp_mul_P_eq_zero hP4 (by omega) (by intro h; have := S.2; rw [h] at this; simp at this)
      have hPS : P' * F S = 0 := by
        have := congr_arg Matrix.conjTranspose hSP
        simpa [Matrix.conjTranspose_mul, hP4.herm, hFH S] using this
      have hSG : ∀ i : Fin (q * q + 2), F S * exactErrorOp B {i} P' = 0 := fun i =>
        exactErrorOp_mul_eq_zero hP4 ((Finset.card_union_le _ _).trans (by rw [S.2]; simp))
          (fun h => by have := S.2; rw [h, Finset.card_singleton] at this; omega)
      have hGS : ∀ i : Fin (q * q + 2), exactErrorOp B {i} P' * F S = 0 := fun i => by
        have := congr_arg Matrix.conjTranspose (hSG i)
        simpa [Matrix.conjTranspose_mul, (exactErrorOp_proj hP4 (S := {i}) (by simp)).1, hFH S] using this
      simp only [Prem, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        hSP, hPS, Finset.mul_sum, Finset.sum_mul, hSG, hGS, Finset.sum_const_zero]
    obtain ⟨R, lam, hRne, _, _, hHR, _, hlam⟩ :=
      exists_joint_proj_assignment Prem hPrem_ne hqpm.1 hqpm.2.1 F hFH hFI hF_comm hFPrem_comm
    -- For every i, ∑_{S ∈ ι, i ∈ S} lam S = 1!
    have hdeg' : ∀ i : Fin (q * q + 2), ∑ S ∈ Finset.univ.filter (fun S : ι => i ∈ S.1), lam S = 1 := by
      intro i
      apply sum_lam_eq_of_sum_proj_eq hRne hHR hlam
      have hqpm_sum : ∑ j ∈ Finset.univ.erase i, exactErrorOp B {i, j} P' = Prem := hqpm.2.2.2.2.2.1 i
      rw [Nat.cast_one, one_smul, ← hqpm_sum]
      symm
      refine Finset.sum_bij (fun j hj => ⟨{i, j}, Finset.card_pair (Finset.ne_of_mem_erase hj).symm⟩) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i _⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1' : ({i, j₁} : Finset (Fin (q * q + 2))) = {i, j₂} := congr_arg Subtype.val heq
        have hm : j₁ ∈ ({i, j₂} : Finset (Fin (q * q + 2))) := h1' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
        exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hm).resolve_left (Finset.ne_of_mem_erase hj₁))
      · intro S hS
        have hiS : i ∈ S.1 := (Finset.mem_filter.mp hS).2
        have hcard1 : (S.1.erase i).card = 1 := by rw [Finset.card_erase_of_mem hiS, S.2]
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
        have hj_er : j ∈ S.1.erase i := hj ▸ Finset.mem_singleton_self j
        have hji : j ≠ i := Finset.ne_of_mem_erase hj_er
        refine ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, Subtype.ext ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl); exact hiS; exact Finset.mem_of_mem_erase hj_er
        · intro hx; by_cases hxi : x = i
          · exact Or.inl hxi
          · exact Or.inr (Finset.mem_singleton.mp (hj ▸ Finset.mem_erase.mpr ⟨hxi, hx⟩))
      · intro j _; rfl
    -- Double-count: q*q + 2 = ∑_i 1 = ∑_i ∑_{S ∋ i} lam S = ∑_S |S| * lam S = 2 * ∑_S lam S!
    have hdouble : q * q + 2 = 2 * ∑ S : ι, lam S := by
      calc q * q + 2 = ∑ _i : Fin (q * q + 2), 1 := by simp
        _ = ∑ i : Fin (q * q + 2), ∑ S ∈ Finset.univ.filter (fun S : ι => i ∈ S.1), lam S :=
            Finset.sum_congr rfl fun i _ => (hdeg' i).symm
        _ = ∑ S : ι, (Finset.univ.filter (fun i : Fin (q * q + 2) => i ∈ S.1)).card * lam S := by
            simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ = ∑ S : ι, 2 * lam S := by
            refine Finset.sum_congr rfl fun S _ => ?_
            have hf : Finset.univ.filter (fun i : Fin (q * q + 2) => i ∈ S.1) = S.1 := by ext x; simp
            rw [hf, S.2]
        _ = 2 * ∑ S : ι, lam S := by rw [Finset.mul_sum]
    rcases hQ_odd with ⟨m, hm⟩
    omega
  exact hcomm4 ((q * q + d - 2) - Bset.card) (d - Bset.card) (shortenedOp Bset e P) hrem_card hd_eq
    hP'_qmds (hP'_comm hP.comm)

/-- **Theorem 1(b) (part 2 — `6 ∤ q`, `d ≥ 5`)**:
No commuting-projector `((q^2 + d - 2, q^{q^2 - d}, d))_q` QMDS code exists when `6 ∤ q`
and `5 ≤ d ≤ q^2` (hence `n ≤ q^2 + d - 3`). -/
theorem commuting_length_bound_not_div6 {q d : ℕ} {B : UnitaryErrorBasis q}
    {P : Op (q * q + d - 2) q} (h6 : ¬ (6 ∣ q)) (hd5 : 5 ≤ d) (hdQ : d ≤ q * q)
    (hP : IsCommutingQMDS (q * q + d - 2) q d B P) : False := by
  have hdiv1 := commuting_boundary_steiner_div hd5 hdQ hP 1 le_rfl (by omega)
  have hdiv2 := commuting_boundary_steiner_div hd5 hdQ hP 2 (by omega) (by omega)
  -- j = 1: 2 ∣ C(q^2, 1) = q^2 => 2 ∣ q!
  simp only [Nat.add_sub_cancel, Nat.choose_one_right] at hdiv1
  have h2q : 2 ∣ q := by
    rw [← sq] at hdiv1; exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdiv1
  -- j = 2: 3 ∣ C(q^2 + 1, 2) = (q^2 + 1) * q^2 / 2 => 3 ∣ q^2 * (q^2 + 1) => 3 ∣ q!
  have hch2 : (q * q + 2 - 1).choose 2 * 2 = (q * q + 1) * (q * q) := by
    rw [show q * q + 2 - 1 = q * q + 1 by omega, Nat.choose_two_right, Nat.add_sub_cancel]
    have hev : Even ((q * q + 1) * (q * q)) := by
      rcases h2q with ⟨k, rfl⟩; exact ⟨(2 * k * (2 * k) + 1) * (2 * k * k), by ring⟩
    rcases hev with ⟨m, hm⟩
    omega
  have h3prod : 3 ∣ (q * q + 1) * (q * q) := by
    rw [← hch2]; exact dvd_mul_of_dvd_left hdiv2 2
  have h3q : 3 ∣ q := by
    rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp h3prod with h3a | h3b
    · -- 3 ∣ q^2 + 1 is impossible mod 3!
      exfalso
      have hmod : (q * q + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3a
      have hq3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hq3 with h | h | h <;>
        (rw [Nat.add_mod, Nat.mul_mod, h] at hmod; norm_num at hmod)
    · rw [← sq] at h3b; exact Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3b
  exact h6 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2q h3q)

/-- **Theorem 1(b) (part 3 — `6 ∣ q`, `d ≥ r_min + 2`)**:
If `6 ∣ q`, `r` is any prime dividing `q^2 - 1` (in particular the smallest prime factor
`r_min`, which satisfies `5 ≤ r_min ≤ q - 1`), and `r + 2 ≤ d ≤ q^2`, then no
commuting-projector `((q^2 + d - 2, q^{q^2 - d}, d))_q` QMDS code exists. -/
theorem commuting_length_bound_div6 {q d r : ℕ} {B : UnitaryErrorBasis q}
    {P : Op (q * q + d - 2) q} (h6 : 6 ∣ q) (hr_prime : Nat.Prime r)
    (hr_dvd : r ∣ q * q - 1) (hd_lo : r + 2 ≤ d) (hdQ : d ≤ q * q)
    (hP : IsCommutingQMDS (q * q + d - 2) q d B P) : False := by
  have hr5 : 5 ≤ r := by
    by_contra hlt
    have hr2 : 2 ≤ r := hr_prime.two_le
    interval_cases r
    · -- r = 2: 2 ∣ q and 2 ∣ q^2 - 1, impossible!
      rcases h6 with ⟨k, rfl⟩
      have hpos : 1 ≤ 6 * k * (6 * k) := by have := B.hq; nlinarith
      have h2a : 2 ∣ 6 * k * (6 * k) := ⟨3 * k * (6 * k), by ring⟩
      have h21 : 2 ∣ 1 := by
        rcases h2a with ⟨a, ha⟩; rcases hr_dvd with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
      omega
    · -- r = 3: 3 ∣ q and 3 ∣ q^2 - 1, impossible!
      rcases h6 with ⟨k, rfl⟩
      have hpos : 1 ≤ 6 * k * (6 * k) := by have := B.hq; nlinarith
      have h3a : 3 ∣ 6 * k * (6 * k) := ⟨2 * k * (6 * k), by ring⟩
      have h31 : 3 ∣ 1 := by
        rcases h3a with ⟨a, ha⟩; rcases hr_dvd with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
      omega
    · exact absurd hr_prime (by decide)
  have hdiv := commuting_boundary_steiner_div (by omega) hdQ hP (r - 1) (by omega) (by omega)
  rw [show r - 1 + 1 = r by omega] at hdiv
  -- Compute C(Q + r - 2, r - 1) * (r - 1)! = ∏_{i=0}^{r-2} (Q + i) ≡ (r - 1)! (mod r) since Q ≡ 1 (mod r)!
  -- Hence r ∣ (r - 1)!, contradicting Nat.Prime r!
  have hQ1 : q * q % r = 1 := by
    have hpos : 1 ≤ q * q := by have := B.hq; nlinarith
    rcases hr_dvd with ⟨m, hm⟩
    have hqq : q * q = m * r + 1 := by
      have : r * m = m * r := mul_comm r m
      omega
    rw [hqq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdesc : (q * q + (r - 1) - 1).descFactorial (r - 1) =
      (q * q + (r - 1) - 1).choose (r - 1) * (r - 1).factorial :=
    (Nat.descFactorial_eq_factorial_mul_choose _ _).trans (mul_comm _ _)
  have hdesc_mod : (q * q + (r - 1) - 1).descFactorial (r - 1) % r = (r - 1).factorial % r := by
    -- By induction on k ≤ r - 1: (Q + k - 1).descFactorial k ≡ k! (mod r) since Q ≡ 1 (mod r)!
    have hind : ∀ k : ℕ, (q * q + k - 1).descFactorial k % r = k.factorial % r := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hpos : 1 ≤ q * q := by have := B.hq; nlinarith
        rw [show q * q + (k + 1) - 1 = (q * q + k - 1) + 1 by omega,
          Nat.succ_descFactorial_succ, Nat.factorial_succ]
        rw [Nat.mul_mod, ih, ← Nat.mul_mod]
        conv_rhs => rw [Nat.mul_mod]
        conv_lhs => rw [Nat.mul_mod]
        congr 1
        rw [show q * q + k - 1 + 1 = q * q + k by omega, Nat.add_mod, hQ1, add_comm]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact hind (r - 1)
  have hr_dvd_fact : r ∣ (r - 1).factorial := by
    rw [Nat.dvd_iff_mod_eq_zero, ← hdesc_mod, hdesc, ← Nat.dvd_iff_mod_eq_zero]
    exact dvd_mul_of_dvd_left hdiv _
  have hprime_le : ∀ k : ℕ, r ∣ k.factorial → r ≤ k := by
    intro k; induction k with
    | zero => intro h; simp only [Nat.factorial_zero] at h; have := Nat.le_of_dvd (by norm_num) h; omega
    | succ k ih =>
      intro h; rw [Nat.factorial_succ] at h
      rcases hr_prime.dvd_mul.mp h with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos k) h1
      · exact (ih h2).trans (Nat.le_succ k)
  have hle : r ≤ r - 1 := hprime_le (r - 1) hr_dvd_fact
  omega

/-! ### Part 4b: Shared `d = 5, n = Q + 2` Ambient Unmatched-Projector Moments (All `q ≥ 3`) -/

/-- Ambient `d = 5, n = Q + 2` pair-error projector `E^{(a)}_{j, b} ⊗ I_a = H_{j, b} + E_{a, j, b}`. -/
def d5Ea {q : ℕ} (B : UnitaryErrorBasis q) (P : Op (q * q + 2) q)
    (a j b : Fin (q * q + 2)) : Op (q * q + 2) q :=
  exactErrorOp B {j, b} P + exactErrorOp B {a, j, b} P

/-- Ambient `d = 5, n = Q + 2` complementary projector `P_{\mathrm{rem}}^{(a)} ⊗ I_a`. -/
def d5PremA {q : ℕ} (B : UnitaryErrorBasis q) (P : Op (q * q + 2) q)
    (a : Fin (q * q + 2)) : Op (q * q + 2) q :=
  1 - liftedReduced {a} P -
    ∑ j ∈ Finset.univ.erase a, (exactErrorOp B {j} P + exactErrorOp B {a, j} P)

/-- Ambient `d = 5, n = Q + 2` unmatched-at-`j` projector `U^{(a)}_j ⊗ I_a`. -/
def d5Ua {q : ℕ} (B : UnitaryErrorBasis q) (P : Op (q * q + 2) q)
    (a j : Fin (q * q + 2)) : Op (q * q + 2) q :=
  d5PremA B P a - ∑ b ∈ (Finset.univ.erase a).erase j, d5Ea B P a j b

/-- Ambient `d = 5, n = Q + 2` total unmatched-vertex operator `T^{(a)} ⊗ I_a`. -/
def d5Ta {q : ℕ} (B : UnitaryErrorBasis q) (P : Op (q * q + 2) q)
    (a : Fin (q * q + 2)) : Op (q * q + 2) q :=
  ∑ j ∈ Finset.univ.erase a, d5Ua B P a j

/-- Shared `d = 5, n = Q + 2` moment and projector package (valid for every integer `q ≥ 3`,
without parity assumptions): proves all Hermiticity, idempotence, orthogonality, trace,
overlap, and `Π_Z`-trace identities for `d5PremA`, `d5Ea`, `d5Ua`, and `d5Ta`. -/
lemma d5_unmatched_moments {q : ℕ} {B : UnitaryErrorBasis q} {P : Op (q * q + 2) q}
    (hq3 : 3 ≤ q) (hP : IsQMDSCode (q * q + 2) q 5 B P) (a : Fin (q * q + 2)) :
    let Q := q * q
    let K := qmdsK (Q + 2) q 5
    (d5PremA B P a)ᴴ = d5PremA B P a ∧
    d5PremA B P a * d5PremA B P a = d5PremA B P a ∧
    (d5PremA B P a).trace = ((Q ^ 3 * (Q - 1) * K : ℕ) : ℂ) ∧
    (∀ j b : Fin (q * q + 2), j ≠ a → b ≠ a → j ≠ b →
      (d5Ea B P a j b)ᴴ = d5Ea B P a j b ∧
      d5Ea B P a j b * d5Ea B P a j b = d5Ea B P a j b ∧
      d5Ea B P a j b * d5PremA B P a = d5Ea B P a j b ∧
      (d5Ea B P a j b).trace = ((Q * (Q - 1) ^ 2 * K : ℕ) : ℂ)) ∧
    (∀ j b c : Fin (q * q + 2), j ≠ a → b ≠ a → c ≠ a → j ≠ b → j ≠ c → b ≠ c →
      d5Ea B P a j b * d5Ea B P a j c = 0) ∧
    (∀ j b k c : Fin (q * q + 2), j ≠ a → b ≠ a → k ≠ a → c ≠ a → j ≠ b → k ≠ c →
      Disjoint ({j, b} : Finset (Fin (q * q + 2))) {k, c} →
      (d5Ea B P a j b * d5Ea B P a k c).trace = ((Q * (Q - 1) * K : ℕ) : ℂ)) ∧
    (∀ j : Fin (q * q + 2), j ≠ a →
      (d5Ua B P a j)ᴴ = d5Ua B P a j ∧
      d5Ua B P a j * d5Ua B P a j = d5Ua B P a j ∧
      d5Ua B P a j * d5PremA B P a = d5Ua B P a j ∧
      (d5Ua B P a j).trace = ((Q ^ 2 * (Q - 1) * K : ℕ) : ℂ)) ∧
    (∀ j k : Fin (q * q + 2), j ≠ a → k ≠ a → j ≠ k →
      (d5Ua B P a j * d5Ua B P a k).trace = ((Q * (Q - 1) * K : ℕ) : ℂ)) ∧
    (d5Ta B P a).trace = (((Q + 1) * Q ^ 2 * (Q - 1) * K : ℕ) : ℂ) ∧
    (d5Ta B P a * d5Ta B P a).trace = ((2 * (Q + 1) * Q ^ 2 * (Q - 1) * K : ℕ) : ℂ) ∧
    (∀ Z : Finset (Fin (q * q + 2)), Z.card = 3 → a ∉ Z →
      (d5PremA B P a * liftedReduced Z P).trace = ((Q ^ 2 * (Q - 1) * K : ℕ) : ℂ) ∧
      (d5Ta B P a * liftedReduced Z P).trace = (((Q + 1) * Q * (Q - 1) * K : ℕ) : ℂ)) := by
  intro Q K
  have hQ9 : 9 ≤ Q := by dsimp [Q]; nlinarith
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hKpos : 0 < K := qmdsK_pos B.hq
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hKpos
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have hsubQ : ((Q - 1 : ℕ) : ℂ) = (Q : ℂ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hqn : (q : ℂ) ^ (Q + 2) = (Q : ℂ) ^ 4 * (K : ℂ) := by
    simp only [K, qmdsK, Q]
    have hexp : q * q + 2 = 8 + (q * q + 2 + 2 - 2 * 5) := by omega
    conv_lhs => rw [hexp, pow_add]
    push_cast; rw [show (q : ℂ) * (q : ℂ) = (q : ℂ) ^ 2 by ring, ← pow_mul]
  have hE_proj : ∀ S : Finset (Fin (q * q + 2)), S.card ≤ 4 →
      (exactErrorOp B S P)ᴴ = exactErrorOp B S P ∧
      exactErrorOp B S P * exactErrorOp B S P = exactErrorOp B S P ∧
      (exactErrorOp B S P).trace = ((K * (Q - 1) ^ S.card : ℕ) : ℂ) := fun S hS =>
    exactErrorOp_proj hP hS
  have hPia : liftedReduced {a} P = P + exactErrorOp B {a} P := by
    rw [liftedReduced_eq_sum_exactErrorOp B {a} P]
    have hpow : ({a} : Finset (Fin (q * q + 2))).powerset = {∅, {a}} := by
      ext S; simp [Finset.subset_singleton_iff]
    rw [hpow, Finset.sum_pair (by simp), exactErrorOp_empty]
  -- S0 := P + G_a + ∑_{j ≠ a} (G_j + H_{a, j}) is a Hermitian projector!
  set Dj : Fin (q * q + 2) → Op (q * q + 2) q := fun j => exactErrorOp B {j} P + exactErrorOp B {a, j} P
  have hDj : ∀ j ≠ a, (Dj j)ᴴ = Dj j ∧ Dj j * Dj j = Dj j ∧
      (Dj j).trace = ((Q * (Q - 1) * K : ℕ) : ℂ) := by
    intro j hja
    have h1 := hE_proj {j} (by simp)
    have h2 := hE_proj {a, j} (by rw [Finset.card_pair hja.symm]; omega)
    have horth12 : exactErrorOp B {j} P * exactErrorOp B {a, j} P = 0 :=
      exactErrorOp_mul_eq_zero hP ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair hja.symm]; simp))
        (fun h => by have := congr_arg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hja.symm] at this; omega)
    have horth21 : exactErrorOp B {a, j} P * exactErrorOp B {j} P = 0 := by
      have := congr_arg Matrix.conjTranspose horth12
      simpa [Matrix.conjTranspose_mul, h1.1, h2.1] using this
    refine ⟨by simp [Dj, Matrix.conjTranspose_add, h1.1, h2.1], ?_, ?_⟩
    · dsimp only [Dj]; simp only [Matrix.add_mul, Matrix.mul_add, h1.2.1, h2.2.1, horth12, horth21, add_zero, zero_add]
    · simp only [Dj, Matrix.trace_add, h1.2.2, h2.2.2, Finset.card_singleton, Finset.card_pair hja.symm]
      dsimp only [K, Q]; push_cast; rw [show ((q * q - 1 : ℕ) : ℂ) = (q : ℂ) * (q : ℂ) - 1 by
        rw [Nat.cast_sub (by nlinarith [B.hq])]; push_cast; rfl]; ring
  have hDj_orth : ∀ j k, j ≠ a → k ≠ a → j ≠ k → Dj j * Dj k = 0 := by
    intro j k hja hka hjk
    have hzero : ∀ U V : Finset (Fin (q * q + 2)), (U = {j} ∨ U = {a, j}) → (V = {k} ∨ V = {a, k}) →
        exactErrorOp B U P * exactErrorOp B V P = 0 := by
      intro U V hU hV
      have hcard : (U ∪ V).card ≤ 4 := by
        have hsub : U ∪ V ⊆ {a, j, k} := by
          intro x hx; rcases Finset.mem_union.mp hx with hx | hx
          · rcases hU with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;> tauto
          · rcases hV with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;> tauto
        exact (Finset.card_le_card hsub).trans (Finset.card_le_three.trans (by omega))
      have hne : U ≠ V := by
        intro heq
        have hjV : j ∈ V := heq ▸ (by rcases hU with rfl | rfl <;> simp)
        rcases hV with rfl | rfl
        · exact hjk (Finset.mem_singleton.mp hjV)
        · rcases Finset.mem_insert.mp hjV with hja' | hjk'
          · exact hja hja'
          · exact hjk (Finset.mem_singleton.mp hjk')
      exact exactErrorOp_mul_eq_zero hP hcard hne
    simp only [Dj, Matrix.add_mul, Matrix.mul_add,
      hzero _ _ (Or.inl rfl) (Or.inl rfl), hzero _ _ (Or.inl rfl) (Or.inr rfl),
      hzero _ _ (Or.inr rfl) (Or.inl rfl), hzero _ _ (Or.inr rfl) (Or.inr rfl), add_zero]
  have hPia_Dj : ∀ j ≠ a, liftedReduced {a} P * Dj j = 0 := by
    intro j hja
    rw [hPia]
    have hzero : ∀ U V : Finset (Fin (q * q + 2)), (U = ∅ ∨ U = {a}) → (V = {j} ∨ V = {a, j}) →
        exactErrorOp B U P * exactErrorOp B V P = 0 := by
      intro U V hU hV
      have hcard : (U ∪ V).card ≤ 4 := by
        have hsub : U ∪ V ⊆ {a, j} := by
          intro x hx; rcases Finset.mem_union.mp hx with hx | hx
          · rcases hU with rfl | rfl <;> simp_all
          · rcases hV with rfl | rfl <;> simp_all
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_pair hja.symm]; omega)
      have hne : U ≠ V := by
        intro heq
        have hjU : j ∈ U := heq.symm ▸ (by rcases hV with rfl | rfl <;> simp)
        rcases hU with rfl | rfl
        · exact Finset.notMem_empty j hjU
        · exact hja (Finset.mem_singleton.mp hjU)
      exact exactErrorOp_mul_eq_zero hP hcard hne
    have h01 : P * exactErrorOp B {j} P = 0 := P_mul_exactErrorOp_eq_zero hP (by simp) (by simp)
    have h02 : P * exactErrorOp B {a, j} P = 0 :=
      P_mul_exactErrorOp_eq_zero hP (by rw [Finset.card_pair hja.symm]; omega) (by simp)
    simp only [Dj, Matrix.add_mul, Matrix.mul_add, h01, h02,
      hzero _ _ (Or.inr rfl) (Or.inl rfl), hzero _ _ (Or.inr rfl) (Or.inr rfl), add_zero]
  have hPia_proj := qmds_twirl_proj hP {a} (by simp)
  set S0 : Op (q * q + 2) q := liftedReduced {a} P + ∑ j ∈ Finset.univ.erase a, Dj j
  have hPrem_eq : d5PremA B P a = 1 - S0 := by simp [d5PremA, S0, Dj, sub_sub]
  have hS0H : S0ᴴ = S0 := by
    simp only [S0, Matrix.conjTranspose_add, hPia_proj.1, Matrix.conjTranspose_sum]
    congr 1; exact Finset.sum_congr rfl fun j hj => (hDj j (Finset.ne_of_mem_erase hj)).1
  have hS0I : S0 * S0 = S0 := by
    simp only [S0, Matrix.add_mul, Matrix.mul_add, hPia_proj.2.1, Finset.mul_sum, Finset.sum_mul]
    have h1 : ∑ j ∈ Finset.univ.erase a, liftedReduced {a} P * Dj j = 0 :=
      Finset.sum_eq_zero fun j hj => hPia_Dj j (Finset.ne_of_mem_erase hj)
    have h2 : ∑ j ∈ Finset.univ.erase a, Dj j * liftedReduced {a} P = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have := congr_arg Matrix.conjTranspose (hPia_Dj j (Finset.ne_of_mem_erase hj))
        simpa [Matrix.conjTranspose_mul, hPia_proj.1, (hDj j (Finset.ne_of_mem_erase hj)).1] using this
    have h3 : ∑ j ∈ Finset.univ.erase a, ∑ k ∈ Finset.univ.erase a, Dj j * Dj k =
        ∑ j ∈ Finset.univ.erase a, Dj j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_eq_single j]
      · exact (hDj j (Finset.ne_of_mem_erase hj)).2.1
      · intro k hk hkj; exact hDj_orth j k (Finset.ne_of_mem_erase hj) (Finset.ne_of_mem_erase hk) hkj.symm
      · intro h; exact absurd hj h
    rw [Finset.sum_add_distrib, h1, h2, Finset.sum_comm, h3, add_zero, zero_add]
  have hPremH : (d5PremA B P a)ᴴ = d5PremA B P a := by
    rw [hPrem_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS0H]
  have hPremI : d5PremA B P a * d5PremA B P a = d5PremA B P a := by
    rw [hPrem_eq]; exact one_sub_idem hS0I
  have hPremTr : (d5PremA B P a).trace = ((Q ^ 3 * (Q - 1) * K : ℕ) : ℂ) := by
    rw [hPrem_eq, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_add, Matrix.trace_sum, hPia_proj.2.2]
    have hcard1 : Fintype.card (QConfig (q * q + 2) q) = q ^ (Q + 2) := by simp [QConfig, Q]
    rw [hcard1, Nat.cast_pow, hqn, Finset.card_singleton, pow_one]
    rw [Finset.sum_congr rfl fun j hj => (hDj j (Finset.ne_of_mem_erase hj)).2.2,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp only [K, Q]; push_cast; rw [show ((q * q - 1 : ℕ) : ℂ) = (q : ℂ) * (q : ℂ) - 1 by
      rw [Nat.cast_sub (by nlinarith [B.hq])]; push_cast; rfl]; ring
  -- Ea properties
  have hEa_props : ∀ j b : Fin (q * q + 2), j ≠ a → b ≠ a → j ≠ b →
      (d5Ea B P a j b)ᴴ = d5Ea B P a j b ∧
      d5Ea B P a j b * d5Ea B P a j b = d5Ea B P a j b ∧
      d5Ea B P a j b * d5PremA B P a = d5Ea B P a j b ∧
      (d5Ea B P a j b).trace = ((Q * (Q - 1) ^ 2 * K : ℕ) : ℂ) := by
    intro j b hja hba hjb
    have hcard2 : ({j, b} : Finset (Fin (q * q + 2))).card = 2 := Finset.card_pair hjb
    have hcard3 : ({a, j, b} : Finset (Fin (q * q + 2))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hja.symm, hba.symm]), hcard2]
    have h1 := hE_proj {j, b} (by omega)
    have h2 := hE_proj {a, j, b} (by omega)
    have horth12 : exactErrorOp B {j, b} P * exactErrorOp B {a, j, b} P = 0 :=
      exactErrorOp_mul_eq_zero hP
        (by
          have hu : ({j, b} : Finset (Fin (q * q + 2))) ∪ {a, j, b} = {a, j, b} := by ext x; simp
          rw [hu, hcard3]; omega)
        (fun h => by have := congr_arg Finset.card h; rw [hcard2, hcard3] at this; omega)
    have horth21 : exactErrorOp B {a, j, b} P * exactErrorOp B {j, b} P = 0 := by
      have := congr_arg Matrix.conjTranspose horth12
      simpa [Matrix.conjTranspose_mul, h1.1, h2.1] using this
    have hEaS0 : d5Ea B P a j b * S0 = 0 := by
      have hzero : ∀ U V : Finset (Fin (q * q + 2)), (U = {j, b} ∨ U = {a, j, b}) →
          (V = ∅ ∨ V = {a} ∨ ∃ k ≠ a, V = {k} ∨ V = {a, k}) →
          exactErrorOp B U P * exactErrorOp B V P = 0 := by
        intro U V hU hV
        have hUcard : U.card ≤ 3 := by rcases hU with rfl | rfl <;> omega
        have hne : U ≠ V := by
          intro heq
          rcases hV with rfl | rfl | ⟨k, hka, rfl | rfl⟩
          · rcases hU with rfl | rfl <;> simp at heq
          · have := congr_arg Finset.card heq; rw [Finset.card_singleton] at this; rcases hU with rfl | rfl <;> omega
          · have := congr_arg Finset.card heq; rw [Finset.card_singleton] at this; rcases hU with rfl | rfl <;> omega
          · rcases hU with rfl | rfl
            · have : a ∈ ({j, b} : Finset (Fin (q * q + 2))) := heq ▸ Finset.mem_insert_self a _
              simp [hja.symm, hba.symm] at this
            · have := congr_arg Finset.card heq; rw [hcard3, Finset.card_pair hka.symm] at this; omega
        have hUV : (U ∪ V).card ≤ 4 := by
          rcases hV with rfl | rfl | ⟨k, hka, rfl | rfl⟩
          · simpa using hUcard.trans (by omega)
          · have hsub : U ∪ {a} ⊆ {a, j, b} := by
              intro x hx; rcases Finset.mem_union.mp hx with hx | hx
              · rcases hU with rfl | rfl <;> simp_all
              · simp [Finset.mem_singleton.mp hx]
            exact (Finset.card_le_card hsub).trans (by rw [hcard3]; omega)
          · exact (Finset.card_union_le _ _).trans (by rw [Finset.card_singleton]; omega)
          · have hsub : U ∪ {a, k} ⊆ {a, j, b, k} := by
              intro x hx; rcases Finset.mem_union.mp hx with hx | hx
              · rcases hU with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;> tauto
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
            exact (Finset.card_le_card hsub).trans Finset.card_le_four
        exact exactErrorOp_mul_eq_zero hP hUV hne
      simp only [S0, hPia, d5Ea, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Dj]
      have hA : exactErrorOp B {j, b} P * P = 0 := exactErrorOp_mul_P_eq_zero hP (by omega) (by simp)
      have hB : exactErrorOp B {j, b} P * exactErrorOp B {a} P = 0 := hzero _ _ (Or.inl rfl) (Or.inr (Or.inl rfl))
      have hC : exactErrorOp B {a, j, b} P * P = 0 := exactErrorOp_mul_P_eq_zero hP (by omega) (by simp)
      have hD : exactErrorOp B {a, j, b} P * exactErrorOp B {a} P = 0 := hzero _ _ (Or.inr rfl) (Or.inr (Or.inl rfl))
      have hEall : ∑ k ∈ Finset.univ.erase a,
          (exactErrorOp B {j, b} P * exactErrorOp B {k} P + exactErrorOp B {a, j, b} P * exactErrorOp B {k} P +
          (exactErrorOp B {j, b} P * exactErrorOp B {a, k} P + exactErrorOp B {a, j, b} P * exactErrorOp B {a, k} P)) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [hzero _ _ (Or.inl rfl) (Or.inr (Or.inr ⟨k, Finset.ne_of_mem_erase hk, Or.inl rfl⟩)),
              hzero _ _ (Or.inr rfl) (Or.inr (Or.inr ⟨k, Finset.ne_of_mem_erase hk, Or.inl rfl⟩)),
              hzero _ _ (Or.inl rfl) (Or.inr (Or.inr ⟨k, Finset.ne_of_mem_erase hk, Or.inr rfl⟩)),
              hzero _ _ (Or.inr rfl) (Or.inr (Or.inr ⟨k, Finset.ne_of_mem_erase hk, Or.inr rfl⟩))]; abel
      rw [hA, hB, hC, hD, hEall]; abel
    refine ⟨by simp [d5Ea, Matrix.conjTranspose_add, h1.1, h2.1], ?_, ?_, ?_⟩
    · dsimp only [d5Ea]; simp only [Matrix.add_mul, Matrix.mul_add, h1.2.1, h2.2.1, horth12, horth21, add_zero, zero_add]
    · rw [hPrem_eq, Matrix.mul_sub, Matrix.mul_one, hEaS0, sub_zero]
    · simp only [d5Ea, Matrix.trace_add, h1.2.2, h2.2.2, hcard2, hcard3]
      dsimp only [K, Q]; push_cast; rw [show ((q * q - 1 : ℕ) : ℂ) = (q : ℂ) * (q : ℂ) - 1 by
        rw [Nat.cast_sub (by nlinarith [B.hq])]; push_cast; rfl]; ring
  -- Ea orthogonality when sharing a vertex j
  have hEa_orth : ∀ j b c : Fin (q * q + 2), j ≠ a → b ≠ a → c ≠ a → j ≠ b → j ≠ c → b ≠ c →
      d5Ea B P a j b * d5Ea B P a j c = 0 := by
    intro j b c hja hba hca hjb hjc hbc
    have hzero : ∀ U V : Finset (Fin (q * q + 2)), (U = {j, b} ∨ U = {a, j, b}) →
        (V = {j, c} ∨ V = {a, j, c}) → exactErrorOp B U P * exactErrorOp B V P = 0 := by
      intro U V hU hV
      have hcard : (U ∪ V).card ≤ 4 := by
        have hsub : U ∪ V ⊆ {a, j, b, c} := by
          intro x hx; rcases Finset.mem_union.mp hx with hx | hx
          · rcases hU with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;> tauto
          · rcases hV with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;> tauto
        exact (Finset.card_le_card hsub).trans Finset.card_le_four
      have hne : U ≠ V := by
        intro heq
        have hbV : b ∈ V := heq ▸ (by rcases hU with rfl | rfl <;> simp)
        rcases hV with rfl | rfl <;> simp [hba, hjb.symm, hbc] at hbV
      exact exactErrorOp_mul_eq_zero hP hcard hne
    simp only [d5Ea, Matrix.add_mul, Matrix.mul_add,
      hzero _ _ (Or.inl rfl) (Or.inl rfl), hzero _ _ (Or.inl rfl) (Or.inr rfl),
      hzero _ _ (Or.inr rfl) (Or.inl rfl), hzero _ _ (Or.inr rfl) (Or.inr rfl), add_zero]
  -- Disjoint Ea overlap trace
  have hEa_disj_tr : ∀ (j b k c : Fin (q * q + 2)),
      j ≠ a → b ≠ a → k ≠ a → c ≠ a → j ≠ b → k ≠ c →
      Disjoint ({j, b} : Finset (Fin (q * q + 2))) {k, c} →
      (d5Ea B P a j b * d5Ea B P a k c).trace = ((Q * (Q - 1) * K : ℕ) : ℂ) := by
    intro j b k c hja hba hka hca hjb hkc hdisj
    set Z₁ : Finset (Fin (q * q + 2)) := {a, j, b}
    set Z₂ : Finset (Fin (q * q + 2)) := {a, k, c}
    have hZ₁ : Z₁.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hja.symm, hba.symm]), Finset.card_pair hjb]
    have hZ₂ : Z₂.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hka.symm, hca.symm]), Finset.card_pair hkc]
    have hU5 : (Z₁ ∪ Z₂).card = 5 := by
      have h1 : Z₁ ∪ Z₂ = insert a ({j, b} ∪ {k, c}) := by ext x; simp [Z₁, Z₂]; tauto
      rw [h1, Finset.card_insert_of_notMem (by simp [hja.symm, hba.symm, hka.symm, hca.symm]),
        Finset.card_union_of_disjoint hdisj, Finset.card_pair hjb, Finset.card_pair hkc]
    have hPitr := trace_liftedReduced_mul_of_union_ge hP Z₁ Z₂ (by omega)
    rw [hZ₁, hZ₂, hqn] at hPitr
    have hPi_val : (liftedReduced Z₁ P * liftedReduced Z₂ P).trace = (Q : ℂ) ^ 2 * (K : ℂ) := by
      rw [hPitr]; field_simp [hK0, hQ0]; dsimp only [K, Q]; push_cast; ring
    have hprod : liftedReduced Z₁ P * liftedReduced Z₂ P =
        P + exactErrorOp B {a} P + d5Ea B P a j b * d5Ea B P a k c := by
      rw [liftedReduced_eq_sum_exactErrorOp B Z₁ P, liftedReduced_eq_sum_exactErrorOp B Z₂ P,
        Finset.sum_mul]
      have hpair_zero : ∀ U ∈ Z₁.powerset, ∀ V ∈ Z₂.powerset,
          ¬((U = ∅ ∧ V = ∅) ∨ (U = {a} ∧ V = {a}) ∨
            ((U = {j, b} ∨ U = Z₁) ∧ (V = {k, c} ∨ V = Z₂))) →
          exactErrorOp B U P * exactErrorOp B V P = 0 := by
        intro U hU V hV hnot
        have hUsub : U ⊆ Z₁ := Finset.mem_powerset.mp hU
        have hVsub : V ⊆ Z₂ := Finset.mem_powerset.mp hV
        have hUV_ne : U ≠ V := by
          intro heq; subst heq
          have hUsubI : U ⊆ {a} := by
            intro x hx
            have h1 := hUsub hx; have h2 := hVsub hx
            simp only [Z₁, Z₂, Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | h1'
            · exact Finset.mem_singleton_self _
            · rcases h2 with rfl | h2'
              · exact Finset.mem_singleton_self _
              · exact absurd (by simp [h2'] : x ∈ ({k, c} : Finset (Fin (q * q + 2))))
                  (Finset.disjoint_left.mp hdisj (by simp [h1'] : x ∈ ({j, b} : Finset (Fin (q * q + 2)))))
          rcases Finset.subset_singleton_iff.mp hUsubI with rfl | rfl
          · exact hnot (Or.inl ⟨rfl, rfl⟩)
          · exact hnot (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hUV_le : (U ∪ V).card ≤ 4 := by
          by_contra hgt
          have hsub5 : U ∪ V ⊆ Z₁ ∪ Z₂ := Finset.union_subset_union hUsub hVsub
          have heq5 : U ∪ V = Z₁ ∪ Z₂ := Finset.eq_of_subset_of_card_le hsub5 (by omega)
          have hjU : j ∈ U := by
            have : j ∈ U ∪ V := heq5 ▸ Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self j _))
            exact (Finset.mem_union.mp this).resolve_right fun h => by
              have := hVsub h; simp only [Z₂, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | h'
              · exact hja rfl
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self j _) (by simp [h'])
          have hbU : b ∈ U := by
            have : b ∈ U ∪ V := heq5 ▸ Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
            exact (Finset.mem_union.mp this).resolve_right fun h => by
              have := hVsub h; simp only [Z₂, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | h'
              · exact hba rfl
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) (by simp [h'])
          have hkV : k ∈ V := by
            have : k ∈ U ∪ V := heq5 ▸ Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self k _))
            exact (Finset.mem_union.mp this).resolve_left fun h => by
              have := hUsub h; simp only [Z₁, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | h'
              · exact hka rfl
              · exact Finset.disjoint_left.mp hdisj (by simp [h']) (Finset.mem_insert_self k _)
          have hcV : c ∈ V := by
            have : c ∈ U ∪ V := heq5 ▸ Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
            exact (Finset.mem_union.mp this).resolve_left fun h => by
              have := hUsub h; simp only [Z₁, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | h'
              · exact hca rfl
              · exact Finset.disjoint_left.mp hdisj (by simp [h']) (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
          have hU_or : U = {j, b} ∨ U = Z₁ := by
            by_cases haU : a ∈ U
            · right; ext x; exact ⟨fun hx => hUsub hx, fun hx => by
                simp only [Z₁, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> assumption⟩
            · left; ext x; exact ⟨fun hx => by
                have := hUsub hx; simp only [Z₁, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | h'
                · exact absurd hx haU
                · simp [h'],
                fun hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption⟩
          have hV_or : V = {k, c} ∨ V = Z₂ := by
            by_cases haV : a ∈ V
            · right; ext x; exact ⟨fun hx => hVsub hx, fun hx => by
                simp only [Z₂, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> assumption⟩
            · left; ext x; exact ⟨fun hx => by
                have := hVsub hx; simp only [Z₂, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | h'
                · exact absurd hx haV
                · simp [h'],
                fun hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption⟩
          exact hnot (Or.inr (Or.inr ⟨hU_or, hV_or⟩))
        exact exactErrorOp_mul_eq_zero hP hUV_le hUV_ne
      have hkeep1 : ({∅, {a}, {j, b}, Z₁} : Finset (Finset (Fin (q * q + 2)))) ⊆ Z₁.powerset := by
        intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl | rfl | rfl <;> simp [Finset.mem_powerset, Z₁]
      have hsum_red : ∀ U ∈ Z₁.powerset,
          exactErrorOp B U P * ∑ V ∈ Z₂.powerset, exactErrorOp B V P =
          if U = ∅ then P
          else if U = {a} then exactErrorOp B {a} P
          else if U = {j, b} ∨ U = Z₁ then exactErrorOp B U P * d5Ea B P a k c
          else 0 := by
        intro U hU
        rw [Finset.mul_sum]
        by_cases hU0 : U = ∅
        · rw [if_pos hU0, Finset.sum_eq_single ∅]
          · rw [hU0, exactErrorOp_empty, hP.idem]
          · intro V hV hVne; exact hpair_zero U hU V hV (by simp [hU0, hVne, Z₁, (Finset.insert_ne_empty _ _).symm])
          · intro h; exact absurd (Finset.empty_mem_powerset _) h
        · rw [if_neg hU0]
          by_cases hUa : U = {a}
          · rw [if_pos hUa, Finset.sum_eq_single {a}]
            · rw [hUa]; exact (hE_proj {a} (by simp)).2.1
            · intro V hV hVne
              have hne1 : ({a} : Finset (Fin (q * q + 2))) ≠ {j, b} := fun h => by
                have := congr_arg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hjb] at this; omega
              have hne2 : ({a} : Finset (Fin (q * q + 2))) ≠ Z₁ := fun h => by
                have := congr_arg Finset.card h; rw [Finset.card_singleton, hZ₁] at this; omega
              exact hpair_zero U hU V hV (by simp [hUa, hVne, hne1, hne2])
            · intro h; exact absurd (Finset.mem_powerset.mpr (by intro x hx; simp [Finset.mem_singleton.mp hx, Z₂])) h
          · rw [if_neg hUa]
            by_cases hUjb : U = {j, b} ∨ U = Z₁
            · rw [if_pos hUjb]
              have hsub : ({{k, c}, Z₂} : Finset (Finset (Fin (q * q + 2)))) ⊆ Z₂.powerset := by
                intro V hV; simp only [Finset.mem_insert, Finset.mem_singleton] at hV
                rcases hV with rfl | rfl
                · exact Finset.mem_powerset.mpr fun x hx => Finset.mem_insert_of_mem hx
                · exact Finset.mem_powerset.mpr le_rfl
              rw [← Finset.sum_subset hsub]
              · have hne_k : ({k, c} : Finset (Fin (q * q + 2))) ≠ Z₂ := fun h => by
                  have := congr_arg Finset.card h; rw [Finset.card_pair hkc, hZ₂] at this; omega
                rw [Finset.sum_pair hne_k, ← Matrix.mul_add]; rfl
              · intro V hV hnot
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                exact hpair_zero U hU V hV (by simp [hU0, hUa, hnot.1, hnot.2])
            · rw [if_neg hUjb]
              refine Finset.sum_eq_zero fun V hV => hpair_zero U hU V hV (by simp [hU0, hUa, hUjb])
      rw [Finset.sum_congr rfl hsum_red, ← Finset.sum_subset hkeep1]
      · have hne1 : (∅ : Finset (Fin (q * q + 2))) ∉ ({{a}, {j, b}, Z₁} : Finset (Finset (Fin (q * q + 2)))) := by
          simp [Z₁, (Finset.insert_ne_empty _ _).symm]
        have hne2 : ({a} : Finset (Fin (q * q + 2))) ∉ ({{j, b}, Z₁} : Finset (Finset (Fin (q * q + 2)))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => by have := congr_arg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hjb] at this; omega,
            fun h => by have := congr_arg Finset.card h; rw [Finset.card_singleton, hZ₁] at this; omega⟩
        have hne3 : ({j, b} : Finset (Fin (q * q + 2))) ∉ ({Z₁} : Finset (Finset (Fin (q * q + 2)))) := by
          simp only [Finset.mem_singleton]; intro h
          have := congr_arg Finset.card h; rw [Finset.card_pair hjb, hZ₁] at this; omega
        have hne_jb0 : ({j, b} : Finset (Fin (q * q + 2))) ≠ ∅ := by simp
        have hne_jba : ({j, b} : Finset (Fin (q * q + 2))) ≠ {a} := fun h => by
          have := congr_arg Finset.card h; rw [Finset.card_pair hjb, Finset.card_singleton] at this; omega
        have hne_Z10 : Z₁ ≠ ∅ := by simp [Z₁]
        have hne_Z1a : Z₁ ≠ {a} := fun h => by
          have := congr_arg Finset.card h; rw [hZ₁, Finset.card_singleton] at this; omega
        rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_singleton]
        simp only [ite_true, Finset.singleton_ne_empty, hne_jb0, hne_jba, hne_Z10, hne_Z1a, ite_false, or_true, true_or]
        have hadd : exactErrorOp B {j, b} P * d5Ea B P a k c + exactErrorOp B Z₁ P * d5Ea B P a k c =
            d5Ea B P a j b * d5Ea B P a k c := by rw [← Matrix.add_mul]; rfl
        rw [show P + (exactErrorOp B {a} P + (exactErrorOp B {j, b} P * d5Ea B P a k c + exactErrorOp B Z₁ P * d5Ea B P a k c)) =
          P + exactErrorOp B {a} P + (exactErrorOp B {j, b} P * d5Ea B P a k c + exactErrorOp B Z₁ P * d5Ea B P a k c) by abel, hadd]
      · intro U _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
    rw [hprod, Matrix.trace_add, Matrix.trace_add, hP.trace_eq, (hE_proj {a} (by simp)).2.2] at hPi_val
    have hK_eq : ((q ^ (Q + 2 + 2 - 2 * 5) : ℕ) : ℂ) = (K : ℂ) := rfl
    rw [hK_eq, Finset.card_singleton, pow_one] at hPi_val
    push_cast at hPi_val ⊢; rw [hsubQ] at hPi_val ⊢
    linear_combination hPi_val
  -- Ua properties
  have hUa_props : ∀ j : Fin (q * q + 2), j ≠ a →
      (d5Ua B P a j)ᴴ = d5Ua B P a j ∧
      d5Ua B P a j * d5Ua B P a j = d5Ua B P a j ∧
      d5Ua B P a j * d5PremA B P a = d5Ua B P a j ∧
      (d5Ua B P a j).trace = ((Q ^ 2 * (Q - 1) * K : ℕ) : ℂ) := by
    intro j hja
    set Sj : Op (q * q + 2) q := ∑ b ∈ (Finset.univ.erase a).erase j, d5Ea B P a j b
    have hSjH : Sjᴴ = Sj := by
      simp only [Sj, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun b hb =>
        (hEa_props j b hja (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb).symm).1
    have hSjI : Sj * Sj = Sj := by
      simp only [Sj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single b]
      · exact (hEa_props j b hja (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb).symm).2.1
      · intro c hc hcb
        exact hEa_orth j b c hja (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb))
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc))
          (Finset.ne_of_mem_erase hb).symm (Finset.ne_of_mem_erase hc).symm hcb.symm
      · intro h; exact absurd hb h
    have hSjP : Sj * d5PremA B P a = Sj := by
      simp only [Sj, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b hb =>
        (hEa_props j b hja (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb).symm).2.2.1
    have hPSj : d5PremA B P a * Sj = Sj := by
      have := congr_arg Matrix.conjTranspose hSjP
      simpa [Matrix.conjTranspose_mul, hPremH, hSjH] using this
    refine ⟨by simp [d5Ua, Sj, Matrix.conjTranspose_sub, hPremH, hSjH], ?_, ?_, ?_⟩
    · simp only [d5Ua, Sj, Matrix.sub_mul, Matrix.mul_sub, hPremI, hSjP, hPSj, hSjI]; abel
    · simp only [d5Ua, Sj, Matrix.sub_mul, hPremI, hSjP]
    · simp only [d5Ua, Matrix.trace_sub, hPremTr, Matrix.trace_sum]
      rw [Finset.sum_congr rfl fun b hb =>
        (hEa_props j b hja (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb).symm).2.2.2,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [Q]; push_cast; rw [show ((q * q - 1 : ℕ) : ℂ) = (q : ℂ) * (q : ℂ) - 1 by
        rw [Nat.cast_sub (by nlinarith [B.hq])]; push_cast; rfl]; ring
  -- Overlap Tr(Ua j * Ua k) = Q (Q - 1) K for j ≠ k!
  have hUa_overlap : ∀ j k : Fin (q * q + 2), j ≠ a → k ≠ a → j ≠ k →
      (d5Ua B P a j * d5Ua B P a k).trace = ((Q * (Q - 1) * K : ℕ) : ℂ) := by
    intro j k hja hka hjk
    set Sj : Op (q * q + 2) q := ∑ b ∈ (Finset.univ.erase a).erase j, d5Ea B P a j b
    set Sk : Op (q * q + 2) q := ∑ c ∈ (Finset.univ.erase a).erase k, d5Ea B P a k c
    have hSjP : Sj * d5PremA B P a = Sj := by
      simp only [Sj, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b hb =>
        (hEa_props j b hja (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb).symm).2.2.1
    have hPSk : d5PremA B P a * Sk = Sk := by
      have hSkP : Sk * d5PremA B P a = Sk := by
        simp only [Sk, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c hc =>
          (hEa_props k c hka (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc).symm).2.2.1
      have hSkH : Skᴴ = Sk := by
        simp only [Sk, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun c hc =>
          (hEa_props k c hka (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc).symm).1
      have := congr_arg Matrix.conjTranspose hSkP
      simpa [Matrix.conjTranspose_mul, hPremH, hSkH] using this
    have hexp : d5Ua B P a j * d5Ua B P a k = d5PremA B P a - Sj - Sk + Sj * Sk := by
      simp only [d5Ua, Sj, Sk, Matrix.sub_mul, Matrix.mul_sub, hPremI, hSjP, hPSk]; abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hPremTr]
    have htrSj : Sj.trace = ((Q * Q * (Q - 1) ^ 2 * K : ℕ) : ℂ) := by
      simp only [Sj, Matrix.trace_sum]
      rw [Finset.sum_congr rfl fun b hb =>
        (hEa_props j b hja (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb).symm).2.2.2,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [Q]; push_cast; ring
    have htrSk : Sk.trace = ((Q * Q * (Q - 1) ^ 2 * K : ℕ) : ℂ) := by
      simp only [Sk, Matrix.trace_sum]
      rw [Finset.sum_congr rfl fun c hc =>
        (hEa_props k c hka (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc).symm).2.2.2,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hka, Finset.mem_univ k⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [Q]; push_cast; ring
    -- Compute Tr(Sj * Sk) = ∑_{b ≠ a, j} ∑_{c ≠ a, k} Tr(Ea a j b * Ea a k c)!
    -- 1. b = k, c = j: Ea a j k * Ea a k j = (Ea a j k)^2, trace Q (Q - 1)^2 K!
    -- 2. b = k, c ≠ j: Ea a j k * Ea a k c = Ea a k j * Ea a k c = 0!
    -- 3. b ≠ k, c = j: Ea a j b * Ea a k j = Ea a j b * Ea a j k = 0!
    -- 4. b ≠ k, c ≠ j, b = c: Ea a j b * Ea a k b = Ea a b j * Ea a b k = 0!
    -- 5. b ≠ k, c ≠ j, b ≠ c: disjoint! (Q - 1) * (Q - 2) pairs, each trace Q (Q - 1) K!
    have hEa_symm : ∀ x y : Fin (q * q + 2), d5Ea B P a x y = d5Ea B P a y x := fun x y => by
      simp only [d5Ea]
      rw [show ({x, y} : Finset (Fin (q * q + 2))) = {y, x} by ext z; simp; tauto]
    have htrSjSk : (Sj * Sk).trace =
        ((Q * (Q - 1) ^ 2 * K + (Q - 1) * (Q - 2) * (Q * (Q - 1) * K) : ℕ) : ℂ) := by
      simp only [Sj, Sk, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
      set Bj := (Finset.univ.erase a).erase j
      set Ck := (Finset.univ.erase a).erase k
      have hkBj : k ∈ Bj := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hka, Finset.mem_univ k⟩⟩
      have hjCk : j ∈ Ck := Finset.mem_erase.mpr ⟨hjk, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩⟩
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hkBj]
      -- First term: b = k
      have hterm_k : ∑ c ∈ Ck, (d5Ea B P a j k * d5Ea B P a k c).trace = ((Q * (Q - 1) ^ 2 * K : ℕ) : ℂ) := by
        rw [Finset.sum_eq_single j]
        · rw [hEa_symm k j, (hEa_props j k hja hka hjk).2.1, (hEa_props j k hja hka hjk).2.2.2]
        · intro c hc hcj
          rw [hEa_symm j k, hEa_orth k j c hka hja (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc))
            hjk.symm (Finset.ne_of_mem_erase hc).symm hcj.symm, Matrix.trace_zero]
        · intro h; exact absurd hjCk h
      -- Remaining terms: b ∈ Bj.erase k
      have hterm_rest : ∑ b ∈ Bj.erase k, ∑ c ∈ Ck, (d5Ea B P a j b * d5Ea B P a k c).trace =
          (((Q - 1) * (Q - 2) * (Q * (Q - 1) * K) : ℕ) : ℂ) := by
        have hinner : ∀ b ∈ Bj.erase k,
            ∑ c ∈ Ck, (d5Ea B P a j b * d5Ea B P a k c).trace =
            (((Q - 2) * (Q * (Q - 1) * K) : ℕ) : ℂ) := by
          intro b hb
          have hbk : b ≠ k := Finset.ne_of_mem_erase hb
          have hbj : b ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
          have hba : b ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
          have hbCk : b ∈ Ck.erase j :=
            Finset.mem_erase.mpr ⟨hbj, Finset.mem_erase.mpr ⟨hbk, Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩⟩⟩
          rw [← Finset.add_sum_erase _ _ hjCk, ← Finset.add_sum_erase _ _ hbCk]
          have h0_j : (d5Ea B P a j b * d5Ea B P a k j).trace = 0 := by
            rw [hEa_symm k j, hEa_orth j b k hja hba hka hbj.symm hjk hbk, Matrix.trace_zero]
          have h0_b : (d5Ea B P a j b * d5Ea B P a k b).trace = 0 := by
            rw [hEa_symm j b, hEa_symm k b, hEa_orth b j k hba hja hka hbj hbk hjk, Matrix.trace_zero]
          rw [h0_j, h0_b, zero_add, zero_add]
          have hdisj_sum : ∀ c ∈ (Ck.erase j).erase b,
              (d5Ea B P a j b * d5Ea B P a k c).trace = ((Q * (Q - 1) * K : ℕ) : ℂ) := by
            intro c hc
            have hcb : c ≠ b := Finset.ne_of_mem_erase hc
            have hcj : c ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
            have hck : c ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
            have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)))
            apply hEa_disj_tr j b k c hja hba hka hca hbj.symm hck.symm
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with h1 | h2
            · exact hjk h1
            · exact hcj h2.symm
            · exact hbk h1
            · exact hcb h2.symm
          rw [Finset.sum_congr rfl hdisj_sum, Finset.sum_const,
            Finset.card_erase_of_mem hbCk, Finset.card_erase_of_mem hjCk,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hka, Finset.mem_univ k⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            show q * q + 2 - 1 - 1 - 1 - 1 = Q - 2 by dsimp [Q]; omega]
          push_cast; ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_erase_of_mem hkBj,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show q * q + 2 - 1 - 1 - 1 = Q - 1 by dsimp [Q]]
        push_cast; ring
      rw [hterm_k, hterm_rest]; push_cast; ring
    rw [htrSj, htrSk, htrSjSk]
    have hsubQ2 : ((Q - 2 : ℕ) : ℂ) = (Q : ℂ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [hsubQ, hsubQ2]; ring
  -- Traces of Ta and Ta^2
  have hTa_tr : (d5Ta B P a).trace = (((Q + 1) * Q ^ 2 * (Q - 1) * K : ℕ) : ℂ) := by
    simp only [d5Ta, Matrix.trace_sum]
    rw [Finset.sum_congr rfl fun j hj => (hUa_props j (Finset.ne_of_mem_erase hj)).2.2.2,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, show q * q + 2 - 1 = Q + 1 by dsimp [Q]]
    push_cast; ring
  have hTa2_tr : (d5Ta B P a * d5Ta B P a).trace = ((2 * (Q + 1) * Q ^ 2 * (Q - 1) * K : ℕ) : ℂ) := by
    simp only [d5Ta, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
    have hinner : ∀ j ∈ Finset.univ.erase a,
        ∑ k ∈ Finset.univ.erase a, (d5Ua B P a j * d5Ua B P a k).trace =
        ((2 * Q ^ 2 * (Q - 1) * K : ℕ) : ℂ) := by
      intro j hj
      rw [← Finset.add_sum_erase _ _ hj, (hUa_props j (Finset.ne_of_mem_erase hj)).2.1,
        (hUa_props j (Finset.ne_of_mem_erase hj)).2.2.2]
      rw [Finset.sum_congr rfl fun k hk =>
        hUa_overlap j k (Finset.ne_of_mem_erase hj) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
          (Finset.ne_of_mem_erase hk).symm,
        Finset.sum_const, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [Q]; push_cast; ring
    rw [Finset.sum_comm, Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [Q]; push_cast; ring
  -- Π_Z trace identities for |Z| = 3, a ∉ Z (via universal Tr(Π_W * Π_Z) = Q⁻¹ Tr(Π_W) whenever a ∈ W!)
  have hPiZ_tr : ∀ Z : Finset (Fin (q * q + 2)), Z.card = 3 → a ∉ Z →
      (d5PremA B P a * liftedReduced Z P).trace = ((Q ^ 2 * (Q - 1) * K : ℕ) : ℂ) ∧
      (d5Ta B P a * liftedReduced Z P).trace = (((Q + 1) * Q * (Q - 1) * K : ℕ) : ℂ) := by
    intro Z hZ haZ
    have hPiZ := qmds_twirl_proj hP Z (by omega)
    -- For ANY W ∋ a with |W| ≤ 3, |W ∪ Z| ≥ 4 = d - 1, so Tr(Π_W * Π_Z) = K * Q^(|W| - 1)!
    have hPiW_Z : ∀ W : Finset (Fin (q * q + 2)), a ∈ W → 1 ≤ W.card →
        (liftedReduced W P * liftedReduced Z P).trace = (K : ℂ) * (Q : ℂ) ^ (W.card - 1) := by
      intro W haW hW1
      have hUZ : 4 ≤ (W ∪ Z).card := by
        have hsub : insert a Z ⊆ W ∪ Z := Finset.insert_subset (Finset.mem_union_left Z haW) Finset.subset_union_right
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem haZ, hZ] at hcard; exact hcard
      have htr : (liftedReduced W P * liftedReduced Z P).trace =
          ((K : ℂ) ^ 2 * ((q * q : ℂ) ^ (W.card + Z.card))) / (q : ℂ) ^ (q * q + 2) :=
        trace_liftedReduced_mul_of_union_ge hP W Z hUZ
      rw [hZ, show (q : ℂ) ^ (q * q + 2) = (Q : ℂ) ^ 4 * (K : ℂ) from hqn] at htr
      have hexp : W.card + 3 = 4 + (W.card - 1) := by omega
      rw [htr, hexp, pow_add]
      field_simp [hK0, hQ0]; dsimp only [Q]; push_cast; ring
    -- Express Dj j = Π_{a, j} - Π_{a} and Ea a j b = Π_{a, j, b} - Π_{a, j} - Π_{a, b} + Π_{a}!
    have hDj_eq : ∀ j ≠ a, Dj j = liftedReduced {a, j} P - liftedReduced {a} P := by
      intro j hja
      rw [liftedReduced_eq_sum_exactErrorOp B {a, j} P, hPia]
      have hpow : ({a, j} : Finset (Fin (q * q + 2))).powerset = {∅, {a}, {j}, {a, j}} := by
        ext S; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hS; by_cases ha' : a ∈ S <;> by_cases hj' : j ∈ S
          · right; right; right; ext x; exact ⟨fun hx => hS hx, fun hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption⟩
          · right; left; ext x; exact ⟨fun hx => by
              have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl; exact Finset.mem_singleton_self _; exact absurd hx hj',
              fun hx => by rw [Finset.mem_singleton.mp hx]; exact ha'⟩
          · right; right; left; ext x; exact ⟨fun hx => by
              have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl; exact absurd hx ha'; exact Finset.mem_singleton_self _,
              fun hx => by rw [Finset.mem_singleton.mp hx]; exact hj'⟩
          · left; ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
            have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> contradiction
        · rintro (rfl | rfl | rfl | rfl) <;> intro x hx <;> simp_all
      rw [hpow]
      have hne1 : (∅ : Finset (Fin (q * q + 2))) ∉ ({{a}, {j}, {a, j}} : Finset (Finset (Fin (q * q + 2)))) := by
        simp [Finset.ne_empty_of_mem, (Finset.insert_ne_empty _ _).symm]
      have hne2 : ({a} : Finset (Fin (q * q + 2))) ∉ ({{j}, {a, j}} : Finset (Finset (Fin (q * q + 2)))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hja.symm (Finset.singleton_injective h), fun h => by
          have := congr_arg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hja.symm] at this; omega⟩
      have hne3 : ({j} : Finset (Fin (q * q + 2))) ∉ ({{a, j}} : Finset (Finset (Fin (q * q + 2)))) := by
        simp only [Finset.mem_singleton]; intro h
        have := congr_arg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hja.symm] at this; omega
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_singleton,
        exactErrorOp_empty]
      dsimp [Dj]; abel
    have hEa_eq : ∀ j b, j ≠ a → b ≠ a → j ≠ b →
        d5Ea B P a j b = liftedReduced {a, j, b} P - liftedReduced {a, j} P - liftedReduced {a, b} P + liftedReduced {a} P := by
      intro j b hja hba hjb
      rw [liftedReduced_eq_sum_exactErrorOp B {a, j, b} P]
      -- Directly expand {a, j, b}.powerset = {∅, {a}, {j}, {b}, {a, j}, {a, b}, {j, b}, {a, j, b}}!
      -- Simpler: sum over U ⊆ {a, j, b} splitting by {j, b} ⊆ U vs ¬({j, b} ⊆ U):
      -- Actually, just show ∑_{U ⊆ {a, j, b}} E_U = Π_a + Dj j + Dj b + Ea a j b!
      have hpow_split : ∑ U ∈ ({a, j, b} : Finset (Fin (q * q + 2))).powerset, exactErrorOp B U P =
          liftedReduced {a} P + Dj j + Dj b + d5Ea B P a j b := by
        have hpart : ({a, j, b} : Finset (Fin (q * q + 2))).powerset =
            ({∅, {a}} ∪ {{j}, {a, j}}) ∪ ({{b}, {a, b}} ∪ {{j, b}, {a, j, b}}) := by
          ext S; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hS
            by_cases hj' : j ∈ S <;> by_cases hb' : b ∈ S <;> by_cases ha' : a ∈ S
            · right; right; right; ext x; exact ⟨fun hx => hS hx, fun hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption⟩
            · right; right; left; ext x; exact ⟨fun hx => by
                have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl; exact absurd hx ha'; simp; simp,
                fun hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption⟩
            · left; right; right; ext x; exact ⟨fun hx => by
                have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl; simp; simp; exact absurd hx hb',
                fun hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption⟩
            · left; right; left; ext x; exact ⟨fun hx => by
                have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl; exact absurd hx ha'; simp; exact absurd hx hb',
                fun hx => by rw [Finset.mem_singleton.mp hx]; exact hj'⟩
            · right; left; right; ext x; exact ⟨fun hx => by
                have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl; simp; exact absurd hx hj'; simp,
                fun hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption⟩
            · right; left; left; ext x; exact ⟨fun hx => by
                have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl; exact absurd hx ha'; exact absurd hx hj'; simp,
                fun hx => by rw [Finset.mem_singleton.mp hx]; exact hb'⟩
            · left; left; right; ext x; exact ⟨fun hx => by
                have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl; simp; exact absurd hx hj'; exact absurd hx hb',
                fun hx => by rw [Finset.mem_singleton.mp hx]; exact ha'⟩
            · left; left; left; ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
              have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl <;> contradiction
          · rintro (((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl))) <;>
              intro x hx <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hx ⊢ <;> tauto
        have hd1 : Disjoint ({∅, {a}} : Finset (Finset (Fin (q * q + 2)))) {{j}, {a, j}} := by
          rw [Finset.disjoint_left]; intro S h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h | h
          · exact (Finset.singleton_ne_empty j).symm h
          · exact (Finset.insert_ne_empty a {j}).symm h
          · exact hja (Finset.singleton_injective h).symm
          · have := congr_arg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hja.symm] at this; omega
        have hd2 : Disjoint ({{b}, {a, b}} : Finset (Finset (Fin (q * q + 2)))) {{j, b}, {a, j, b}} := by
          rw [Finset.disjoint_left]; intro S h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          have hcard3 : ({a, j, b} : Finset (Fin (q * q + 2))).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hja.symm, hba.symm]), Finset.card_pair hjb]
          rcases h1 with rfl | rfl <;> rcases h2 with h | h
          · have := congr_arg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hjb] at this; omega
          · have := congr_arg Finset.card h; rw [Finset.card_singleton, hcard3] at this; omega
          · have : a ∈ ({j, b} : Finset (Fin (q * q + 2))) := h ▸ Finset.mem_insert_self a _; simp [hja.symm, hba.symm] at this
          · have := congr_arg Finset.card h; rw [Finset.card_pair hba.symm, hcard3] at this; omega
        have hd3 : Disjoint (({∅, {a}} ∪ {{j}, {a, j}}) : Finset (Finset (Fin (q * q + 2))))
            ({{b}, {a, b}} ∪ {{j, b}, {a, j, b}}) := by
          rw [Finset.disjoint_left]; intro S h1 h2
          have hbS : b ∈ S := by
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with (rfl | rfl) | (rfl | rfl) <;> simp
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with (rfl | rfl) | (rfl | rfl) <;> simp [hba, hjb.symm] at hbS
        rw [hpart, Finset.sum_union hd3, Finset.sum_union hd1, Finset.sum_union hd2,
          Finset.sum_pair (by simp),
          Finset.sum_pair (fun h => by have := congr_arg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hja.symm] at this; omega),
          Finset.sum_pair (fun h => by have := congr_arg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hba.symm] at this; omega),
          Finset.sum_pair (fun h => by
            have hcard3 : ({a, j, b} : Finset (Fin (q * q + 2))).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hja.symm, hba.symm]), Finset.card_pair hjb]
            have := congr_arg Finset.card h; rw [Finset.card_pair hjb, hcard3] at this; omega),
          exactErrorOp_empty, ← hPia]
        dsimp [Dj, d5Ea]; abel
      rw [hpow_split, hDj_eq j hja, hDj_eq b hba]; abel
    -- Now compute Tr(Dj j * Π_Z) = (Q - 1) K and Tr(Ea a j b * Π_Z) = (Q - 1)^2 K!
    have hDjZ : ∀ j ≠ a, (Dj j * liftedReduced Z P).trace = (((Q - 1) * K : ℕ) : ℂ) := by
      intro j hja
      rw [hDj_eq j hja, Matrix.sub_mul, Matrix.trace_sub,
        hPiW_Z {a, j} (Finset.mem_insert_self a _) (by rw [Finset.card_pair hja.symm]; omega),
        hPiW_Z {a} (Finset.mem_singleton_self a) (by simp),
        Finset.card_pair hja.symm, Finset.card_singleton]
      push_cast; rw [hsubQ]; ring
    have hEaZ : ∀ j b, j ≠ a → b ≠ a → j ≠ b →
        (d5Ea B P a j b * liftedReduced Z P).trace = (((Q - 1) ^ 2 * K : ℕ) : ℂ) := by
      intro j b hja hba hjb
      have hcard3 : ({a, j, b} : Finset (Fin (q * q + 2))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hja.symm, hba.symm]), Finset.card_pair hjb]
      rw [hEa_eq j b hja hba hjb, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        hPiW_Z {a, j, b} (Finset.mem_insert_self a _) (by omega),
        hPiW_Z {a, j} (Finset.mem_insert_self a _) (by rw [Finset.card_pair hja.symm]; omega),
        hPiW_Z {a, b} (Finset.mem_insert_self a _) (by rw [Finset.card_pair hba.symm]; omega),
        hPiW_Z {a} (Finset.mem_singleton_self a) (by simp),
        hcard3, Finset.card_pair hja.symm, Finset.card_pair hba.symm, Finset.card_singleton]
      push_cast; rw [hsubQ]; ring
    have hPremZ : (d5PremA B P a * liftedReduced Z P).trace = ((Q ^ 2 * (Q - 1) * K : ℕ) : ℂ) := by
      rw [hPrem_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hPiZ.2.2, hZ]
      simp only [S0, Matrix.add_mul, Finset.sum_mul, Matrix.trace_add, Matrix.trace_sum,
        hPiW_Z {a} (Finset.mem_singleton_self a) (by simp), Finset.card_singleton]
      rw [Finset.sum_congr rfl fun j hj => hDjZ j (Finset.ne_of_mem_erase hj),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp only [K, Q]; push_cast; rw [show ((q * q - 1 : ℕ) : ℂ) = (q : ℂ) * (q : ℂ) - 1 by
        rw [Nat.cast_sub (by nlinarith [B.hq])]; push_cast; rfl]; ring
    have hTaZ : (d5Ta B P a * liftedReduced Z P).trace = (((Q + 1) * Q * (Q - 1) * K : ℕ) : ℂ) := by
      simp only [d5Ta, d5Ua, Finset.sum_mul, Matrix.sub_mul, Matrix.trace_sum, Matrix.trace_sub]
      have hinner : ∀ j ∈ Finset.univ.erase a,
          (d5PremA B P a * liftedReduced Z P).trace -
            ∑ b ∈ (Finset.univ.erase a).erase j, (d5Ea B P a j b * liftedReduced Z P).trace =
          ((Q * (Q - 1) * K : ℕ) : ℂ) := by
        intro j hj
        rw [hPremZ, Finset.sum_congr rfl fun b hb =>
          hEaZ j b (Finset.ne_of_mem_erase hj) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb))
            (Finset.ne_of_mem_erase hb).symm,
          Finset.sum_const, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [Q]; push_cast; rw [show ((q * q - 1 : ℕ) : ℂ) = (q : ℂ) * (q : ℂ) - 1 by
          rw [Nat.cast_sub (by nlinarith [B.hq])]; push_cast; rfl]; ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [Q]; push_cast; ring
    exact ⟨hPremZ, hTaZ⟩
  exact ⟨hPremH, hPremI, hPremTr, hEa_props, hEa_orth, hEa_disj_tr, hUa_props, hUa_overlap,
    hTa_tr, hTa2_tr, hPiZ_tr⟩

private lemma d5_even_Ta_quad_abstract {M : Type*} [Fintype M] [DecidableEq M]
    {q : ℕ} (hq4 : 4 ≤ q) (hQ_even : Even (q * q))
    (a : Fin (q * q + 2))
    (E : Finset (Fin (q * q + 2)) → Matrix M M ℂ)
    (PremA : Matrix M M ℂ)
    (Ea : Fin (q * q + 2) → Fin (q * q + 2) → Matrix M M ℂ)
    (Ua : Fin (q * q + 2) → Matrix M M ℂ)
    (Ta : Matrix M M ℂ)
    (hEa_def : ∀ j c, Ea j c = E {j, c} + E {a, j, c})
    (hUa_def : ∀ j, Ua j = PremA - ∑ c ∈ (Finset.univ.erase a).erase j, Ea j c)
    (hTa_def : Ta = ∑ j ∈ Finset.univ.erase a, Ua j)
    (hEH : ∀ S : Finset (Fin (q * q + 2)), S.card ≤ 3 → (E S)ᴴ = E S)
    (hEI : ∀ S : Finset (Fin (q * q + 2)), S.card ≤ 3 → E S * E S = E S)
    (hE_comm : ∀ S₁ S₂ : Finset (Fin (q * q + 2)), S₁.card ≤ 3 → S₂.card ≤ 3 → E S₁ * E S₂ = E S₂ * E S₁)
    (hPremH : PremAᴴ = PremA) (hPremI : PremA * PremA = PremA)
    (hPrem_comm : ∀ S : Finset (Fin (q * q + 2)), S.card ≤ 3 → E S * PremA = PremA * E S)
    (hUaP : ∀ j ≠ a, (Ua j)ᴴ = Ua j ∧ Ua j * Ua j = Ua j ∧ Ua j * PremA = Ua j)
    (hA_tr_val : ((q * q + 2 : ℕ) : ℂ) * Ta.trace - (Ta * Ta).trace - ((q * q + 1 : ℕ) : ℂ) * PremA.trace = 0) :
    (Ta - PremA) * (((q * q + 1 : ℕ) : ℂ) • PremA - Ta) = 0 := by
  have hQ16 : 16 ≤ q * q := by nlinarith
  let Q := q * q
  let ι3 := {S : Finset (Fin (q * q + 2)) // S.card ≤ 3}
  let E3 : ι3 → Matrix M M ℂ := fun S => E S.1
  obtain ⟨Pω, hPω, hPω_sum, hPω_eig⟩ :=
    exists_joint_proj_decomp PremA hPremH hPremI E3
      (fun S => hEH S.1 S.2) (fun S => hEI S.1 S.2)
      (fun S₁ S₂ => hE_comm S₁.1 S₂.1 S₁.2 S₂.2) (fun S => hPrem_comm S.1 S.2)
  let b : (ι3 → Bool) → ι3 → ℕ := fun ω S => if ω S then 1 else 0
  have hb_eig : ∀ ω (S : ι3), E S.1 * Pω ω = (b ω S : ℂ) • Pω ω := fun ω S => by
    dsimp [b]; by_cases h : ω S <;> simpa [h, E3] using hPω_eig ω S
  let eVal : (ι3 → Bool) → Fin (q * q + 2) → Fin (q * q + 2) → ℕ := fun ω j c =>
    if h : ({j, c} : Finset (Fin (q * q + 2))).card ≤ 3 ∧ ({a, j, c} : Finset (Fin (q * q + 2))).card ≤ 3 then
      b ω ⟨{j, c}, h.1⟩ + b ω ⟨{a, j, c}, h.2⟩
    else 0
  have hEa_eig : ∀ ω j c, j ≠ a → c ≠ a → j ≠ c →
      Ea j c * Pω ω = (eVal ω j c : ℂ) • Pω ω := by
    intro ω j c hja hca hjc
    have h1 : ({j, c} : Finset (Fin (q * q + 2))).card ≤ 3 := by rw [Finset.card_pair hjc]; omega
    have h2 : ({a, j, c} : Finset (Fin (q * q + 2))).card ≤ 3 := Finset.card_le_three
    simp only [hEa_def, Matrix.add_mul, eVal, h1, h2, and_self, dite_true, Nat.cast_add, add_smul]
    rw [hb_eig ω ⟨{j, c}, h1⟩, hb_eig ω ⟨{a, j, c}, h2⟩]
  have hdeg_le : ∀ ω, Pω ω ≠ 0 → ∀ j ≠ a,
      ∑ c ∈ (Finset.univ.erase a).erase j, eVal ω j c ≤ 1 := by
    intro ω hne j hja
    have hUa_eig : Ua j * Pω ω =
        ((1 : ℂ) - ((∑ c ∈ (Finset.univ.erase a).erase j, eVal ω j c : ℕ) : ℂ)) • Pω ω := by
      simp only [hUa_def, Matrix.sub_mul, (hPω ω).2.2, Finset.sum_mul, sub_smul, one_smul]
      congr 1
      rw [Finset.sum_congr rfl fun c hc => hEa_eig ω j c hja
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc).symm,
        ← Finset.sum_smul, Nat.cast_sum]
    have hidem : (Ua j * Ua j) * Pω ω = Ua j * Pω ω := by
      rw [(hUaP j hja).2.1]
    rw [Matrix.mul_assoc, hUa_eig, Matrix.mul_smul, hUa_eig, smul_smul] at hidem
    set s : ℕ := ∑ c ∈ (Finset.univ.erase a).erase j, eVal ω j c
    have hsc : ((1 : ℂ) - (s : ℂ)) * ((1 : ℂ) - (s : ℂ)) = (1 : ℂ) - (s : ℂ) := by
      have h0 : (((1 : ℂ) - (s : ℂ)) * ((1 : ℂ) - (s : ℂ)) - ((1 : ℂ) - (s : ℂ))) • Pω ω = 0 := by
        rw [sub_smul, hidem, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hne)
    have hsc' : ((s : ℂ) * ((s : ℂ) - 1)) = 0 := by linear_combination hsc
    rcases mul_eq_zero.mp hsc' with hs0 | hs1
    · have : s = 0 := by exact_mod_cast hs0
      omega
    · have : s = 1 := by exact_mod_cast sub_eq_zero.mp hs1
      omega
  let tVal : (ι3 → Bool) → ℝ := fun ω =>
    ((Q + 1 : ℕ) : ℝ) - ((∑ j ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase j, eVal ω j c : ℕ) : ℝ)
  have hTa_eig : ∀ ω, Ta * Pω ω = (tVal ω : ℂ) • Pω ω := by
    intro ω
    simp only [hTa_def, hUa_def, Finset.sum_mul, Matrix.sub_mul, (hPω ω).2.2]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    have hns : (q * q + 2 - 1) • Pω ω = ((q * q + 2 - 1 : ℕ) : ℂ) • Pω ω :=
      (Nat.cast_smul_eq_nsmul ℂ (q * q + 2 - 1) (Pω ω)).symm
    rw [hns]
    have hsum2 : ∑ j ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase j, Ea j c * Pω ω =
        ((∑ j ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase j, eVal ω j c : ℕ) : ℂ) • Pω ω := by
      trans ∑ j ∈ Finset.univ.erase a,
          ((∑ c ∈ (Finset.univ.erase a).erase j, eVal ω j c : ℕ) : ℂ) • Pω ω
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_congr rfl fun c hc => hEa_eig ω j c (Finset.ne_of_mem_erase hj)
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc).symm,
          ← Finset.sum_smul, Nat.cast_sum]
      · rw [← Finset.sum_smul, Nat.cast_sum]
    rw [hsum2, ← sub_smul]
    congr 1; dsimp [tVal, Q]
    simp only [Complex.ofReal_sub, Complex.ofReal_natCast]
  have ht_bounds : ∀ ω, Pω ω ≠ 0 → 0 ≤ (tVal ω - 1) * (((Q + 1 : ℕ) : ℝ) - tVal ω) := by
    intro ω hne
    set S2 : ℕ := ∑ j ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase j, eVal ω j c
    have hS2_le : S2 ≤ Q + 1 := by
      calc S2 ≤ ∑ _j ∈ Finset.univ.erase a, 1 := Finset.sum_le_sum fun j hj => hdeg_le ω hne j (Finset.ne_of_mem_erase hj)
        _ = Q + 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_one]; dsimp [Q]
    have hS2_even : Even S2 := by
      have hsymm : ∀ j c, eVal ω j c = eVal ω c j := fun j c => by
        dsimp [eVal]
        have h1 : ({j, c} : Finset (Fin (q * q + 2))) = {c, j} := by ext x; simp; tauto
        have h2 : ({a, j, c} : Finset (Fin (q * q + 2))) = {a, c, j} := by ext x; simp; tauto
        simp only [h1, h2]
      have hsplit : S2 = (∑ j ∈ Finset.univ.erase a, ∑ c ∈ ((Finset.univ.erase a).erase j).filter (fun c => j < c), eVal ω j c) +
          (∑ j ∈ Finset.univ.erase a, ∑ c ∈ ((Finset.univ.erase a).erase j).filter (fun c => c < j), eVal ω j c) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ.erase a).erase j) (fun c => j < c)]
        congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext c; simp only [Finset.mem_filter, Finset.mem_erase, not_lt]
        constructor
        · rintro ⟨⟨hcj, hca, _⟩, hle⟩; exact ⟨⟨hcj, hca, Finset.mem_univ c⟩, lt_of_le_of_ne hle hcj⟩
        · rintro ⟨⟨hcj, hca, _⟩, hlt⟩; exact ⟨⟨hcj, hca, Finset.mem_univ c⟩, le_of_lt hlt⟩
      have hswap : ∑ j ∈ Finset.univ.erase a, ∑ c ∈ ((Finset.univ.erase a).erase j).filter (fun c => c < j), eVal ω j c =
          ∑ j ∈ Finset.univ.erase a, ∑ c ∈ ((Finset.univ.erase a).erase j).filter (fun c => j < c), eVal ω j c := by
        have h1 : ∀ j ∈ Finset.univ.erase a,
            ∑ c ∈ ((Finset.univ.erase a).erase j).filter (fun c => c < j), eVal ω j c =
            ∑ c ∈ Finset.univ.erase a, if c < j then eVal ω j c else 0 := fun j _ => by
          rw [Finset.sum_filter, ← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext c; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
          · rintro ⟨hc, hlt⟩; exact ⟨⟨ne_of_lt hlt, hc⟩, hlt⟩
          · rintro ⟨⟨_, hc⟩, hlt⟩; exact ⟨hc, hlt⟩
        have h2 : ∀ j ∈ Finset.univ.erase a,
            ∑ c ∈ ((Finset.univ.erase a).erase j).filter (fun c => j < c), eVal ω j c =
            ∑ c ∈ Finset.univ.erase a, if j < c then eVal ω j c else 0 := fun j _ => by
          rw [Finset.sum_filter, ← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext c; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
          · rintro ⟨hc, hlt⟩; exact ⟨⟨ne_of_gt hlt, hc⟩, hlt⟩
          · rintro ⟨⟨_, hc⟩, hlt⟩; exact ⟨hc, hlt⟩
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by
          by_cases hlt : c < j <;> simp [hlt, hsymm j c]
      exact ⟨∑ j ∈ Finset.univ.erase a, ∑ c ∈ ((Finset.univ.erase a).erase j).filter (fun c => j < c), eVal ω j c, by omega⟩
    rcases hQ_even with ⟨mQ, hmQ⟩
    rcases hS2_even with ⟨mS, hmS⟩
    have hS2_le_Q : S2 ≤ Q := by omega
    have ht1 : (1 : ℝ) ≤ tVal ω := by
      dsimp [tVal, Q]
      have hS2_le' : (S2 : ℝ) ≤ ((q * q : ℕ) : ℝ) := by exact_mod_cast hS2_le_Q
      have hq1 : ((q * q + 1 : ℕ) : ℝ) = ((q * q : ℕ) : ℝ) + 1 := by push_cast; ring
      linarith
    have ht2 : tVal ω ≤ ((Q + 1 : ℕ) : ℝ) := by
      dsimp [tVal]; have : (0 : ℝ) ≤ (S2 : ℝ) := Nat.cast_nonneg S2
      linarith
    exact mul_nonneg (by linarith) (by linarith)
  set A : Matrix M M ℂ := (Ta - PremA) * (((Q + 1 : ℕ) : ℂ) • PremA - Ta)
  have hTaP : Ta * PremA = Ta := by
    rw [hTa_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => (hUaP j (Finset.ne_of_mem_erase hj)).2.2
  have hPTa : PremA * Ta = Ta := by
    have hTaH : Taᴴ = Ta := by
      rw [hTa_def, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun j hj => (hUaP j (Finset.ne_of_mem_erase hj)).1
    have := congr_arg Matrix.conjTranspose hTaP
    simpa [Matrix.conjTranspose_mul, hPremH, hTaH] using this
  have hA_Prem : A * PremA = A := by
    simp only [A, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, hPremI, hTaP]
  have hA_eig : ∀ ω, A * Pω ω = (((tVal ω - 1) * (((Q + 1 : ℕ) : ℝ) - tVal ω) : ℝ) : ℂ) • Pω ω := by
    intro ω
    simp only [A, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, (hPω ω).2.2, hTa_eig ω,
      ← sub_smul, Matrix.mul_smul, smul_smul]
    congr 1; push_cast; ring
  have hA_tr : (A * PremA).trace = 0 := by
    rw [hA_Prem]
    have hA_exp : A = (((Q + 2 : ℕ) : ℂ) • Ta) - Ta * Ta - (((Q + 1 : ℕ) : ℂ) • PremA) := by
      have h1 : A = (((Q + 1 : ℕ) : ℂ) • Ta - Ta * Ta) - (((Q + 1 : ℕ) : ℂ) • PremA - Ta) := by
        simp only [A, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, smul_sub, hTaP, hPTa, hPremI]
        abel
      rw [h1, show ((Q + 2 : ℕ) : ℂ) = ((Q + 1 : ℕ) : ℂ) + 1 by push_cast; ring, add_smul, one_smul]
      abel
    rw [hA_exp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    exact hA_tr_val
  rw [← hA_Prem]
  exact op_mul_proj_eq_zero_of_trace_zero (fun ω => ⟨(hPω ω).1, (hPω ω).2.1⟩) hPω_sum hA_eig ht_bounds hA_tr

private lemma commuting_d5_even_Ta_quad {q : ℕ} {B : UnitaryErrorBasis q}
    {P' : Op (q * q + 2) q} (hq4 : 4 ≤ q) (hQ_even : Even (q * q))
    (hP5 : IsQMDSCode (q * q + 2) q 5 B P')
    (hcomm5 : ∀ S₁ S₂ : Finset (Fin (q * q + 2)), S₁.card = 3 → S₂.card = 3 →
      liftedReduced S₁ P' * liftedReduced S₂ P' = liftedReduced S₂ P' * liftedReduced S₁ P')
    (a : Fin (q * q + 2)) :
    (d5Ta B P' a - d5PremA B P' a) * (((q * q + 1 : ℕ) : ℂ) • d5PremA B P' a - d5Ta B P' a) = 0 := by
  have hm := d5_unmatched_moments (by omega) hP5 a
  have hcomm_E := ((qmds_poly_recovery hP5 (by omega)).2 hcomm5).2
  have hPrem_comm : ∀ S : Finset (Fin (q * q + 2)), S.card ≤ 3 →
      exactErrorOp B S P' * d5PremA B P' a = d5PremA B P' a * exactErrorOp B S P' := by
    intro S hS
    have h1 : exactErrorOp B S P' * liftedReduced {a} P' = liftedReduced {a} P' * exactErrorOp B S P' := by
      rw [liftedReduced_eq_sum_exactErrorOp B {a} P', Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun U hU =>
        hcomm_E S U hS ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans (by simp))
    have h2 : exactErrorOp B S P' * (∑ j ∈ Finset.univ.erase a, (exactErrorOp B {j} P' + exactErrorOp B {a, j} P')) =
        (∑ j ∈ Finset.univ.erase a, (exactErrorOp B {j} P' + exactErrorOp B {a, j} P')) * exactErrorOp B S P' := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => by
        simp only [Matrix.mul_add, Matrix.add_mul, hcomm_E S {j} hS (by simp),
          hcomm_E S {a, j} hS (by rw [Finset.card_pair (Finset.ne_of_mem_erase hj).symm]; omega)]
    simp only [d5PremA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, h1, h2]
  exact d5_even_Ta_quad_abstract hq4 hQ_even a
    (fun S => exactErrorOp B S P') (d5PremA B P' a) (d5Ea B P' a) (d5Ua B P' a) (d5Ta B P' a)
    (fun _ _ => rfl) (fun _ => rfl) rfl
    (fun S hS => (exactErrorOp_proj hP5 (by omega)).1)
    (fun S hS => (exactErrorOp_proj hP5 (by omega)).2.1)
    hcomm_E hm.1 hm.2.1 hPrem_comm
    (fun j hja => ⟨(hm.2.2.2.2.2.2.1 j hja).1, (hm.2.2.2.2.2.2.1 j hja).2.1, (hm.2.2.2.2.2.2.1 j hja).2.2.1⟩)
    (by rw [hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.1]; push_cast; ring)

private lemma d5_even_triple_packing_abstract {M : Type*} [Fintype M] [DecidableEq M]
    {q : ℕ} (hq4 : 4 ≤ q) (h3 : ¬ (3 ∣ q))
    (i0 j0 k0 l0 : Fin (q * q + 2))
    (hZ0_card : ({j0, k0, l0} : Finset (Fin (q * q + 2))).card = 3)
    (hj0i0 : j0 ≠ i0)
    (H0 : Matrix M M ℂ) (hH0_ne : H0 ≠ 0) (hH0H : H0ᴴ = H0) (hH0I : H0 * H0 = H0)
    (E : Finset (Fin (q * q + 2)) → Matrix M M ℂ)
    (PremA : Fin (q * q + 2) → Matrix M M ℂ)
    (Ea : Fin (q * q + 2) → Fin (q * q + 2) → Fin (q * q + 2) → Matrix M M ℂ)
    (Ta : Fin (q * q + 2) → Matrix M M ℂ)
    (hEa_def : ∀ a j b, Ea a j b = E {j, b} + E {a, j, b})
    (hTa_def : ∀ a, Ta a = ∑ j ∈ Finset.univ.erase a, (PremA a - ∑ b ∈ (Finset.univ.erase a).erase j, Ea a j b))
    (hEH : ∀ S : Finset (Fin (q * q + 2)), S.card ≤ 3 → (E S)ᴴ = E S)
    (hEI : ∀ S : Finset (Fin (q * q + 2)), S.card ≤ 3 → E S * E S = E S)
    (hE_comm : ∀ S₁ S₂ : Finset (Fin (q * q + 2)), S₁.card ≤ 3 → S₂.card ≤ 3 → E S₁ * E S₂ = E S₂ * E S₁)
    (hE_H0_comm : ∀ S : Finset (Fin (q * q + 2)), S.card ≤ 3 → E S * H0 = H0 * E S)
    (hEZ0_H0 : E {j0, k0, l0} * H0 = H0)
    (hE_le2_H0 : ∀ S : Finset (Fin (q * q + 2)), S.card ≤ 2 → E S * H0 = 0)
    (hE_i0_H0 : ∀ T : Finset (Fin (q * q + 2)), T.card = 3 → i0 ∈ T → E T * H0 = 0)
    (hPremA_H0 : ∀ a : Fin (q * q + 2), PremA a * H0 = H0)
    (hE_disj3 : ∀ T₁ T₂ : Finset (Fin (q * q + 2)), T₁.card = 3 → T₂.card = 3 → T₁ ≠ T₂ → (T₁ ∪ T₂).card ≤ 4 → E T₁ * E T₂ = 0)
    (hTa_quad : ∀ a : Fin (q * q + 2),
      (Ta a - PremA a) * (((q * q + 1 : ℕ) : ℂ) • PremA a - Ta a) = 0) : False := by
  have hQ16 : 16 ≤ q * q := by nlinarith
  let Q := q * q
  let Z0 : Finset (Fin (q * q + 2)) := {j0, k0, l0}
  have hZ0c : Z0.card = 3 := hZ0_card
  let ι3 := {S : Finset (Fin (q * q + 2)) // S.card ≤ 3}
  let E3 : ι3 → Matrix M M ℂ := fun S => E S.1
  obtain ⟨R, lam, hRne, _, _, hH0R, hlam01, hlam⟩ :=
    exists_joint_proj_assignment H0 hH0_ne hH0H hH0I E3
      (fun S => hEH S.1 S.2) (fun S => hEI S.1 S.2)
      (fun S₁ S₂ => hE_comm S₁.1 S₂.1 S₁.2 S₂.2) (fun S => hE_H0_comm S.1 S.2)
  have hEZ0R : E Z0 * R = R := by
    calc E Z0 * R = E Z0 * (H0 * R) := by rw [hH0R]
      _ = (E Z0 * H0) * R := by rw [Matrix.mul_assoc]
      _ = R := by rw [hEZ0_H0, hH0R]
  have hlam_le2 : ∀ S : ι3, S.1.card ≤ 2 → lam S = 0 := by
    intro S hSc
    have h0 : (lam S : ℂ) • R = 0 := by
      calc (lam S : ℂ) • R = E S.1 * R := (hlam S).symm
        _ = E S.1 * (H0 * R) := by rw [hH0R]
        _ = (E S.1 * H0) * R := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hE_le2_H0 S.1 hSc, Matrix.zero_mul]
    exact_mod_cast (smul_eq_zero.mp h0).resolve_right hRne
  let T_act : Finset (Finset (Fin (q * q + 2))) :=
    (Finset.univ.powersetCard 3).filter fun S => ∃ h : S.card ≤ 3, lam ⟨S, h⟩ = 1
  have hZ0_act : Z0 ∈ T_act := by
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, hZ0c⟩, by omega, ?_⟩
    have h1 : (lam ⟨Z0, by omega⟩ : ℂ) • R = (1 : ℂ) • R := by
      rw [← hlam ⟨Z0, by omega⟩, one_smul]; exact hEZ0R
    have h2 : ((lam ⟨Z0, by omega⟩ : ℂ) - 1) • R = 0 := by rw [sub_smul, h1, sub_self]
    exact_mod_cast sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hRne)
  have hi0_deg : ∀ T ∈ T_act, i0 ∉ T := by
    intro T hT hiT
    obtain ⟨hTp, hTc, hlam1⟩ := Finset.mem_filter.mp hT
    have hcard3 : T.card = 3 := (Finset.mem_powersetCard.mp hTp).2
    have h0' : (lam ⟨T, hTc⟩ : ℂ) • R = 0 := by
      calc (lam ⟨T, hTc⟩ : ℂ) • R = E T * R := (hlam ⟨T, hTc⟩).symm
        _ = E T * (H0 * R) := by rw [hH0R]
        _ = (E T * H0) * R := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hE_i0_H0 T hcard3 hiT, Matrix.zero_mul]
    have : lam ⟨T, hTc⟩ = 0 := by exact_mod_cast (smul_eq_zero.mp h0').resolve_right hRne
    omega
  have hPremA_R : ∀ a : Fin (q * q + 2), PremA a * R = R := by
    intro a
    calc PremA a * R = PremA a * (H0 * R) := by rw [hH0R]
      _ = (PremA a * H0) * R := by rw [Matrix.mul_assoc]
      _ = R := by rw [hPremA_H0 a, hH0R]
  let degT : Fin (q * q + 2) → ℕ := fun a => (T_act.filter (fun T => a ∈ T)).card
  have hdegT_dich : ∀ a : Fin (q * q + 2), degT a = 0 ∨ 2 * degT a = Q := by
    intro a
    have hEa_R : ∀ j b, j ≠ a → b ≠ a → j ≠ b →
        Ea a j b * R = (if ({a, j, b} : Finset (Fin (q * q + 2))) ∈ T_act then (1 : ℂ) else 0) • R := by
      intro j b hja hba hjb
      have hc2 : ({j, b} : Finset (Fin (q * q + 2))).card ≤ 2 := by rw [Finset.card_pair hjb]
      have hc3 : ({a, j, b} : Finset (Fin (q * q + 2))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hja.symm, hba.symm]), Finset.card_pair hjb]
      simp only [hEa_def, Matrix.add_mul]
      have h1 : E {j, b} * R = 0 := by
        rw [show E {j, b} * R = (lam ⟨{j, b}, by omega⟩ : ℂ) • R from hlam ⟨{j, b}, by omega⟩,
          hlam_le2 ⟨{j, b}, by omega⟩ hc2]; simp
      rw [h1, zero_add, show E {a, j, b} * R = (lam ⟨{a, j, b}, by omega⟩ : ℂ) • R from hlam ⟨{a, j, b}, by omega⟩]
      by_cases hmem : ({a, j, b} : Finset (Fin (q * q + 2))) ∈ T_act
      · rw [if_pos hmem]
        obtain ⟨_, _, hlam1⟩ := Finset.mem_filter.mp hmem
        simp [hlam1]
      · rw [if_neg hmem]
        have h0 : lam ⟨{a, j, b}, by omega⟩ = 0 := by
          rcases hlam01 ⟨{a, j, b}, by omega⟩ with h0 | h1'
          · exact h0
          · exfalso; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc3⟩, by omega, h1'⟩)
        simp [h0]
    have hsum_pairs : ∑ j ∈ Finset.univ.erase a, ∑ b ∈ (Finset.univ.erase a).erase j,
        (if ({a, j, b} : Finset (Fin (q * q + 2))) ∈ T_act then (1 : ℕ) else 0) = 2 * degT a := by
      have hswap : ∀ j ∈ Finset.univ.erase a, ∀ b ∈ (Finset.univ.erase a).erase j,
          (if ({a, j, b} : Finset (Fin (q * q + 2))) ∈ T_act then (1 : ℕ) else 0) =
          ∑ T ∈ T_act.filter (fun T => a ∈ T), if T = {a, j, b} then 1 else 0 := by
        intro j _ b _
        by_cases hm' : ({a, j, b} : Finset (Fin (q * q + 2))) ∈ T_act
        · rw [if_pos hm', Finset.sum_eq_single {a, j, b}]
          · simp
          · intro T _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hm', by simp⟩) hnot
        · rw [if_neg hm']; symm; refine Finset.sum_eq_zero fun T hT => ?_
          have hne : T ≠ {a, j, b} := fun h => hm' (h ▸ (Finset.mem_filter.mp hT).1)
          simp [hne]
      calc ∑ j ∈ Finset.univ.erase a, ∑ b ∈ (Finset.univ.erase a).erase j,
            (if ({a, j, b} : Finset (Fin (q * q + 2))) ∈ T_act then (1 : ℕ) else 0)
          = ∑ j ∈ Finset.univ.erase a, ∑ b ∈ (Finset.univ.erase a).erase j,
              ∑ T ∈ T_act.filter (fun T => a ∈ T), if T = {a, j, b} then 1 else 0 :=
            Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun b hb => hswap j hj b hb
        _ = ∑ T ∈ T_act.filter (fun T => a ∈ T),
              ∑ j ∈ Finset.univ.erase a, ∑ b ∈ (Finset.univ.erase a).erase j,
                if T = {a, j, b} then (1 : ℕ) else 0 := by
            trans ∑ j ∈ Finset.univ.erase a, ∑ T ∈ T_act.filter (fun T => a ∈ T),
                ∑ b ∈ (Finset.univ.erase a).erase j, if T = {a, j, b} then (1 : ℕ) else 0
            · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ _T ∈ T_act.filter (fun T => a ∈ T), 2 := by
            refine Finset.sum_congr rfl fun T hT => ?_
            have haT : a ∈ T := (Finset.mem_filter.mp hT).2
            have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1).2
            have hTer : (T.erase a).card = 2 := by rw [Finset.card_erase_of_mem haT, hT3]
            obtain ⟨x, y, hxy, hTxy⟩ := Finset.card_eq_two.mp hTer
            have hxa : x ≠ a := Finset.ne_of_mem_erase (hTxy ▸ Finset.mem_insert_self x _)
            have hya : y ≠ a := Finset.ne_of_mem_erase (hTxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
            have hTeq : T = {a, x, y} := by
              ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hz; by_cases hza : z = a
                · exact Or.inl hza
                · have hz' : z ∈ ({x, y} : Finset (Fin (q * q + 2))) := hTxy ▸ Finset.mem_erase.mpr ⟨hza, hz⟩
                  exact Or.inr (by simpa [Finset.mem_insert, Finset.mem_singleton] using hz')
              · rintro (hz | hz | hz)
                · rw [hz]; exact haT
                · rw [hz]; exact Finset.mem_of_mem_erase (hTxy ▸ Finset.mem_insert_self x _)
                · rw [hz]; exact Finset.mem_of_mem_erase (hTxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
            have hsub2 : ({x, y} : Finset (Fin (q * q + 2))) ⊆ Finset.univ.erase a := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> exact Finset.mem_erase.mpr ⟨by assumption, Finset.mem_univ _⟩
            rw [← Finset.sum_subset hsub2]
            · rw [Finset.sum_pair hxy]
              have h1x : ∑ b ∈ (Finset.univ.erase a).erase x, (if T = {a, x, b} then (1 : ℕ) else 0) = 1 := by
                rw [Finset.sum_eq_single y]
                · simp [hTeq]
                · intro b _ hby
                  have hne : T ≠ {a, x, b} := by
                    intro heq; have : y ∈ ({a, x, b} : Finset (Fin (q * q + 2))) := heq ▸ (hTeq ▸ by simp)
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with rfl | rfl | rfl
                    · exact hya rfl
                    · exact hxy rfl
                    · exact hby rfl
                  simp [hne]
                · intro h; exact absurd (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_erase.mpr ⟨hya, Finset.mem_univ y⟩⟩) h
              have h1y : ∑ b ∈ (Finset.univ.erase a).erase y, (if T = {a, y, b} then (1 : ℕ) else 0) = 1 := by
                rw [Finset.sum_eq_single x]
                · have : ({a, y, x} : Finset (Fin (q * q + 2))) = {a, x, y} := by ext z; simp; tauto
                  simp [hTeq, this]
                · intro b _ hbx
                  have hne : T ≠ {a, y, b} := by
                    intro heq; have : x ∈ ({a, y, b} : Finset (Fin (q * q + 2))) := heq ▸ (hTeq ▸ by simp)
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with rfl | rfl | rfl
                    · exact hxa rfl
                    · exact hxy rfl
                    · exact hbx rfl
                  simp [hne]
                · intro h; exact absurd (Finset.mem_erase.mpr ⟨hxy, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩) h
              rw [h1x, h1y]
            · intro j hj hnot
              refine Finset.sum_eq_zero fun b _ => ?_
              have hne : T ≠ {a, j, b} := by
                intro heq; have : j ∈ T := heq ▸ by simp
                rw [hTeq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this hnot
                rcases this with rfl | rfl | rfl
                · exact Finset.ne_of_mem_erase hj rfl
                · exact hnot (Or.inl rfl)
                · exact hnot (Or.inr rfl)
              simp [hne]
        _ = 2 * degT a := by simp [degT, mul_comm]
    have hTaR : Ta a * R = (((Q + 1 : ℕ) : ℂ) - ((2 * degT a : ℕ) : ℂ)) • R := by
      simp only [hTa_def, Finset.sum_mul, Matrix.sub_mul, hPremA_R a]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      have hns : (q * q + 2 - 1) • R = ((Q + 1 : ℕ) : ℂ) • R := by
        dsimp only [Q]
        exact (Nat.cast_smul_eq_nsmul ℂ (q * q + 1) R).symm
      rw [hns]
      have hsum2 : ∑ j ∈ Finset.univ.erase a, ∑ b ∈ (Finset.univ.erase a).erase j, Ea a j b * R =
          ((2 * degT a : ℕ) : ℂ) • R := by
        rw [← hsum_pairs, Nat.cast_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Nat.cast_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hEa_R j b (Finset.ne_of_mem_erase hj) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb))
          (Finset.ne_of_mem_erase hb).symm]
        by_cases hm' : ({a, j, b} : Finset (Fin (q * q + 2))) ∈ T_act <;> simp [hm']
      rw [hsum2, ← sub_smul]
    have hinner : (((Q + 1 : ℕ) : ℂ) • PremA a - Ta a) * R = ((2 * degT a : ℕ) : ℂ) • R := by
      rw [Matrix.sub_mul, Matrix.smul_mul, hPremA_R a, hTaR, ← sub_smul]
      congr 1; ring
    have houter : (Ta a - PremA a) * R = (((Q : ℕ) : ℂ) - ((2 * degT a : ℕ) : ℂ)) • R := by
      calc (Ta a - PremA a) * R
          = (((Q + 1 : ℕ) : ℂ) - ((2 * degT a : ℕ) : ℂ)) • R - (1 : ℂ) • R := by
            rw [Matrix.sub_mul, hTaR, hPremA_R a, one_smul]
        _ = ((((Q + 1 : ℕ) : ℂ) - ((2 * degT a : ℕ) : ℂ)) - 1) • R := (sub_smul _ _ _).symm
        _ = (((Q : ℕ) : ℂ) - ((2 * degT a : ℕ) : ℂ)) • R := by congr 1; push_cast; ring
    have hqR : ((((Q : ℕ) : ℂ) - ((2 * degT a : ℕ) : ℂ)) * ((2 * degT a : ℕ) : ℂ)) • R = 0 := by
      calc _ = ((2 * degT a : ℕ) : ℂ) • ((Ta a - PremA a) * R) := by rw [houter, smul_smul, mul_comm]
        _ = (Ta a - PremA a) * (((2 * degT a : ℕ) : ℂ) • R) := (Matrix.mul_smul _ _ _).symm
        _ = ((Ta a - PremA a) * (((Q + 1 : ℕ) : ℂ) • PremA a - Ta a)) * R := by rw [← hinner, Matrix.mul_assoc]
        _ = 0 := by rw [hTa_quad a, Matrix.zero_mul]
    have hprod0 := (smul_eq_zero.mp hqR).resolve_right hRne
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · right
      have h1' : ((2 * degT a : ℕ) : ℂ) = ((Q : ℕ) : ℂ) := by linear_combination -h1
      exact_mod_cast h1'
    · left
      have h2'' : 2 * degT a = 0 := by exact_mod_cast h2
      omega
  have hdisj_triples : ∀ T₁ ∈ T_act, ∀ T₂ ∈ T_act, T₁ ≠ T₂ → (T₁ ∩ T₂).card ≤ 1 := by
    intro T₁ hT₁ T₂ hT₂ hne
    by_contra hgt
    have h1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₁).1).2
    have h2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₂).1).2
    have hU4 : (T₁ ∪ T₂).card ≤ 4 := by
      have := Finset.card_union_add_card_inter T₁ T₂; omega
    have h0 := hE_disj3 T₁ T₂ h1 h2 hne hU4
    obtain ⟨_, hT₁c, hlam1⟩ := Finset.mem_filter.mp hT₁
    obtain ⟨_, hT₂c, hlam2⟩ := Finset.mem_filter.mp hT₂
    have hR0 : R = 0 := by
      calc R = (1 : ℂ) • R := (one_smul _ _).symm
        _ = E3 ⟨T₁, hT₁c⟩ * (E3 ⟨T₂, hT₂c⟩ * R) := by rw [hlam ⟨T₂, hT₂c⟩, hlam2, Nat.cast_one, one_smul, hlam ⟨T₁, hT₁c⟩, hlam1, Nat.cast_one, one_smul]
        _ = (E T₁ * E T₂) * R := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    exact hRne hR0
  have hj0_deg : 2 * degT j0 = Q := by
    have hpos : 0 < degT j0 := Finset.card_pos.mpr ⟨Z0, Finset.mem_filter.mpr ⟨hZ0_act, Finset.mem_insert_self j0 _⟩⟩
    exact (hdegT_dich j0).resolve_left (by omega)
  have hall_deg : ∀ a : Fin (q * q + 2), a ≠ i0 → 2 * degT a = Q := by
    intro a hai
    by_cases haj : a = j0
    · rw [haj]; exact hj0_deg
    · set Tj0 := T_act.filter (fun T => j0 ∈ T)
      set cov := Tj0.biUnion (fun T => T.erase j0)
      have hcov_sub : cov ⊆ (Finset.univ.erase i0).erase j0 := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨T, hT, hxT⟩
        exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hxT,
          Finset.mem_erase.mpr ⟨fun h => hi0_deg T (Finset.mem_filter.mp hT).1 (h ▸ Finset.mem_of_mem_erase hxT),
            Finset.mem_univ x⟩⟩
      have hcov_card : cov.card = Q := by
        rw [Finset.card_biUnion]
        · have hsum2 : ∑ T ∈ Tj0, (T.erase j0).card = 2 * degT j0 := by
            rw [show 2 * degT j0 = ∑ _T ∈ Tj0, 2 by simp [Tj0, degT, mul_comm]]
            refine Finset.sum_congr rfl fun T hT => ?_
            have hT3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1).2
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hT).2, hT3]
          rw [hsum2, hj0_deg]
        · intro T₁ hT₁ T₂ hT₂ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have hxj : x ≠ j0 := Finset.ne_of_mem_erase hx1
          have hsub : ({j0, x} : Finset (Fin (q * q + 2))) ⊆ T₁ ∩ T₂ := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hT₁).2, (Finset.mem_filter.mp hT₂).2⟩
            · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx1, Finset.mem_of_mem_erase hx2⟩
          have hle := hdisj_triples T₁ (Finset.mem_filter.mp hT₁).1 T₂ (Finset.mem_filter.mp hT₂).1 hne
          have hge := Finset.card_le_card hsub
          rw [Finset.card_pair hxj.symm] at hge; omega
      have hcov_eq : cov = (Finset.univ.erase i0).erase j0 := by
        apply Finset.eq_of_subset_of_card_le hcov_sub
        rw [hcov_card, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj0i0, Finset.mem_univ j0⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
        dsimp [Q]; omega
      have ha_cov : a ∈ cov := hcov_eq ▸ Finset.mem_erase.mpr ⟨haj, Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩⟩
      rcases Finset.mem_biUnion.mp ha_cov with ⟨T, hT, haT⟩
      have hpos : 0 < degT a := Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hT).1, Finset.mem_of_mem_erase haT⟩⟩
      exact (hdegT_dich a).resolve_left (by omega)
  have hinc : 3 * T_act.card = ∑ a ∈ Finset.univ.erase i0, degT a := by
    calc 3 * T_act.card = ∑ _T ∈ T_act, 3 := by simp [mul_comm]
      _ = ∑ T ∈ T_act, ((Finset.univ.erase i0).filter (fun a => a ∈ T)).card := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hT3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
          have hf : (Finset.univ.erase i0).filter (fun a => a ∈ T) = T := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h => h.2, fun hx => ⟨fun h => hi0_deg T hT (h ▸ hx), hx⟩⟩
          rw [hf, hT3]
      _ = ∑ a ∈ Finset.univ.erase i0, degT a := by
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => by dsimp only [degT]; rw [Finset.card_filter]
  have h6 : 6 * T_act.card = (Q + 1) * Q := by
    calc 6 * T_act.card = 2 * (3 * T_act.card) := by ring
      _ = ∑ a ∈ Finset.univ.erase i0, (2 * degT a) := by rw [hinc, Finset.mul_sum]
      _ = ∑ _a ∈ Finset.univ.erase i0, Q := Finset.sum_congr rfl fun a ha => hall_deg a (Finset.ne_of_mem_erase ha)
      _ = (Q + 1) * Q := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          dsimp [Q]
  have h3dvd : 3 ∣ (Q + 1) * Q := ⟨2 * T_act.card, by linarith⟩
  have hmod : ((Q + 1) * Q) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
  have hq3 : q % 3 = 1 ∨ q % 3 = 2 := by
    have : q % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hQmod : Q % 3 = 1 := by
    dsimp only [Q]
    rcases hq3 with h | h <;> rw [Nat.mul_mod, h] <;> norm_num
  rw [Nat.mul_mod, Nat.add_mod, hQmod] at hmod
  norm_num at hmod

private lemma proj_quad_idem_abstract {M : Type*} [Fintype M] [DecidableEq M]
    {T P : Matrix M M ℂ} {Q : ℕ} (hQ0 : (Q : ℂ) ≠ 0)
    (hPI : P * P = P) (hTP : T * P = T) (hPT : P * T = T)
    (hquad : (T - P) * (((Q + 1 : ℕ) : ℂ) • P - T) = 0) :
    ((Q : ℂ)⁻¹ • (T - P)) * ((Q : ℂ)⁻¹ • (T - P)) = (Q : ℂ)⁻¹ • (T - P) := by
  have h1 : (T - P) * (((Q + 1 : ℕ) : ℂ) • P - T) =
      (((Q + 1 : ℕ) : ℂ) • T - T * T) - (((Q + 1 : ℕ) : ℂ) • P - T) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, smul_sub, hTP, hPT, hPI]
    abel
  have h2 : (T - P) * (T - P) = T * T - T - T + P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, hTP, hPT, hPI]; abel
  have hdiff : (T - P) * (T - P) - (Q : ℂ) • (T - P) = -((T - P) * (((Q + 1 : ℕ) : ℂ) • P - T)) := by
    rw [h1, h2, show ((Q + 1 : ℕ) : ℂ) = (Q : ℂ) + 1 by push_cast; ring, add_smul, add_smul,
      one_smul, one_smul, smul_sub]
    abel
  rw [hquad, neg_zero] at hdiff
  have hsq : (T - P) * (T - P) = (Q : ℂ) • (T - P) := sub_eq_zero.mp hdiff
  simp only [Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul]
  rw [inv_mul_cancel₀ hQ0, mul_one]

set_option maxHeartbeats 3200000 in
private lemma commuting_d5_even_not_div3_core {q : ℕ} {B : UnitaryErrorBasis q}
    {P' : Op (q * q + 2) q} (hq4 : 4 ≤ q) (hQ_even : Even (q * q)) (h3 : ¬ (3 ∣ q))
    (hP5 : IsQMDSCode (q * q + 2) q 5 B P')
    (hcomm5 : ∀ S₁ S₂ : Finset (Fin (q * q + 2)), S₁.card = 3 → S₂.card = 3 →
      liftedReduced S₁ P' * liftedReduced S₂ P' = liftedReduced S₂ P' * liftedReduced S₁ P') : False := by
  have hQ16 : 16 ≤ q * q := by nlinarith
  let Q := q * q
  let K := qmdsK (q * q + 2) q 5
  have hKpos : 0 < K := qmdsK_pos B.hq
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have hcomm_E := ((qmds_poly_recovery hP5 (by omega)).2 hcomm5).2
  let ι3 := {S : Finset (Fin (q * q + 2)) // S.card ≤ 3}
  let E3 : ι3 → Op (q * q + 2) q := fun S => exactErrorOp B S.1 P'
  have hE_proj : ∀ S : Finset (Fin (q * q + 2)), S.card ≤ 4 →
      (exactErrorOp B S P')ᴴ = exactErrorOp B S P' ∧
      exactErrorOp B S P' * exactErrorOp B S P' = exactErrorOp B S P' ∧
      (exactErrorOp B S P').trace = ((qmdsK (q * q + 2) q 5 * (q * q - 1) ^ S.card : ℕ) : ℂ) :=
    fun S hS => exactErrorOp_proj hP5 hS
  have hE3H : ∀ S : ι3, (E3 S)ᴴ = E3 S := fun S => (hE_proj S.1 (by have := S.2; omega)).1
  have hE3I : ∀ S : ι3, E3 S * E3 S = E3 S := fun S => (hE_proj S.1 (by have := S.2; omega)).2.1
  have hE3_comm : ∀ S₁ S₂ : ι3, E3 S₁ * E3 S₂ = E3 S₂ * E3 S₁ := fun S₁ S₂ =>
    hcomm_E S₁.1 S₂.1 S₁.2 S₂.2
  have hTa_quad : ∀ a : Fin (q * q + 2),
      (d5Ta B P' a - d5PremA B P' a) * (((Q + 1 : ℕ) : ℂ) • d5PremA B P' a - d5Ta B P' a) = 0 :=
    commuting_d5_even_Ta_quad hq4 hQ_even hP5 hcomm5
  -- Now fix i = 0 and triple Z = {1, 2, 3} ⊂ univ.erase 0!
  let i0 : Fin (q * q + 2) := ⟨0, by omega⟩
  let j0 : Fin (q * q + 2) := ⟨1, by omega⟩
  let k0 : Fin (q * q + 2) := ⟨2, by omega⟩
  let l0 : Fin (q * q + 2) := ⟨3, by omega⟩
  let Z0 : Finset (Fin (q * q + 2)) := {j0, k0, l0}
  have hZ0_card : Z0.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [j0, k0, l0, Fin.ext_iff]),
        Finset.card_pair (by simp [k0, l0, Fin.ext_iff])]
  have hi0_not : i0 ∉ Z0 := by simp [Z0, i0, j0, k0, l0, Fin.ext_iff]
  -- Define N0 := Q⁻¹ • (Ta i0 - PremA i0): a Hermitian projector ≤ PremA i0 commuting with all E3!
  set N0 : Op (q * q + 2) q := (Q : ℂ)⁻¹ • (d5Ta B P' i0 - d5PremA B P' i0)
  have hm0 := d5_unmatched_moments (by omega) hP5 i0
  have hN0_H : N0ᴴ = N0 := by
    have hTaH : (d5Ta B P' i0)ᴴ = d5Ta B P' i0 := by
      simp only [d5Ta, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun j hj => (hm0.2.2.2.2.2.2.1 j (Finset.ne_of_mem_erase hj)).1
    simp [N0, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hTaH, hm0.1]
  have hN0_I : N0 * N0 = N0 := by
    have hquad := hTa_quad i0
    have hTaP : d5Ta B P' i0 * d5PremA B P' i0 = d5Ta B P' i0 := by
      simp only [d5Ta, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => (hm0.2.2.2.2.2.2.1 j (Finset.ne_of_mem_erase hj)).2.2.1
    have hPTa : d5PremA B P' i0 * d5Ta B P' i0 = d5Ta B P' i0 := by
      have hTaH : (d5Ta B P' i0)ᴴ = d5Ta B P' i0 := by
        simp only [d5Ta, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun j hj => (hm0.2.2.2.2.2.2.1 j (Finset.ne_of_mem_erase hj)).1
      have := congr_arg Matrix.conjTranspose hTaP
      simpa [Matrix.conjTranspose_mul, hm0.1, hTaH] using this
    exact proj_quad_idem_abstract hQ0 hm0.2.1 hTaP hPTa hquad
  -- Show N0 * E_{Z0} ≠ 0 by computing Tr(N0 * E_{Z0}) = (Q - 1) K > 0!
  -- First: N0 * Ea i0 x y = 0 for all x, y ≠ i0 (x ≠ y)!
  have hN0_Ea : ∀ x y : Fin (q * q + 2), x ≠ i0 → y ≠ i0 → x ≠ y → N0 * d5Ea B P' i0 x y = 0 := by
    intro x y hxi hyi hxy
    -- Since Ta i0 * N0 = (Q + 1) • N0, ∑_{j ≠ i0} (PremA i0 - Ua i0 j) * N0 = 0!
    -- Equivalently, (PremA i0 - Ua i0 x) * N0 = 0 (sum of Hermitian projectors with trace 0!).
    -- Even simpler: compute Tr(N0 * Ea i0 x y) directly? No, N0 * (PremA - Ua x) = 0 from Tr = 0!
    have hTaN : d5Ta B P' i0 * N0 = ((Q + 1 : ℕ) : ℂ) • N0 := by
      have hTaP : d5Ta B P' i0 * d5PremA B P' i0 = d5Ta B P' i0 := by
        simp only [d5Ta, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j hj => (hm0.2.2.2.2.2.2.1 j (Finset.ne_of_mem_erase hj)).2.2.1
      have hPN0 : d5PremA B P' i0 * N0 = N0 := by
        have hPTa : d5PremA B P' i0 * d5Ta B P' i0 = d5Ta B P' i0 := by
          have hTaH : (d5Ta B P' i0)ᴴ = d5Ta B P' i0 := by
            simp only [d5Ta, Matrix.conjTranspose_sum]
            exact Finset.sum_congr rfl fun j hj => (hm0.2.2.2.2.2.2.1 j (Finset.ne_of_mem_erase hj)).1
          have := congr_arg Matrix.conjTranspose hTaP
          simpa [Matrix.conjTranspose_mul, hm0.1, hTaH] using this
        simp only [N0, Matrix.mul_smul, Matrix.mul_sub, hPTa, hm0.2.1]
      have hdiff : d5Ta B P' i0 * N0 - N0 = (Q : ℂ) • N0 := by
        calc d5Ta B P' i0 * N0 - N0 = (d5Ta B P' i0 - d5PremA B P' i0) * N0 := by
              rw [Matrix.sub_mul, hPN0]
          _ = (Q : ℂ) • (N0 * N0) := by simp only [N0, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hQ0, one_smul]
          _ = (Q : ℂ) • N0 := by rw [hN0_I]
      rw [show ((Q + 1 : ℕ) : ℂ) • N0 = (Q : ℂ) • N0 + N0 by
        rw [show ((Q + 1 : ℕ) : ℂ) = (Q : ℂ) + 1 by push_cast; ring, add_smul, one_smul]]
      exact eq_add_of_sub_eq hdiff
    -- So ∑_{j ≠ i0} ∑_{b ≠ i0, j} Ea i0 j b * N0 = 0!
    have hsum_zero : ∑ j ∈ Finset.univ.erase i0, ∑ b ∈ (Finset.univ.erase i0).erase j,
        d5Ea B P' i0 j b * N0 = 0 := by
      have hPN0 : d5PremA B P' i0 * N0 = N0 := by
        have hTaP : d5Ta B P' i0 * d5PremA B P' i0 = d5Ta B P' i0 := by
          simp only [d5Ta, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j hj => (hm0.2.2.2.2.2.2.1 j (Finset.ne_of_mem_erase hj)).2.2.1
        have hPTa : d5PremA B P' i0 * d5Ta B P' i0 = d5Ta B P' i0 := by
          have hTaH : (d5Ta B P' i0)ᴴ = d5Ta B P' i0 := by
            simp only [d5Ta, Matrix.conjTranspose_sum]
            exact Finset.sum_congr rfl fun j hj => (hm0.2.2.2.2.2.2.1 j (Finset.ne_of_mem_erase hj)).1
          have := congr_arg Matrix.conjTranspose hTaP
          simpa [Matrix.conjTranspose_mul, hm0.1, hTaH] using this
        simp only [N0, Matrix.mul_smul, Matrix.mul_sub, hPTa, hm0.2.1]
      have h1 : (((Q + 1 : ℕ) : ℂ) • N0) - d5Ta B P' i0 * N0 = 0 := by rw [hTaN, sub_self]
      have h2 : d5Ta B P' i0 * N0 = (((Q + 1 : ℕ) : ℂ) • N0) -
          ∑ j ∈ Finset.univ.erase i0, ∑ b ∈ (Finset.univ.erase i0).erase j, d5Ea B P' i0 j b * N0 := by
        simp only [d5Ta, d5Ua, Finset.sum_mul, Matrix.sub_mul, hPN0]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin]
        have hns : (q * q + 2 - 1) • N0 = ((Q + 1 : ℕ) : ℂ) • N0 := by
          dsimp only [Q]
          exact (Nat.cast_smul_eq_nsmul ℂ (q * q + 1) N0).symm
        rw [hns]
      rw [h2] at h1; simpa using h1
    -- Each Ea i0 j b * N0 is a Hermitian projector (since Ea commutes with N0!), so trace sum = 0 forces each = 0!
    have hEaN_comm : ∀ j b, j ≠ i0 → b ≠ i0 → j ≠ b → d5Ea B P' i0 j b * N0 = N0 * d5Ea B P' i0 j b := by
      intro j b hji hbi hjb
      have hcomm_all : ∀ S : Finset (Fin (q * q + 2)), S.card ≤ 3 → exactErrorOp B S P' * N0 = N0 * exactErrorOp B S P' := by
        intro S hS
        have hP_c : exactErrorOp B S P' * d5PremA B P' i0 = d5PremA B P' i0 * exactErrorOp B S P' := by
          have h1 : exactErrorOp B S P' * liftedReduced {i0} P' = liftedReduced {i0} P' * exactErrorOp B S P' := by
            rw [liftedReduced_eq_sum_exactErrorOp B {i0} P', Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun U hU =>
              hcomm_E S U hS ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans (by simp))
          have h2 : exactErrorOp B S P' * (∑ j' ∈ Finset.univ.erase i0, (exactErrorOp B {j'} P' + exactErrorOp B {i0, j'} P')) =
              (∑ j' ∈ Finset.univ.erase i0, (exactErrorOp B {j'} P' + exactErrorOp B {i0, j'} P')) * exactErrorOp B S P' := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j' hj' => by
              simp only [Matrix.mul_add, Matrix.add_mul, hcomm_E S {j'} hS (by simp),
                hcomm_E S {i0, j'} hS (by rw [Finset.card_pair (Finset.ne_of_mem_erase hj').symm]; omega)]
          simp only [d5PremA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, h1, h2]
        have hT_c : exactErrorOp B S P' * d5Ta B P' i0 = d5Ta B P' i0 * exactErrorOp B S P' := by
          simp only [d5Ta, d5Ua, d5Ea, Finset.mul_sum, Finset.sum_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_add, Matrix.add_mul]
          refine Finset.sum_congr rfl fun j' hj' => ?_
          have hsum_eq : ∑ b' ∈ (Finset.univ.erase i0).erase j',
              (exactErrorOp B S P' * exactErrorOp B {j', b'} P' + exactErrorOp B S P' * exactErrorOp B {i0, j', b'} P') =
              ∑ b' ∈ (Finset.univ.erase i0).erase j',
              (exactErrorOp B {j', b'} P' * exactErrorOp B S P' + exactErrorOp B {i0, j', b'} P' * exactErrorOp B S P') :=
            Finset.sum_congr rfl fun b' hb' => by
              rw [hcomm_E S {j', b'} hS (by rw [Finset.card_pair (Finset.ne_of_mem_erase hb').symm]; omega),
                  hcomm_E S {i0, j', b'} hS Finset.card_le_three]
          rw [hP_c, hsum_eq]
        simp only [N0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hT_c, hP_c]
      simp only [d5Ea, Matrix.add_mul, Matrix.mul_add,
        hcomm_all {j, b} (by rw [Finset.card_pair hjb]; omega),
        hcomm_all {i0, j, b} Finset.card_le_three]
    have htr_sum : ∑ j ∈ Finset.univ.erase i0, ∑ b ∈ (Finset.univ.erase i0).erase j,
        (d5Ea B P' i0 j b * N0).trace.re = 0 := by
      have := congr_arg (fun M => M.trace.re) hsum_zero
      simpa [Matrix.trace_sum, complex_re_sum] using this
    have hEaN_proj : ∀ j b, j ≠ i0 → b ≠ i0 → j ≠ b →
        (d5Ea B P' i0 j b * N0)ᴴ = d5Ea B P' i0 j b * N0 ∧
        (d5Ea B P' i0 j b * N0) * (d5Ea B P' i0 j b * N0) = d5Ea B P' i0 j b * N0 ∧
        0 ≤ (d5Ea B P' i0 j b * N0).trace.re := by
      intro j b hji hbi hjb
      have hEp := hm0.2.2.2.1 j b hji hbi hjb
      have hc := hEaN_comm j b hji hbi hjb
      have hH : (d5Ea B P' i0 j b * N0)ᴴ = d5Ea B P' i0 j b * N0 := by
        rw [Matrix.conjTranspose_mul, hN0_H, hEp.1, ← hc]
      have hI : (d5Ea B P' i0 j b * N0) * (d5Ea B P' i0 j b * N0) = d5Ea B P' i0 j b * N0 := by
        calc _ = d5Ea B P' i0 j b * (N0 * d5Ea B P' i0 j b) * N0 := by simp only [Matrix.mul_assoc]
          _ = (d5Ea B P' i0 j b * d5Ea B P' i0 j b) * (N0 * N0) := by rw [← hc]; simp only [Matrix.mul_assoc]
          _ = d5Ea B P' i0 j b * N0 := by rw [hEp.2.1, hN0_I]
      have hnn : 0 ≤ (d5Ea B P' i0 j b * N0).trace.re := by
        rw [show (d5Ea B P' i0 j b * N0).trace.re = ((d5Ea B P' i0 j b * N0)ᴴ * (d5Ea B P' i0 j b * N0)).trace.re by
          rw [hH, hI]]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, complex_re_sum]
        exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => by rw [mul_comm]; exact normSqC_nonneg _
      exact ⟨hH, hI, hnn⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => Finset.sum_nonneg fun b hb =>
      (hEaN_proj j b (Finset.ne_of_mem_erase hj) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb))
        (Finset.ne_of_mem_erase hb).symm).2.2).mp htr_sum x (Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b hb =>
      (hEaN_proj x b hxi (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb))
        (Finset.ne_of_mem_erase hb).symm).2.2).mp h1 y (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_erase.mpr ⟨hyi, Finset.mem_univ y⟩⟩)
    have hproj := hEaN_proj x y hxi hyi hxy
    have htr_im : (d5Ea B P' i0 x y * N0).trace.im = 0 := by
      rw [show (d5Ea B P' i0 x y * N0).trace = ((d5Ea B P' i0 x y * N0)ᴴ * (d5Ea B P' i0 x y * N0)).trace by
        rw [hproj.1, hproj.2.1]]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [complex_im_sum]; refine Finset.sum_eq_zero fun r _ => ?_
      rw [complex_im_sum]; refine Finset.sum_eq_zero fun c _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj]; simp
    rw [← hEaN_comm x y hxi hyi hxy]
    exact proj_eq_zero_of_trace_eq_zero hproj.1 hproj.2.1 (Complex.ext h2 htr_im)
  -- Therefore N0 * Π_{Z0} = N0 * E_{Z0}!
  have hN0_PiZ0 : N0 * liftedReduced Z0 P' = N0 * exactErrorOp B Z0 P' := by
    have hN0P : N0 * d5PremA B P' i0 = N0 := by
      have hTaP : d5Ta B P' i0 * d5PremA B P' i0 = d5Ta B P' i0 := by
        simp only [d5Ta, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j hj => (hm0.2.2.2.2.2.2.1 j (Finset.ne_of_mem_erase hj)).2.2.1
      simp only [N0, Matrix.smul_mul, Matrix.sub_mul, hTaP, hm0.2.1]
    rw [liftedReduced_eq_sum_exactErrorOp B Z0 P', Finset.mul_sum, Finset.sum_eq_single Z0]
    · intro U hU hUne
      have hUsub : U ⊆ Z0 := Finset.mem_powerset.mp hU
      have hUlt : U.card < 3 := by
        rw [← hZ0_card]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUsub, hUne⟩)
      have hi0U : i0 ∉ U := fun h => hi0_not (hUsub h)
      interval_cases hUc : U.card
      · -- U = ∅: PremA i0 * P' = 0
        rw [Finset.card_eq_zero.mp hUc, exactErrorOp_empty, ← hN0P, Matrix.mul_assoc]
        have hPP : d5PremA B P' i0 * P' = 0 := by
          have := hm0.2.2.2.1 j0 k0 (by simp [j0, i0, Fin.ext_iff]) (by simp [k0, i0, Fin.ext_iff]) (by simp [j0, k0, Fin.ext_iff])
          -- Directly: PremA i0 = 1 - Π_{i0} - ∑ Dj, and Π_{i0} * P' = P', Dj * P' = 0!
          have hPiP : liftedReduced {i0} P' * P' = P' := by
            rw [liftedReduced_eq_sum_exactErrorOp B {i0} P']
            have hpow : ({i0} : Finset (Fin (q * q + 2))).powerset = {∅, {i0}} := by
              ext S; simp [Finset.subset_singleton_iff]
            rw [hpow, Finset.sum_pair (by simp), exactErrorOp_empty, Matrix.add_mul, hP5.idem,
              exactErrorOp_mul_P_eq_zero hP5 (by simp) (by simp), add_zero]
          simp only [d5PremA, Matrix.sub_mul, Matrix.one_mul, hPiP, sub_self, zero_sub, Finset.sum_mul, Matrix.add_mul]
          rw [neg_eq_zero]; refine Finset.sum_eq_zero fun j hj => ?_
          rw [exactErrorOp_mul_P_eq_zero hP5 (by simp) (by simp),
            exactErrorOp_mul_P_eq_zero hP5 (by rw [Finset.card_pair (Finset.ne_of_mem_erase hj).symm]; omega) (by simp), add_zero]
        rw [hPP, Matrix.mul_zero]
      · -- |U| = 1: U = {x}, x ≠ i0, PremA i0 * G_x = 0!
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hUc
        have hxi : x ≠ i0 := fun h => hi0U (h ▸ Finset.mem_singleton_self x)
        rw [← hN0P, Matrix.mul_assoc]
        have hPG : d5PremA B P' i0 * exactErrorOp B {x} P' = 0 := by
          simp only [d5PremA, Matrix.sub_mul, Matrix.one_mul, Finset.sum_mul, Matrix.add_mul]
          have h1 : liftedReduced {i0} P' * exactErrorOp B {x} P' = 0 := by
            rw [liftedReduced_eq_sum_exactErrorOp B {i0} P', Finset.sum_mul]
            refine Finset.sum_eq_zero fun V hV => ?_
            have hVsub := Finset.mem_powerset.mp hV
            exact exactErrorOp_mul_eq_zero hP5
              ((Finset.card_union_le _ _).trans (by have := Finset.card_le_card hVsub; simp at this ⊢; omega))
              (fun h => by have : x ∈ ({i0} : Finset (Fin (q * q + 2))) := hVsub (h ▸ Finset.mem_singleton_self x); exact hxi (Finset.mem_singleton.mp this))
          have h2 : ∑ j ∈ Finset.univ.erase i0,
              (exactErrorOp B {j} P' * exactErrorOp B {x} P' + exactErrorOp B {i0, j} P' * exactErrorOp B {x} P') =
              exactErrorOp B {x} P' := by
            rw [Finset.sum_eq_single x]
            · rw [(exactErrorOp_proj hP5 (by simp)).2.1,
                exactErrorOp_mul_eq_zero hP5 ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair hxi.symm]; simp))
                  (fun h => by have := congr_arg Finset.card h; rw [Finset.card_pair hxi.symm, Finset.card_singleton] at this; omega),
                add_zero]
            · intro j hj hje
              rw [exactErrorOp_mul_eq_zero hP5 ((Finset.card_union_le _ _).trans (by simp))
                  (fun h => hje (Finset.singleton_injective h)),
                exactErrorOp_mul_eq_zero hP5 ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair (Finset.ne_of_mem_erase hj).symm]; simp))
                  (fun h => by have := congr_arg Finset.card h; rw [Finset.card_pair (Finset.ne_of_mem_erase hj).symm, Finset.card_singleton] at this; omega),
                add_zero]
            · intro h; exact absurd (Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩) h
          rw [h1, h2, sub_zero, sub_self]
        rw [hPG, Matrix.mul_zero]
      · -- |U| = 2: U = {x, y}, x, y ≠ i0, N0 * H_{x, y} = N0 * Ea i0 x y * H_{x, y} = 0!
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hUc
        have hxi : x ≠ i0 := fun h => hi0U (h ▸ Finset.mem_insert_self x _)
        have hyi : y ≠ i0 := fun h => hi0U (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        have hmulH : d5Ea B P' i0 x y * exactErrorOp B {x, y} P' = exactErrorOp B {x, y} P' := by
          simp only [d5Ea, Matrix.add_mul, (exactErrorOp_proj hP5 (by rw [Finset.card_pair hxy]; omega)).2.1]
          have hcard3 : ({i0, x, y} : Finset (Fin (q * q + 2))).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hxi.symm, hyi.symm]), Finset.card_pair hxy]
          have hunion : ({i0, x, y} : Finset (Fin (q * q + 2))) ∪ {x, y} = {i0, x, y} := by
            ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.elim id Or.inr, Or.inl⟩
          have h0_mul : exactErrorOp B {i0, x, y} P' * exactErrorOp B {x, y} P' = 0 :=
            exactErrorOp_mul_eq_zero hP5 (by rw [hunion, hcard3]; omega)
              (fun h => by have := congr_arg Finset.card h; rw [hcard3, Finset.card_pair hxy] at this; omega)
          rw [h0_mul, add_zero]
        rw [← hmulH, ← Matrix.mul_assoc, hN0_Ea x y hxi hyi hxy, Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_powerset.mpr le_rfl) h
  -- Compute Tr(N0 * E_{Z0}) = (Q - 1) K > 0, so N0 * E_{Z0} ≠ 0!
  have hN0_EZ0_tr : (N0 * exactErrorOp B Z0 P').trace = (((Q - 1) * K : ℕ) : ℂ) := by
    rw [← hN0_PiZ0]
    simp only [N0, Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
    have hZtr := hm0.2.2.2.2.2.2.2.2.2.2 Z0 hZ0_card hi0_not
    rw [hZtr.1, hZtr.2]
    have hsub1 : ((Q - 1 : ℕ) : ℂ) = (Q : ℂ) - 1 := by
      rw [Nat.cast_sub (by dsimp [Q]; omega), Nat.cast_one]
    have hrhs : (((Q - 1) * K : ℕ) : ℂ) = ((Q : ℂ) - 1) * (K : ℂ) := by
      rw [Nat.cast_mul, hsub1]
    rw [hrhs]
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hsub3 : ((q ^ 2 - 1 : ℕ) : ℂ) = (q : ℂ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith), Nat.cast_pow, Nat.cast_one]
    dsimp only [Q, K] at hQ0 ⊢
    push_cast
    rw [show ((q * q - 1 : ℕ) : ℂ) = ((q ^ 2 - 1 : ℕ) : ℂ) by rw [sq], hsub3]
    field_simp [hq0]; ring
  have hH0_ne : N0 * exactErrorOp B Z0 P' ≠ 0 := by
    intro h0; rw [h0, Matrix.trace_zero] at hN0_EZ0_tr
    have hpos : 0 < (Q - 1) * K := Nat.mul_pos (by omega) hKpos
    exact absurd hN0_EZ0_tr.symm (by exact_mod_cast (ne_of_gt hpos))
  -- Extract a joint 0/1 eigenprojector R ≤ N0 * E_{Z0} of all E3!
  have hN0_E3_comm : ∀ S : ι3, E3 S * N0 = N0 * E3 S := by
    intro S
    have hP_c : E3 S * d5PremA B P' i0 = d5PremA B P' i0 * E3 S := by
      have h1 : E3 S * liftedReduced {i0} P' = liftedReduced {i0} P' * E3 S := by
        rw [liftedReduced_eq_sum_exactErrorOp B {i0} P', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun U hU =>
          hcomm_E S.1 U S.2 ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans (by simp))
      have h2 : E3 S * (∑ j' ∈ Finset.univ.erase i0, (exactErrorOp B {j'} P' + exactErrorOp B {i0, j'} P')) =
          (∑ j' ∈ Finset.univ.erase i0, (exactErrorOp B {j'} P' + exactErrorOp B {i0, j'} P')) * E3 S := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j' hj' => by
          simp only [E3, Matrix.mul_add, Matrix.add_mul, hcomm_E S.1 {j'} S.2 (by simp),
            hcomm_E S.1 {i0, j'} S.2 (by rw [Finset.card_pair (Finset.ne_of_mem_erase hj').symm]; omega)]
      simp only [d5PremA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, h1, h2]
    have hT_c : E3 S * d5Ta B P' i0 = d5Ta B P' i0 * E3 S := by
      simp only [d5Ta, d5Ua, d5Ea, Finset.mul_sum, Finset.sum_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_add, Matrix.add_mul]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      have hsum_eq : ∑ b' ∈ (Finset.univ.erase i0).erase j',
          (E3 S * exactErrorOp B {j', b'} P' + E3 S * exactErrorOp B {i0, j', b'} P') =
          ∑ b' ∈ (Finset.univ.erase i0).erase j',
          (exactErrorOp B {j', b'} P' * E3 S + exactErrorOp B {i0, j', b'} P' * E3 S) :=
        Finset.sum_congr rfl fun b' hb' => by
          dsimp only [E3]
          rw [hcomm_E S.1 {j', b'} S.2 (by rw [Finset.card_pair (Finset.ne_of_mem_erase hb').symm]; omega),
              hcomm_E S.1 {i0, j', b'} S.2 Finset.card_le_three]
      rw [hP_c, hsum_eq]
    simp only [N0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hT_c, hP_c]
  set H0 : Op (q * q + 2) q := N0 * exactErrorOp B Z0 P'
  have hEZ0H := (exactErrorOp_proj hP5 (S := Z0) (by omega)).1
  have hEZ0I := (exactErrorOp_proj hP5 (S := Z0) (by omega)).2.1
  have hN0_EZ0_c : exactErrorOp B Z0 P' * N0 = N0 * exactErrorOp B Z0 P' := hN0_E3_comm ⟨Z0, by omega⟩
  have hH0H : H0ᴴ = H0 := by rw [Matrix.conjTranspose_mul, hEZ0H, hN0_H]; exact hN0_EZ0_c
  have hH0I : H0 * H0 = H0 := by
    calc (N0 * exactErrorOp B Z0 P') * (N0 * exactErrorOp B Z0 P')
        = N0 * (exactErrorOp B Z0 P' * N0) * exactErrorOp B Z0 P' := by simp only [Matrix.mul_assoc]
      _ = (N0 * N0) * (exactErrorOp B Z0 P' * exactErrorOp B Z0 P') := by rw [hN0_EZ0_c]; simp only [Matrix.mul_assoc]
      _ = N0 * exactErrorOp B Z0 P' := by rw [hN0_I, hEZ0I]
  have hE3H0_comm : ∀ S : ι3, E3 S * H0 = H0 * E3 S := fun S => by
    calc E3 S * (N0 * exactErrorOp B Z0 P') = (E3 S * N0) * exactErrorOp B Z0 P' := by rw [Matrix.mul_assoc]
      _ = N0 * (E3 S * exactErrorOp B Z0 P') := by rw [hN0_E3_comm S, Matrix.mul_assoc]
      _ = N0 * (exactErrorOp B Z0 P' * E3 S) := by dsimp only [E3]; rw [hcomm_E S.1 Z0 S.2 (by omega)]
      _ = (N0 * exactErrorOp B Z0 P') * E3 S := by rw [Matrix.mul_assoc]
  have hEZ0_H0 : exactErrorOp B Z0 P' * H0 = H0 := by
    calc exactErrorOp B Z0 P' * (N0 * exactErrorOp B Z0 P')
        = (exactErrorOp B Z0 P' * N0) * exactErrorOp B Z0 P' := by rw [Matrix.mul_assoc]
      _ = N0 * (exactErrorOp B Z0 P' * exactErrorOp B Z0 P') := by rw [hN0_EZ0_c, Matrix.mul_assoc]
      _ = N0 * exactErrorOp B Z0 P' := by rw [hEZ0I]
  have hE_le2_H0 : ∀ S : Finset (Fin (q * q + 2)), S.card ≤ 2 → exactErrorOp B S P' * H0 = 0 := by
    intro S hSc
    have hES_N0 : N0 * exactErrorOp B S P' = 0 := by
      have hN0P : N0 * d5PremA B P' i0 = N0 := by
        have hTaP : d5Ta B P' i0 * d5PremA B P' i0 = d5Ta B P' i0 := by
          simp only [d5Ta, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j hj => (hm0.2.2.2.2.2.2.1 j (Finset.ne_of_mem_erase hj)).2.2.1
        simp only [N0, Matrix.smul_mul, Matrix.sub_mul, hTaP, hm0.2.1]
      by_cases hiS : i0 ∈ S
      · rw [← hN0P, Matrix.mul_assoc]
        have hzero : d5PremA B P' i0 * exactErrorOp B S P' = 0 := by
          have hSub : S = {i0} ∨ ∃ x ≠ i0, S = {i0, x} := by
            have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨i0, hiS⟩
            interval_cases hcard : S.card
            · left; obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
              have hi0x : i0 ∈ ({x} : Finset (Fin (q * q + 2))) := by rw [← hx]; exact hiS
              have : x = i0 := (Finset.mem_singleton.mp hi0x).symm
              rw [hx, this]
            · right; obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (S.erase i0).card = 1 by
                rw [Finset.card_erase_of_mem hiS, hcard])
              have hxe : x ∈ S.erase i0 := by rw [hx]; exact Finset.mem_singleton_self x
              refine ⟨x, Finset.ne_of_mem_erase hxe, ?_⟩
              ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hz; by_cases hzi : z = i0
                · exact Or.inl hzi
                · right; have hz' : z ∈ ({x} : Finset (Fin (q * q + 2))) := by
                    rw [← hx]; exact Finset.mem_erase.mpr ⟨hzi, hz⟩
                  exact Finset.mem_singleton.mp hz'
              · rintro (hz | hz)
                · rw [hz]; exact hiS
                · rw [hz]; exact Finset.mem_of_mem_erase hxe
          rcases hSub with hS1 | ⟨x, hxi, hS2⟩
          · simp only [d5PremA, hS1, Matrix.sub_mul, Matrix.one_mul, Finset.sum_mul, Matrix.add_mul]
            have h1 : liftedReduced {i0} P' * exactErrorOp B {i0} P' = exactErrorOp B {i0} P' := by
              rw [liftedReduced_eq_sum_exactErrorOp B {i0} P']
              have hpow : ({i0} : Finset (Fin (q * q + 2))).powerset = {∅, {i0}} := by
                ext U; simp [Finset.subset_singleton_iff]
              rw [hpow, Finset.sum_pair (by simp), exactErrorOp_empty, Matrix.add_mul,
                P_mul_exactErrorOp_eq_zero hP5 (by simp) (by simp), zero_add,
                (exactErrorOp_proj hP5 (by simp)).2.1]
            have h2 : ∑ j ∈ Finset.univ.erase i0,
                (exactErrorOp B {j} P' * exactErrorOp B {i0} P' + exactErrorOp B {i0, j} P' * exactErrorOp B {i0} P') = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hji := Finset.ne_of_mem_erase hj
              rw [exactErrorOp_mul_eq_zero hP5 ((Finset.card_union_le _ _).trans (by simp))
                    (fun h => hji (Finset.singleton_injective h)),
                  exactErrorOp_mul_eq_zero hP5 ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair hji.symm]; simp))
                    (fun h => by have := congr_arg Finset.card h; rw [Finset.card_pair hji.symm, Finset.card_singleton] at this; omega),
                  add_zero]
            rw [h1, h2, sub_self, zero_sub, neg_zero]
          · simp only [d5PremA, hS2, Matrix.sub_mul, Matrix.one_mul, Finset.sum_mul, Matrix.add_mul]
            have h1 : liftedReduced {i0} P' * exactErrorOp B {i0, x} P' = 0 := by
              rw [liftedReduced_eq_sum_exactErrorOp B {i0} P', Finset.sum_mul]
              refine Finset.sum_eq_zero fun V hV => ?_
              have hVsub := Finset.mem_powerset.mp hV
              exact exactErrorOp_mul_eq_zero hP5
                ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair hxi.symm]; have := Finset.card_le_card hVsub; simp at this ⊢; omega))
                (fun h => by have : x ∈ ({i0} : Finset (Fin (q * q + 2))) := hVsub (h ▸ by simp); exact hxi (Finset.mem_singleton.mp this))
            have h2 : ∑ j ∈ Finset.univ.erase i0,
                (exactErrorOp B {j} P' * exactErrorOp B {i0, x} P' + exactErrorOp B {i0, j} P' * exactErrorOp B {i0, x} P') =
                exactErrorOp B {i0, x} P' := by
              rw [Finset.sum_eq_single x]
              · rw [exactErrorOp_mul_eq_zero hP5 ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair hxi.symm]; simp))
                    (fun h => by have := congr_arg Finset.card h; rw [Finset.card_pair hxi.symm, Finset.card_singleton] at this; omega),
                  zero_add, (exactErrorOp_proj hP5 (by rw [Finset.card_pair hxi.symm]; omega)).2.1]
              · intro j hj hje
                have hji := Finset.ne_of_mem_erase hj
                rw [exactErrorOp_mul_eq_zero hP5 ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair hxi.symm]; simp))
                    (fun h => by have := congr_arg Finset.card h; rw [Finset.card_pair hxi.symm, Finset.card_singleton] at this; omega),
                  exactErrorOp_mul_eq_zero hP5 ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair hji.symm, Finset.card_pair hxi.symm]))
                    (fun h => by have : j ∈ ({i0, x} : Finset (Fin (q * q + 2))) := by rw [← h]; simp
                                 simp [hji, hje] at this),
                  add_zero]
              · intro h; exact absurd (Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩) h
            rw [h1, h2, sub_zero, sub_self]
        rw [hzero, Matrix.mul_zero]
      · interval_cases hcard : S.card
        · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
          rw [← hN0P, Matrix.mul_assoc]
          have hPP : d5PremA B P' i0 * exactErrorOp B S P' = 0 := by
            have hPiP : liftedReduced {i0} P' * P' = P' := by
              rw [liftedReduced_eq_sum_exactErrorOp B {i0} P']
              have hpow : ({i0} : Finset (Fin (q * q + 2))).powerset = {∅, {i0}} := by
                ext U; simp [Finset.subset_singleton_iff]
              rw [hpow, Finset.sum_pair (by simp), exactErrorOp_empty, Matrix.add_mul, hP5.idem,
                exactErrorOp_mul_P_eq_zero hP5 (by simp) (by simp), add_zero]
            simp only [d5PremA, hS0, exactErrorOp_empty, Matrix.sub_mul, Matrix.one_mul, hPiP, sub_self,
              zero_sub, Finset.sum_mul, Matrix.add_mul, neg_eq_zero]
            refine Finset.sum_eq_zero fun j hj => by
              rw [exactErrorOp_mul_P_eq_zero hP5 (by simp) (by simp),
                exactErrorOp_mul_P_eq_zero hP5 (by rw [Finset.card_pair (Finset.ne_of_mem_erase hj).symm]; omega) (by simp), add_zero]
          rw [hPP, Matrix.mul_zero]
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
          have hxi : x ≠ i0 := fun h => hiS (hx ▸ h ▸ Finset.mem_singleton_self x)
          rw [← hN0P, Matrix.mul_assoc]
          have hPG : d5PremA B P' i0 * exactErrorOp B S P' = 0 := by
            simp only [d5PremA, hx, Matrix.sub_mul, Matrix.one_mul, Finset.sum_mul, Matrix.add_mul]
            have h1 : liftedReduced {i0} P' * exactErrorOp B {x} P' = 0 := by
              rw [liftedReduced_eq_sum_exactErrorOp B {i0} P', Finset.sum_mul]
              refine Finset.sum_eq_zero fun V hV => ?_
              have hVsub := Finset.mem_powerset.mp hV
              exact exactErrorOp_mul_eq_zero hP5
                ((Finset.card_union_le _ _).trans (by have := Finset.card_le_card hVsub; simp at this ⊢; omega))
                (fun h => by have : x ∈ ({i0} : Finset (Fin (q * q + 2))) := hVsub (h ▸ Finset.mem_singleton_self x); exact hxi (Finset.mem_singleton.mp this))
            have h2 : ∑ j ∈ Finset.univ.erase i0,
                (exactErrorOp B {j} P' * exactErrorOp B {x} P' + exactErrorOp B {i0, j} P' * exactErrorOp B {x} P') =
                exactErrorOp B {x} P' := by
              rw [Finset.sum_eq_single x]
              · rw [(exactErrorOp_proj hP5 (by simp)).2.1,
                  exactErrorOp_mul_eq_zero hP5 ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair hxi.symm]; simp))
                    (fun h => by have := congr_arg Finset.card h; rw [Finset.card_pair hxi.symm, Finset.card_singleton] at this; omega),
                  add_zero]
              · intro j hj hje
                rw [exactErrorOp_mul_eq_zero hP5 ((Finset.card_union_le _ _).trans (by simp))
                    (fun h => hje (Finset.singleton_injective h)),
                  exactErrorOp_mul_eq_zero hP5 ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair (Finset.ne_of_mem_erase hj).symm]; simp))
                    (fun h => by have := congr_arg Finset.card h; rw [Finset.card_pair (Finset.ne_of_mem_erase hj).symm, Finset.card_singleton] at this; omega),
                  add_zero]
              · intro h; exact absurd (Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩) h
            rw [h1, h2, sub_zero, sub_self]
          rw [hPG, Matrix.mul_zero]
        · obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hcard
          have hxi : x ≠ i0 := fun h => hiS (hxy_eq ▸ h ▸ Finset.mem_insert_self x _)
          have hyi : y ≠ i0 := fun h => hiS (hxy_eq ▸ h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          have hmulH : d5Ea B P' i0 x y * exactErrorOp B S P' = exactErrorOp B S P' := by
            simp only [d5Ea, hxy_eq, Matrix.add_mul, (exactErrorOp_proj hP5 (by rw [Finset.card_pair hxy]; omega)).2.1]
            have hcard3 : ({i0, x, y} : Finset (Fin (q * q + 2))).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hxi.symm, hyi.symm]), Finset.card_pair hxy]
            have hunion : ({i0, x, y} : Finset (Fin (q * q + 2))) ∪ {x, y} = {i0, x, y} := by
              ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => h.elim id Or.inr, Or.inl⟩
            have h0_mul : exactErrorOp B {i0, x, y} P' * exactErrorOp B {x, y} P' = 0 :=
              exactErrorOp_mul_eq_zero hP5 (by rw [hunion, hcard3]; omega)
                (fun h => by have := congr_arg Finset.card h; rw [hcard3, Finset.card_pair hxy] at this; omega)
            rw [h0_mul, add_zero]
          rw [← hmulH, ← Matrix.mul_assoc, hN0_Ea x y hxi hyi hxy, Matrix.zero_mul]
    calc exactErrorOp B S P' * H0 = (exactErrorOp B S P' * N0) * exactErrorOp B Z0 P' := by simp only [H0, Matrix.mul_assoc]
      _ = (N0 * exactErrorOp B S P') * exactErrorOp B Z0 P' := by rw [hN0_E3_comm ⟨S, by omega⟩]
      _ = 0 := by rw [hES_N0, Matrix.zero_mul]
  have hE_i0_H0 : ∀ T : Finset (Fin (q * q + 2)), T.card = 3 → i0 ∈ T → exactErrorOp B T P' * H0 = 0 := by
    intro T hcard3 hiT
    obtain ⟨x, y, hxy, hTxy⟩ := Finset.card_eq_two.mp (show (T.erase i0).card = 2 by
      rw [Finset.card_erase_of_mem hiT, hcard3])
    have hx_er : x ∈ T.erase i0 := by rw [hTxy]; exact Finset.mem_insert_self x _
    have hy_er : y ∈ T.erase i0 := by rw [hTxy]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hxi : x ≠ i0 := Finset.ne_of_mem_erase hx_er
    have hyi : y ≠ i0 := Finset.ne_of_mem_erase hy_er
    have hTeq : T = {i0, x, y} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz; by_cases hzi : z = i0
        · exact Or.inl hzi
        · have hz' : z ∈ ({x, y} : Finset (Fin (q * q + 2))) := by
            rw [← hTxy]; exact Finset.mem_erase.mpr ⟨hzi, hz⟩
          exact Or.inr (by simpa [Finset.mem_insert, Finset.mem_singleton] using hz')
      · rintro (hz | hz | hz)
        · rw [hz]; exact hiT
        · rw [hz]; exact Finset.mem_of_mem_erase hx_er
        · rw [hz]; exact Finset.mem_of_mem_erase hy_er
    have hcard3' : ({i0, x, y} : Finset (Fin (q * q + 2))).card = 3 := hTeq ▸ hcard3
    have hunion : ({x, y} : Finset (Fin (q * q + 2))) ∪ {i0, x, y} = {i0, x, y} := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.elim Or.inr id, Or.inr⟩
    have hmulE : d5Ea B P' i0 x y * exactErrorOp B T P' = exactErrorOp B T P' := by
      simp only [d5Ea, hTeq, Matrix.add_mul, (exactErrorOp_proj hP5 (by rw [hcard3']; omega)).2.1]
      have h0_mul : exactErrorOp B {x, y} P' * exactErrorOp B {i0, x, y} P' = 0 :=
        exactErrorOp_mul_eq_zero hP5 (by rw [hunion, hcard3']; omega)
          (fun h => by have := congr_arg Finset.card h; rw [hcard3', Finset.card_pair hxy] at this; omega)
      rw [h0_mul, zero_add]
    have hN0_ET : N0 * exactErrorOp B T P' = 0 := by
      rw [← hmulE, ← Matrix.mul_assoc, hN0_Ea x y hxi hyi hxy, Matrix.zero_mul]
    calc exactErrorOp B T P' * H0 = (exactErrorOp B T P' * N0) * exactErrorOp B Z0 P' := by simp only [H0, Matrix.mul_assoc]
      _ = (N0 * exactErrorOp B T P') * exactErrorOp B Z0 P' := by rw [hN0_E3_comm ⟨T, by omega⟩]
      _ = 0 := by rw [hN0_ET, Matrix.zero_mul]
  have hPremA_H0 : ∀ a : Fin (q * q + 2), d5PremA B P' a * H0 = H0 := by
    intro a
    simp only [d5PremA, liftedReduced_eq_sum_exactErrorOp B, Matrix.sub_mul, Matrix.one_mul,
      Finset.sum_mul, Matrix.add_mul]
    have h1 : ∑ U ∈ ({a} : Finset (Fin (q * q + 2))).powerset, exactErrorOp B U P' * H0 = 0 :=
      Finset.sum_eq_zero fun U hU => hE_le2_H0 U ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans (by simp))
    have h2 : ∑ j ∈ Finset.univ.erase a,
        (exactErrorOp B {j} P' * H0 + exactErrorOp B {a, j} P' * H0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [hE_le2_H0 {j} (by simp), hE_le2_H0 {a, j} (by rw [Finset.card_pair (Finset.ne_of_mem_erase hj).symm]), add_zero]
    rw [h1, h2, sub_zero, sub_zero]
  exact d5_even_triple_packing_abstract hq4 h3 i0 j0 k0 l0 hZ0_card (by simp [j0, i0, Fin.ext_iff])
    H0 hH0_ne hH0H hH0I (fun S => exactErrorOp B S P') (d5PremA B P') (d5Ea B P') (d5Ta B P')
    (fun _ _ _ => rfl) (fun _ => rfl)
    (fun S hS => (hE_proj S (by omega)).1)
    (fun S hS => (hE_proj S (by omega)).2.1)
    hcomm_E (fun S hS => hE3H0_comm ⟨S, hS⟩)
    hEZ0_H0 hE_le2_H0 hE_i0_H0 hPremA_H0
    (fun T₁ T₂ _ _ hne hU => exactErrorOp_mul_eq_zero hP5 hU hne)
    hTa_quad

/-- **Theorem 1(b) (part 4 — even `q ≥ 2, 3 ∤ q, d ≥ 5`)**:
For every even integer `q ≥ 2` with `3 ∤ q` and `d ≥ 5`, no commuting-projector
`((q^2 + d - 3, q^{q^2 - d - 1}, d))_q` QMDS code exists (hence `n ≤ q^2 + d - 4`).
(Combined with `commuting_length_bound_not_div6`, this rules out all `n ≥ q^2 + d - 3`.) -/
theorem commuting_length_bound_even_not_div3 {q d : ℕ} {B : UnitaryErrorBasis q}
    {P : Op (q * q + d - 3) q} (hq_even : Even q) (h3 : ¬ (3 ∣ q)) (hd5 : 5 ≤ d)
    (hP : IsCommutingQMDS (q * q + d - 3) q d B P) : False := by
  have hq4 : 4 ≤ q := by
    rcases hq_even with ⟨k, rfl⟩
    have hq2 := B.hq; have hhn := hP.hn
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1; omega
  have hQ_even : Even (q * q) := by rcases hq_even with ⟨k, rfl⟩; exact ⟨2 * k * k, by ring⟩
  obtain ⟨Bset, _, hBcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (q * q + d - 3)))) (n := d - 5) (by
    rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hrem_card : (q * q + d - 3) - Bset.card = q * q + 2 := by rw [hBcard]; omega
  have hcompl_card : Fintype.card {i : Fin (q * q + d - 3) // i ∈ Bsetᶜ} = (q * q + d - 3) - Bset.card := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  let e : Fin ((q * q + d - 3) - Bset.card) ≃ {i : Fin (q * q + d - 3) // i ∈ Bsetᶜ} :=
    (Fintype.equivOfCardEq (by simp)).symm
  obtain ⟨hP'_qmds, _, hP'_comm⟩ := qmds_shortening hP.toIsQMDSCode (by omega) Bset (by omega) e
  have hd_eq : d - Bset.card = 5 := by omega
  have hcast : ∀ (n' d' : ℕ) (P' : Op n' q), n' = q * q + 2 → d' = 5 →
      IsQMDSCode n' q d' B P' →
      (∀ S₁ S₂ : Finset (Fin n'), S₁.card = d' - 2 → S₂.card = d' - 2 →
        liftedReduced S₁ P' * liftedReduced S₂ P' = liftedReduced S₂ P' * liftedReduced S₁ P') → False := by
    rintro _ _ P' rfl rfl hP5 hcomm5
    exact commuting_d5_even_not_div3_core hq4 hQ_even h3 hP5 hcomm5
  exact hcast ((q * q + d - 3) - Bset.card) (d - Bset.card) (shortenedOp Bset e P) hrem_card hd_eq
    hP'_qmds (hP'_comm hP.comm)

/-! ### Part 5: Theorem 1(c) — Odd-`q` Cycle-Packing & Exact Positive Variance Excess at `d = 5, n = Q + 2` -/

/-- **Theorem 1(c) (Exact Positive Variance Excess Formula for Odd Squares `Q = q^2 ≥ 9`)**:
For every odd square `Q = q^2 ≥ 9`, the exact closed-form variance excess per dimension of `H_free`
equals `Q (2Q - 1)(Q + 2)(Q^2 - 1) / (18 (Q^2 + 1)^2) > 0`. -/
theorem odd_q_d5_variance_excess_pos (q : ℕ) (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    let Q : ℝ := (q * q : ℕ)
    0 < Q * (2 * Q - 1) * (Q + 2) * (Q ^ 2 - 1) / (18 * (Q ^ 2 + 1) ^ 2) := by
  intro Q
  have hQ9 : (9 : ℝ) ≤ Q := by
    dsimp [Q]
    exact_mod_cast (by nlinarith : 9 ≤ q * q)
  have hnum : 0 < Q * (2 * Q - 1) * (Q + 2) * (Q ^ 2 - 1) := by
    have h1 : 0 < Q := by linarith
    have h2 : 0 < 2 * Q - 1 := by linarith
    have h3 : 0 < Q + 2 := by linarith
    have h4 : 0 < Q ^ 2 - 1 := by nlinarith
    positivity
  have hden : 0 < 18 * (Q ^ 2 + 1) ^ 2 := by positivity
  exact div_pos hnum hden

/-- **Theorem 1(c) (Odd-`q` Cycle-Packing Structure at `d = 5, n = Q + 2`, Eq. (11))**:
For any odd `q ≥ 3` (`Q = q^2 ≥ 9`) and any commuting-projector `((Q + 2, K, 5))_q` QMDS code
(`K = q^{Q - 6}`):
1. `H_free := 1 - P - ∑_a G_a - ∑_{|S| = 2} E_S` is a Hermitian projector of trace
   `Q (Q - 1) (Q^2 + 1) K / 2`, and each `H_{d, e} = E_{d, e}` (`d ≠ e`) is a Hermitian projector
   of trace `(Q - 1)^2 K`.
2. For every `a`, `d5Ta B P a * (d5Ta B P a - 2 • d5PremA B P a) = 0`, so on every joint
   `0/1` eigenprojector `R ≤ H_free` (resp. `R ≤ H_{d, e}`), every vertex `a` (resp. `a ∉ {d, e}`)
   has uncovered degree `t_a ∈ {0, 2}` in `M(w)` (resp. `M'(v)`), and `|E(M(w))| + 3 |T(w)| = C(Q + 2, 2)`.
3. Exact overlap identities (Eq. (11)):
   - `Tr(E_T * H_{d, e}) = (Q - 1) K` whenever `T ∩ {d, e} = ∅` (`|T| = 3`, `d ≠ e`),
   - `Tr(E_T * E_{T'}) = (Q - 1)(Q - 2) K` whenever `|T| = |T'| = 3` and `|T ∩ T'| = 1`,
   - `Tr(E_T * E_{T'}) = (Q - 1)(Q - 5) K` whenever `|T| = |T'| = 3` and `Disjoint T T'`.
4. Exact uncovered-edge means on `H_free` and `H_{d, e}`:
   - `Tr((C(Q + 2, 2) • H_free - 3 ∑_{|T|=3} E_T * H_free)) / Tr(H_free) = (Q + 2)(Q + 1)^2 / (2(Q^2 + 1))`,
   - `Tr((C(Q, 2) • H_{d, e} - 3 ∑_{T ⊆ V', |T|=3} E_T * H_{d, e})) / Tr(H_{d, e}) = Q / 2`. -/
theorem odd_q_d5_cycle_packing {q : ℕ} {B : UnitaryErrorBasis q} {P : Op (q * q + 2) q}
    (hq_odd : Odd q) (hq3 : 3 ≤ q) (hP : IsCommutingQMDS (q * q + 2) q 5 B P) :
    let Q := q * q
    let K := qmdsK (Q + 2) q 5
    let Hfree : Op (q * q + 2) q :=
      1 - P - ∑ a : Fin (q * q + 2), exactErrorOp B {a} P -
        ∑ S ∈ Finset.univ.powersetCard 2, exactErrorOp B S P
    Hfreeᴴ = Hfree ∧ Hfree * Hfree = Hfree ∧
    2 * Hfree.trace = ((Q * (Q - 1) * (Q ^ 2 + 1) * K : ℕ) : ℂ) ∧
    (∀ a : Fin (q * q + 2), d5Ta B P a * (d5Ta B P a - (2 : ℂ) • d5PremA B P a) = 0) ∧
    (∀ (T : Finset (Fin (q * q + 2))) (d e : Fin (q * q + 2)),
      T.card = 3 → d ≠ e → Disjoint T {d, e} →
      (exactErrorOp B T P * exactErrorOp B {d, e} P).trace = (((Q - 1) * K : ℕ) : ℂ)) ∧
    (∀ T T' : Finset (Fin (q * q + 2)), T.card = 3 → T'.card = 3 → (T ∩ T').card = 1 →
      (exactErrorOp B T P * exactErrorOp B T' P).trace = (((Q - 1) * (Q - 2) * K : ℕ) : ℂ)) ∧
    (∀ T T' : Finset (Fin (q * q + 2)), T.card = 3 → T'.card = 3 → Disjoint T T' →
      (exactErrorOp B T P * exactErrorOp B T' P).trace = (((Q - 1) * (Q - 5) * K : ℕ) : ℂ)) ∧
    ((((Q + 2).choose 2 : ℂ) • Hfree -
        (3 : ℂ) • ∑ T ∈ Finset.univ.powersetCard 3, exactErrorOp B T P * Hfree).trace / Hfree.trace =
      (((Q + 2 : ℕ) : ℂ) * ((Q + 1 : ℕ) : ℂ) ^ 2) / (2 * (((Q : ℂ) ^ 2) + 1))) ∧
    (∀ d e : Fin (q * q + 2), d ≠ e →
      let Hde := exactErrorOp B {d, e} P
      let V' := Finset.univ \ ({d, e} : Finset (Fin (q * q + 2)))
      (((Q.choose 2 : ℂ) • Hde -
          (3 : ℂ) • ∑ T ∈ V'.powersetCard 3, exactErrorOp B T P * Hde).trace / Hde.trace =
        (Q : ℂ) / 2)) := by
  intro Q K Hfree
  have hQ9 : 9 ≤ Q := by dsimp [Q]; nlinarith
  have hQ_odd : Odd Q := hq_odd.mul hq_odd
  have hKpos : 0 < K := qmdsK_pos B.hq
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hKpos
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hsubQ : ((Q - 1 : ℕ) : ℂ) = (Q : ℂ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hsubQ2 : ((Q - 2 : ℕ) : ℂ) = (Q : ℂ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have hsubQ5 : ((Q - 5 : ℕ) : ℂ) = (Q : ℂ) - 5 := by rw [Nat.cast_sub (by omega)]; simp
  have hqn : (q : ℂ) ^ (Q + 2) = (Q : ℂ) ^ 4 * (K : ℂ) := by
    simp only [K, qmdsK, Q]
    have hexp : q * q + 2 = 8 + (q * q + 2 + 2 - 2 * 5) := by omega
    conv_lhs => rw [hexp, pow_add]
    push_cast; rw [show (q : ℂ) * (q : ℂ) = (q : ℂ) ^ 2 by ring, ← pow_mul]
  have hcomm_E := ((qmds_poly_recovery hP.toIsQMDSCode (by omega)).2 hP.comm).2
  have hE_proj : ∀ S : Finset (Fin (q * q + 2)), S.card ≤ 4 →
      (exactErrorOp B S P)ᴴ = exactErrorOp B S P ∧
      exactErrorOp B S P * exactErrorOp B S P = exactErrorOp B S P ∧
      (exactErrorOp B S P).trace = ((K * (Q - 1) ^ S.card : ℕ) : ℂ) := fun S hS =>
    exactErrorOp_proj hP.toIsQMDSCode hS
  -- 1. Hfree is a Hermitian projector of trace Q(Q - 1)(Q^2 + 1)K / 2
  set S_le2 : Op (q * q + 2) q :=
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (q * q + 2)) => S.card ≤ 2), exactErrorOp B S P
  have hHfree_eq : Hfree = 1 - S_le2 := by
    have hsplit : Finset.univ.filter (fun S : Finset (Fin (q * q + 2)) => S.card ≤ 2) =
        ({∅} ∪ Finset.univ.powersetCard 1) ∪ Finset.univ.powersetCard 2 := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_powersetCard, Finset.subset_univ, ← Finset.card_eq_zero]
      omega
    have hd1 : Disjoint ({∅} : Finset (Finset (Fin (q * q + 2)))) (Finset.univ.powersetCard 1) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      rw [Finset.mem_singleton.mp h1] at h2; simp [Finset.mem_powersetCard] at h2
    have hd2 : Disjoint ({∅} ∪ Finset.univ.powersetCard 1 : Finset (Finset (Fin (q * q + 2))))
        (Finset.univ.powersetCard 2) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have h2c := (Finset.mem_powersetCard.mp h2).2
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · rw [Finset.mem_singleton.mp h1'] at h2c; simp at h2c
      · have := (Finset.mem_powersetCard.mp h1').2; omega
    have hS1 : ∑ S ∈ Finset.univ.powersetCard 1, exactErrorOp B S P =
        ∑ a : Fin (q * q + 2), exactErrorOp B {a} P := by
      symm
      refine Finset.sum_bij (fun a _ => {a}) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton a⟩
      · intro a₁ _ a₂ _ h; exact Finset.singleton_injective h
      · intro S hS; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
        exact ⟨a, Finset.mem_univ a, rfl⟩
      · intro _ _; rfl
    have hSle2_eq : S_le2 = P + ∑ a : Fin (q * q + 2), exactErrorOp B {a} P +
        ∑ S ∈ Finset.univ.powersetCard 2, exactErrorOp B S P := by
      simp only [S_le2, hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
        exactErrorOp_empty]
      rw [hS1]
    simp only [Hfree, hSle2_eq]; abel
  have hSle2H : S_le2ᴴ = S_le2 := by
    simp only [S_le2, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun S hS => (hE_proj S (by have := (Finset.mem_filter.mp hS).2; omega)).1
  have hSle2I : S_le2 * S_le2 = S_le2 := by
    simp only [S_le2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single S]
    · exact (hE_proj S (by have := (Finset.mem_filter.mp hS).2; omega)).2.1
    · intro T hT hTS
      have hU4 : (S ∪ T).card ≤ 4 :=
        (Finset.card_union_le _ _).trans (by have := (Finset.mem_filter.mp hS).2; have := (Finset.mem_filter.mp hT).2; omega)
      exact exactErrorOp_mul_eq_zero hP.toIsQMDSCode hU4 hTS.symm
    · intro h; exact absurd hS h
  have hHfreeH : Hfreeᴴ = Hfree := by rw [hHfree_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hSle2H]
  have hHfreeI : Hfree * Hfree = Hfree := by rw [hHfree_eq]; exact one_sub_idem hSle2I
  have hHfreeTr2 : 2 * Hfree.trace = ((Q * (Q - 1) * (Q ^ 2 + 1) * K : ℕ) : ℂ) := by
    simp only [Hfree, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_sum, hP.trace_eq]
    have hcard1 : Fintype.card (QConfig (q * q + 2) q) = q ^ (Q + 2) := by simp [QConfig, Q]
    rw [hcard1, Nat.cast_pow, hqn]
    have hK_eq : ((q ^ (Q + 2 + 2 - 2 * 5) : ℕ) : ℂ) = (K : ℂ) := rfl
    rw [hK_eq]
    have hsum1 : ∑ a : Fin (q * q + 2), (exactErrorOp B {a} P).trace = ((Q + 2 : ℕ) : ℂ) * ((K * (Q - 1) : ℕ) : ℂ) := by
      rw [Finset.sum_congr rfl fun a _ => by simpa using (hE_proj {a} (by simp)).2.2,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [Q]; push_cast; ring
    have hsum2 : ∑ S ∈ Finset.univ.powersetCard 2, (exactErrorOp B S P).trace =
        (((Q + 2).choose 2 : ℕ) : ℂ) * ((K * (Q - 1) ^ 2 : ℕ) : ℂ) := by
      rw [Finset.sum_congr rfl fun S hS => by
          have h2 := (Finset.mem_powersetCard.mp hS).2
          simpa [h2] using (hE_proj S (by omega)).2.2,
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [Q]; push_cast; ring
    have hch2 : (2 : ℂ) * (((Q + 2).choose 2 : ℕ) : ℂ) = ((Q + 2 : ℕ) : ℂ) * ((Q + 1 : ℕ) : ℂ) := by
      have hnat : 2 * (Q + 2).choose 2 = (Q + 2) * (Q + 1) := by
        rw [Nat.choose_two_right, show Q + 2 - 1 = Q + 1 by omega]
        have hev : Even ((Q + 2) * (Q + 1)) := by
          rcases hQ_odd with ⟨m, hm⟩; exact ⟨(2 * m + 3) * (m + 1), by rw [hm]; ring⟩
        rcases hev with ⟨r, hr⟩; omega
      exact_mod_cast hnat
    rw [hsum1, hsum2]; push_cast at hch2 ⊢; rw [hsubQ]
    linear_combination -(((K : ℂ) * ((Q : ℂ) - 1) ^ 2) * hch2)
  -- 2. For every a, d5Ta B P a * (d5Ta B P a - 2 • d5PremA B P a) = 0!
  have hTa_odd : ∀ a : Fin (q * q + 2), d5Ta B P a * (d5Ta B P a - (2 : ℂ) • d5PremA B P a) = 0 := by
    intro a
    have hm := d5_unmatched_moments hq3 hP.toIsQMDSCode a
    have hPremH := hm.1; have hPremI := hm.2.1
    have hUaP := hm.2.2.2.2.2.2.1
    have hTaTr := hm.2.2.2.2.2.2.2.2.1; have hTa2Tr := hm.2.2.2.2.2.2.2.2.2.1
    let ι3 := {S : Finset (Fin (q * q + 2)) // S.card ≤ 3}
    let E3 : ι3 → Op (q * q + 2) q := fun S => exactErrorOp B S.1 P
    have hE3H : ∀ S : ι3, (E3 S)ᴴ = E3 S := fun S => (hE_proj S.1 (by omega)).1
    have hE3I : ∀ S : ι3, E3 S * E3 S = E3 S := fun S => (hE_proj S.1 (by omega)).2.1
    have hE3_comm : ∀ S₁ S₂ : ι3, E3 S₁ * E3 S₂ = E3 S₂ * E3 S₁ := fun S₁ S₂ => hcomm_E S₁.1 S₂.1 S₁.2 S₂.2
    have hPrem_comm : ∀ S : ι3, E3 S * d5PremA B P a = d5PremA B P a * E3 S := by
      intro S
      have h1 : E3 S * liftedReduced {a} P = liftedReduced {a} P * E3 S := by
        rw [liftedReduced_eq_sum_exactErrorOp B {a} P, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun U hU =>
          hcomm_E S.1 U S.2 ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans (by simp))
      have h2 : E3 S * (∑ j ∈ Finset.univ.erase a, (exactErrorOp B {j} P + exactErrorOp B {a, j} P)) =
          (∑ j ∈ Finset.univ.erase a, (exactErrorOp B {j} P + exactErrorOp B {a, j} P)) * E3 S := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => by
          simp only [E3, Matrix.mul_add, Matrix.add_mul, hcomm_E S.1 {j} S.2 (by simp),
            hcomm_E S.1 {a, j} S.2 (by rw [Finset.card_pair (Finset.ne_of_mem_erase hj).symm]; omega)]
      simp only [d5PremA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, h1, h2]
    obtain ⟨Pω, hPω, hPω_sum, hPω_eig⟩ :=
      exists_joint_proj_decomp (d5PremA B P a) hPremH hPremI E3 hE3H hE3I hE3_comm hPrem_comm
    let b : (ι3 → Bool) → ι3 → ℕ := fun ω S => if ω S then 1 else 0
    have hb_eig : ∀ ω (S : ι3), E3 S * Pω ω = (b ω S : ℂ) • Pω ω := fun ω S => by
      dsimp [b]; by_cases h : ω S <;> simpa [h] using hPω_eig ω S
    let eVal : (ι3 → Bool) → Fin (q * q + 2) → Fin (q * q + 2) → ℕ := fun ω j c =>
      if h : ({j, c} : Finset (Fin (q * q + 2))).card ≤ 3 ∧ ({a, j, c} : Finset (Fin (q * q + 2))).card ≤ 3 then
        b ω ⟨{j, c}, h.1⟩ + b ω ⟨{a, j, c}, h.2⟩
      else 0
    have hEa_eig : ∀ ω j c, j ≠ a → c ≠ a → j ≠ c →
        d5Ea B P a j c * Pω ω = (eVal ω j c : ℂ) • Pω ω := by
      intro ω j c hja hca hjc
      have h1 : ({j, c} : Finset (Fin (q * q + 2))).card ≤ 3 := by rw [Finset.card_pair hjc]; omega
      have h2 : ({a, j, c} : Finset (Fin (q * q + 2))).card ≤ 3 := Finset.card_le_three
      simp only [d5Ea, Matrix.add_mul, eVal, h1, h2, and_self, dite_true, Nat.cast_add, add_smul]
      rw [hb_eig ω ⟨{j, c}, h1⟩, hb_eig ω ⟨{a, j, c}, h2⟩]
    have hdeg_le : ∀ ω, Pω ω ≠ 0 → ∀ j ≠ a,
        ∑ c ∈ (Finset.univ.erase a).erase j, eVal ω j c ≤ 1 := by
      intro ω hne j hja
      have hUa_eig : d5Ua B P a j * Pω ω =
          ((1 : ℂ) - ((∑ c ∈ (Finset.univ.erase a).erase j, eVal ω j c : ℕ) : ℂ)) • Pω ω := by
        simp only [d5Ua, Matrix.sub_mul, (hPω ω).2.2, Finset.sum_mul, sub_smul, one_smul]
        congr 1
        rw [Finset.sum_congr rfl fun c hc => hEa_eig ω j c hja
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc).symm,
          ← Finset.sum_smul, Nat.cast_sum]
      have hidem : (d5Ua B P a j * d5Ua B P a j) * Pω ω = d5Ua B P a j * Pω ω := by
        rw [(hUaP j hja).2.1]
      rw [Matrix.mul_assoc, hUa_eig, Matrix.mul_smul, hUa_eig, smul_smul] at hidem
      set s : ℕ := ∑ c ∈ (Finset.univ.erase a).erase j, eVal ω j c
      have hsc : ((1 : ℂ) - (s : ℂ)) * ((1 : ℂ) - (s : ℂ)) = (1 : ℂ) - (s : ℂ) := by
        have h0 : (((1 : ℂ) - (s : ℂ)) * ((1 : ℂ) - (s : ℂ)) - ((1 : ℂ) - (s : ℂ))) • Pω ω = 0 := by
          rw [sub_smul, hidem, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hne)
      have hsc' : ((s : ℂ) * ((s : ℂ) - 1)) = 0 := by linear_combination hsc
      rcases mul_eq_zero.mp hsc' with hs0 | hs1
      · have : s = 0 := by exact_mod_cast hs0
        omega
      · have : s = 1 := by exact_mod_cast sub_eq_zero.mp hs1
        omega
    let tVal : (ι3 → Bool) → ℝ := fun ω =>
      ((Q + 1 : ℕ) : ℝ) - ((∑ j ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase j, eVal ω j c : ℕ) : ℝ)
    have hTa_eig : ∀ ω, d5Ta B P a * Pω ω = (tVal ω : ℂ) • Pω ω := by
      intro ω
      simp only [d5Ta, d5Ua, Finset.sum_mul, Matrix.sub_mul, (hPω ω).2.2]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      have hns : (q * q + 2 - 1) • Pω ω = ((q * q + 2 - 1 : ℕ) : ℂ) • Pω ω :=
        (Nat.cast_smul_eq_nsmul ℂ (q * q + 2 - 1) (Pω ω)).symm
      rw [hns]
      have hsum2 : ∑ j ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase j, d5Ea B P a j c * Pω ω =
          ((∑ j ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase j, eVal ω j c : ℕ) : ℂ) • Pω ω := by
        trans ∑ j ∈ Finset.univ.erase a,
            ((∑ c ∈ (Finset.univ.erase a).erase j, eVal ω j c : ℕ) : ℂ) • Pω ω
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.sum_congr rfl fun c hc => hEa_eig ω j c (Finset.ne_of_mem_erase hj)
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc).symm,
            ← Finset.sum_smul, Nat.cast_sum]
        · rw [← Finset.sum_smul, Nat.cast_sum]
      rw [hsum2, ← sub_smul]
      congr 1; dsimp [tVal, Q]
      simp only [show q * q + 2 - 1 = q * q + 1 by omega, Complex.ofReal_sub, Complex.ofReal_natCast]
    -- Since Q is odd, Q + 1 is even, and S2 is even with S2 ≤ Q + 1, so tVal ω is an even nonnegative integer => t(t - 2) ≥ 0!
    have ht_nn : ∀ ω, Pω ω ≠ 0 → 0 ≤ tVal ω * (tVal ω - 2) := by
      intro ω hne
      set S2 : ℕ := ∑ j ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase j, eVal ω j c
      have hS2_le : S2 ≤ Q + 1 := by
        calc S2 ≤ ∑ _j ∈ Finset.univ.erase a, 1 := Finset.sum_le_sum fun j hj => hdeg_le ω hne j (Finset.ne_of_mem_erase hj)
          _ = Q + 1 := by simp [Finset.card_erase_of_mem, Q]
      have hS2_even : Even S2 := by
        have hsymm : ∀ j c, eVal ω j c = eVal ω c j := fun j c => by
          dsimp [eVal]
          have h1 : ({j, c} : Finset (Fin (q * q + 2))) = {c, j} := by ext x; simp; tauto
          have h2 : ({a, j, c} : Finset (Fin (q * q + 2))) = {a, c, j} := by ext x; simp; tauto
          simp only [h1, h2]
        have hsplit : S2 = (∑ j ∈ Finset.univ.erase a, ∑ c ∈ ((Finset.univ.erase a).erase j).filter (fun c => j < c), eVal ω j c) +
            (∑ j ∈ Finset.univ.erase a, ∑ c ∈ ((Finset.univ.erase a).erase j).filter (fun c => c < j), eVal ω j c) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ.erase a).erase j) (fun c => j < c)]
          congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
          ext c; simp only [Finset.mem_filter, Finset.mem_erase, not_lt]
          constructor
          · rintro ⟨⟨hcj, hca, _⟩, hle⟩; exact ⟨⟨hcj, hca, Finset.mem_univ c⟩, lt_of_le_of_ne hle hcj⟩
          · rintro ⟨⟨hcj, hca, _⟩, hlt⟩; exact ⟨⟨hcj, hca, Finset.mem_univ c⟩, le_of_lt hlt⟩
        have hswap : ∑ j ∈ Finset.univ.erase a, ∑ c ∈ ((Finset.univ.erase a).erase j).filter (fun c => c < j), eVal ω j c =
            ∑ j ∈ Finset.univ.erase a, ∑ c ∈ ((Finset.univ.erase a).erase j).filter (fun c => j < c), eVal ω j c := by
          have h1 : ∀ j ∈ Finset.univ.erase a,
              ∑ c ∈ ((Finset.univ.erase a).erase j).filter (fun c => c < j), eVal ω j c =
              ∑ c ∈ Finset.univ.erase a, if c < j then eVal ω j c else 0 := fun j _ => by
            rw [Finset.sum_filter, ← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext c; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
            · rintro ⟨hc, hlt⟩; exact ⟨⟨ne_of_lt hlt, hc⟩, hlt⟩
            · rintro ⟨⟨_, hc⟩, hlt⟩; exact ⟨hc, hlt⟩
          have h2 : ∀ j ∈ Finset.univ.erase a,
              ∑ c ∈ ((Finset.univ.erase a).erase j).filter (fun c => j < c), eVal ω j c =
              ∑ c ∈ Finset.univ.erase a, if j < c then eVal ω j c else 0 := fun j _ => by
            rw [Finset.sum_filter, ← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext c; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
            · rintro ⟨hc, hlt⟩; exact ⟨⟨ne_of_gt hlt, hc⟩, hlt⟩
            · rintro ⟨⟨_, hc⟩, hlt⟩; exact ⟨hc, hlt⟩
          rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by
            by_cases hlt : c < j <;> simp [hlt, hsymm j c]
        exact ⟨∑ j ∈ Finset.univ.erase a, ∑ c ∈ ((Finset.univ.erase a).erase j).filter (fun c => j < c), eVal ω j c, by omega⟩
      rcases hQ_odd with ⟨mQ, hmQ⟩
      rcases hS2_even with ⟨mS, hmS⟩
      have ht_nat : ∃ k : ℕ, tVal ω = (2 * k : ℕ) := by
        refine ⟨mQ + 1 - mS, ?_⟩
        dsimp [tVal]
        have h1 : Q + 1 - S2 = 2 * (mQ + 1 - mS) := by omega
        have h2 : ((Q + 1 - S2 : ℕ) : ℝ) = ((Q + 1 : ℕ) : ℝ) - (S2 : ℝ) := Nat.cast_sub hS2_le
        rw [← h2, h1]
      rcases ht_nat with ⟨k, hk⟩
      rw [hk]
      rcases k with _ | k'
      · simp
      · push_cast; nlinarith
    set A : Op (q * q + 2) q := d5Ta B P a * (d5Ta B P a - (2 : ℂ) • d5PremA B P a)
    have hTaP : d5Ta B P a * d5PremA B P a = d5Ta B P a := by
      simp only [d5Ta, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => (hUaP j (Finset.ne_of_mem_erase hj)).2.2.1
    have hAP : A * d5PremA B P a = A := by
      simp only [A, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, hPremI, hTaP]
    have hAeig : ∀ ω, A * Pω ω = ((tVal ω * (tVal ω - 2) : ℝ) : ℂ) • Pω ω := by
      intro ω
      simp only [A, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, (hPω ω).2.2, hTa_eig ω,
        ← sub_smul, Matrix.mul_smul, smul_smul]
      congr 1; push_cast; ring
    have hAtr : (A * d5PremA B P a).trace = 0 := by
      rw [hAP]
      simp only [A, Matrix.mul_sub, Matrix.mul_smul, hTaP, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, hTa2Tr, hTaTr]
      push_cast; ring
    rw [← hAP]
    exact op_mul_proj_eq_zero_of_trace_zero (fun ω => ⟨(hPω ω).1, (hPω ω).2.1⟩) hPω_sum hAeig ht_nn hAtr
  -- 3. Exact overlap identities (Eq. (11)):
  -- 3a. Tr(E_T * H_{d, e}) = (Q - 1) K when T ∩ {d, e} = ∅!
  have hET_Hde : ∀ (T : Finset (Fin (q * q + 2))) (d e : Fin (q * q + 2)),
      T.card = 3 → d ≠ e → Disjoint T {d, e} →
      (exactErrorOp B T P * exactErrorOp B {d, e} P).trace = (((Q - 1) * K : ℕ) : ℂ) := by
    intro T d e hT hde hdisj
    have hU5 : (T ∪ {d, e}).card = 5 := by
      rw [Finset.card_union_of_disjoint hdisj, hT, Finset.card_pair hde]
    have hPitr := trace_liftedReduced_mul_of_union_ge hP.toIsQMDSCode T {d, e} (by omega)
    rw [hT, Finset.card_pair hde, hqn] at hPitr
    have hPi_val : (liftedReduced T P * liftedReduced {d, e} P).trace = (Q : ℂ) * (K : ℂ) := by
      rw [hPitr]; field_simp [hK0, hQ0]; dsimp only [K, Q]; push_cast; ring
    have hprod : liftedReduced T P * liftedReduced {d, e} P = P + exactErrorOp B T P * exactErrorOp B {d, e} P := by
      rw [liftedReduced_eq_sum_exactErrorOp B T P, liftedReduced_eq_sum_exactErrorOp B {d, e} P, Finset.sum_mul]
      have hpair_zero : ∀ U ∈ T.powerset, ∀ V ∈ ({d, e} : Finset (Fin (q * q + 2))).powerset,
          ¬((U = ∅ ∧ V = ∅) ∨ (U = T ∧ V = {d, e})) → exactErrorOp B U P * exactErrorOp B V P = 0 := by
        intro U hU V hV hnot
        have hUsub := Finset.mem_powerset.mp hU; have hVsub := Finset.mem_powerset.mp hV
        have hUV_ne : U ≠ V := by
          intro heq; subst heq
          by_cases hU0 : U = ∅
          · exact hnot (Or.inl ⟨hU0, hU0⟩)
          · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hU0
            exact Finset.disjoint_left.mp hdisj (hUsub hx) (hVsub hx)
        have hUV_le : (U ∪ V).card ≤ 4 := by
          by_contra hgt
          have hsub5 : U ∪ V ⊆ T ∪ {d, e} := Finset.union_subset_union hUsub hVsub
          have heq5 : U ∪ V = T ∪ {d, e} := Finset.eq_of_subset_of_card_le hsub5 (by omega)
          have hUT : U = T := Finset.Subset.antisymm hUsub fun x hx =>
            (Finset.mem_union.mp (heq5 ▸ Finset.mem_union_left _ hx)).resolve_right
              (fun h => Finset.disjoint_left.mp hdisj hx (hVsub h))
          have hVde : V = {d, e} := Finset.Subset.antisymm hVsub fun x hx =>
            (Finset.mem_union.mp (heq5 ▸ Finset.mem_union_right _ hx)).resolve_left
              (fun h => Finset.disjoint_left.mp hdisj (hUsub h) hx)
          exact hnot (Or.inr ⟨hUT, hVde⟩)
        exact exactErrorOp_mul_eq_zero hP.toIsQMDSCode hUV_le hUV_ne
      have hinner : ∀ U ∈ T.powerset,
          exactErrorOp B U P * ∑ V ∈ ({d, e} : Finset (Fin (q * q + 2))).powerset, exactErrorOp B V P =
          if U = ∅ then P else if U = T then exactErrorOp B T P * exactErrorOp B {d, e} P else 0 := by
        intro U hU; rw [Finset.mul_sum]
        by_cases hU0 : U = ∅
        · rw [if_pos hU0, Finset.sum_eq_single ∅]
          · rw [hU0, exactErrorOp_empty, hP.idem]
          · intro V hV hVne; exact hpair_zero U hU V hV (by simp [hU0, hVne]; intro h; rw [← h] at hT; simp at hT)
          · intro h; exact absurd (Finset.empty_mem_powerset _) h
        · rw [if_neg hU0]
          by_cases hUT : U = T
          · rw [if_pos hUT, Finset.sum_eq_single {d, e}]
            · rw [hUT]
            · intro V hV hVne; exact hpair_zero U hU V hV (by simp [hU0, hVne])
            · intro h; exact absurd (Finset.mem_powerset.mpr le_rfl) h
          · rw [if_neg hUT]; exact Finset.sum_eq_zero fun V hV => hpair_zero U hU V hV (by simp [hU0, hUT])
      rw [Finset.sum_congr rfl hinner]
      have hsub2 : ({∅, T} : Finset (Finset (Fin (q * q + 2)))) ⊆ T.powerset := by
        intro U hU; rcases Finset.mem_insert.mp hU with rfl | hU
        · exact Finset.empty_mem_powerset _
        · rw [Finset.mem_singleton.mp hU]; exact Finset.mem_powerset.mpr le_rfl
      rw [← Finset.sum_subset hsub2]
      · have hne0T : (∅ : Finset (Fin (q * q + 2))) ≠ T := by intro h; rw [← h] at hT; simp at hT
        rw [Finset.sum_pair hne0T]; simp [hne0T.symm]
      · intro U _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2]
    rw [hprod, Matrix.trace_add, hP.trace_eq] at hPi_val
    have hK_eq : ((q ^ (Q + 2 + 2 - 2 * 5) : ℕ) : ℂ) = (K : ℂ) := rfl
    rw [hK_eq] at hPi_val
    push_cast; rw [hsubQ]; linear_combination hPi_val
  -- 3b. Tr(E_T * E_{T'}) = (Q - 1)(Q - 2) K when |T ∩ T'| = 1!
  have hET_inter1 : ∀ T T' : Finset (Fin (q * q + 2)), T.card = 3 → T'.card = 3 → (T ∩ T').card = 1 →
      (exactErrorOp B T P * exactErrorOp B T' P).trace = (((Q - 1) * (Q - 2) * K : ℕ) : ℂ) := by
    intro T T' hT hT' hinter1
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hinter1
    have hcT : c ∈ T := (Finset.mem_inter.mp (hc ▸ Finset.mem_singleton_self c)).1
    have hcT' : c ∈ T' := (Finset.mem_inter.mp (hc ▸ Finset.mem_singleton_self c)).2
    set A := T.erase c; set C := T'.erase c
    have hA2 : A.card = 2 := by rw [Finset.card_erase_of_mem hcT, hT]
    have hC2 : C.card = 2 := by rw [Finset.card_erase_of_mem hcT', hT']
    have hdisjAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro x hxA hxC
      have hxI : x ∈ ({c} : Finset (Fin (q * q + 2))) := hc ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hxA, Finset.mem_of_mem_erase hxC⟩
      exact Finset.ne_of_mem_erase hxA (Finset.mem_singleton.mp hxI)
    obtain ⟨x, y, hxy, hAeq⟩ := Finset.card_eq_two.mp hA2
    obtain ⟨u, v, huv, hCeq⟩ := Finset.card_eq_two.mp hC2
    have hdisj_T_C : Disjoint T C := by
      rw [Finset.disjoint_left]; intro z hzT hzC
      have hzI : z ∈ ({c} : Finset (Fin (q * q + 2))) := hc ▸ Finset.mem_inter.mpr ⟨hzT, Finset.mem_of_mem_erase hzC⟩
      exact Finset.ne_of_mem_erase hzC (Finset.mem_singleton.mp hzI)
    have hdisj_T'_A : Disjoint T' A := by
      rw [Finset.disjoint_left]; intro z hzT' hzA
      have hzI : z ∈ ({c} : Finset (Fin (q * q + 2))) := hc ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hzA, hzT'⟩
      exact Finset.ne_of_mem_erase hzA (Finset.mem_singleton.mp hzI)
    -- Use hEa_disj_tr from d5_unmatched_moments at site c!
    -- Wait: d5Ea B P c x y = E_A + E_T, d5Ea B P c u v = E_C + E_{T'}, and
    -- Tr(d5Ea c x y * d5Ea c u v) = Q (Q - 1) K!
    -- Expand (E_A + E_T) * (E_C + E_{T'}) = E_A E_C (= 0 since |A ∪ C| = 4!) + E_A E_{T'} + E_T E_C + E_T E_{T'}!
    -- Taking trace: Q (Q - 1) K = (Q - 1) K + (Q - 1) K + Tr(E_T * E_{T'}) => Tr(E_T * E_{T'}) = (Q - 1)(Q - 2) K!!
    have hxc : x ≠ c := Finset.ne_of_mem_erase (hAeq ▸ Finset.mem_insert_self x _)
    have hyc : y ≠ c := Finset.ne_of_mem_erase (hAeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have huc : u ≠ c := Finset.ne_of_mem_erase (hCeq ▸ Finset.mem_insert_self u _)
    have hvc : v ≠ c := Finset.ne_of_mem_erase (hCeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have hTeq : T = {c, x, y} := by rw [← hAeq]; exact (Finset.insert_erase hcT).symm
    have hT'eq : T' = {c, u, v} := by rw [← hCeq]; exact (Finset.insert_erase hcT').symm
    have hEa_tr := (d5_unmatched_moments hq3 hP.toIsQMDSCode c).2.2.2.2.2.1 x y u v hxc hyc huc hvc hxy huv
      (by rwa [← hAeq, ← hCeq])
    have hEAC0 : exactErrorOp B {x, y} P * exactErrorOp B {u, v} P = 0 := by
      rw [← hAeq, ← hCeq]
      exact exactErrorOp_mul_eq_zero hP.toIsQMDSCode
        (by rw [Finset.card_union_of_disjoint hdisjAC, hA2, hC2])
        (fun h => Finset.disjoint_left.mp hdisjAC (hAeq ▸ Finset.mem_insert_self x _) (h ▸ hAeq ▸ Finset.mem_insert_self x _))
    have htr1 : (exactErrorOp B T P * exactErrorOp B {u, v} P).trace = (((Q - 1) * K : ℕ) : ℂ) :=
      hET_Hde T u v hT huv (hCeq ▸ hdisj_T_C)
    have htr2 : (exactErrorOp B {x, y} P * exactErrorOp B T' P).trace = (((Q - 1) * K : ℕ) : ℂ) := by
      rw [Matrix.trace_mul_comm]; exact hET_Hde T' x y hT' hxy (hAeq ▸ hdisj_T'_A)
    simp only [d5Ea, ← hTeq, ← hT'eq, Matrix.add_mul, Matrix.mul_add, hEAC0, zero_add,
      Matrix.trace_add, htr1, htr2] at hEa_tr
    dsimp only [K, Q] at hEa_tr ⊢; push_cast at hEa_tr ⊢
    rw [show ((q * q - 1 : ℕ) : ℂ) = (q : ℂ) * (q : ℂ) - 1 by
      rw [Nat.cast_sub (by nlinarith [B.hq])]; push_cast; rfl] at hEa_tr ⊢
    rw [show ((q * q - 2 : ℕ) : ℂ) = (q : ℂ) * (q : ℂ) - 2 by
      rw [Nat.cast_sub (by nlinarith [B.hq])]; push_cast; rfl]
    linear_combination hEa_tr
  -- 3c. Tr(E_T * E_{T'}) = (Q - 1)(Q - 5) K when Disjoint T T'!
  have hET_disj : ∀ T T' : Finset (Fin (q * q + 2)), T.card = 3 → T'.card = 3 → Disjoint T T' →
      (exactErrorOp B T P * exactErrorOp B T' P).trace = (((Q - 1) * (Q - 5) * K : ℕ) : ℂ) := by
    intro T T' hT hT' hdisj
    have hU6 : (T ∪ T').card = 6 := by rw [Finset.card_union_of_disjoint hdisj, hT, hT']
    have hPitr := trace_liftedReduced_mul_of_union_ge hP.toIsQMDSCode T T' (by omega)
    rw [hT, hT', hqn] at hPitr
    have hPi_val : (liftedReduced T P * liftedReduced T' P).trace = (Q : ℂ) ^ 2 * (K : ℂ) := by
      rw [hPitr]; field_simp [hK0, hQ0]; dsimp only [K, Q]; push_cast; ring
    -- Expand Π_T * Π_{T'} = ∑_{U ⊆ T} ∑_{V ⊆ T'} E_U * E_V:
    -- Since T ∩ T' = ∅, U ≠ V unless U = V = ∅; and |U ∪ V| = |U| + |V| ≥ 5 iff
    -- (|U| = 2, V = T'), (U = T, |V| = 2), or (U = T, V = T')!
    have htr_exp : (liftedReduced T P * liftedReduced T' P).trace =
        (K : ℂ) + (6 : ℂ) * (((Q - 1) * K : ℕ) : ℂ) + (exactErrorOp B T P * exactErrorOp B T' P).trace := by
      rw [liftedReduced_eq_sum_exactErrorOp B T P, liftedReduced_eq_sum_exactErrorOp B T' P,
        Finset.sum_mul, Matrix.trace_sum]
      have hinner : ∀ U ∈ T.powerset,
          (exactErrorOp B U P * ∑ V ∈ T'.powerset, exactErrorOp B V P).trace =
          if U = ∅ then (K : ℂ)
          else if U.card = 2 then (((Q - 1) * K : ℕ) : ℂ)
          else if U = T then (3 : ℂ) * (((Q - 1) * K : ℕ) : ℂ) + (exactErrorOp B T P * exactErrorOp B T' P).trace
          else 0 := by
        intro U hU
        have hUsub := Finset.mem_powerset.mp hU
        rw [Finset.mul_sum, Matrix.trace_sum]
        have hdisjUV : ∀ V ∈ T'.powerset, Disjoint U V := fun V hV =>
          hdisj.mono hUsub (Finset.mem_powerset.mp hV)
        by_cases hU0 : U = ∅
        · rw [if_pos hU0, Finset.sum_eq_single ∅]
          · rw [hU0, exactErrorOp_empty, hP.idem, hP.trace_eq]; rfl
          · intro V hV hVne
            rw [hU0, exactErrorOp_mul_eq_zero hP.toIsQMDSCode (by simp; exact (Finset.card_le_card (Finset.mem_powerset.mp hV)).trans (by omega)) hVne.symm, Matrix.trace_zero]
          · intro h; exact absurd (Finset.empty_mem_powerset _) h
        · rw [if_neg hU0]
          have hUV_ne : ∀ V ∈ T'.powerset, U ≠ V := fun V hV heq => by
            obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hU0
            exact Finset.disjoint_left.mp (hdisjUV V hV) hx (heq ▸ hx)
          by_cases hU2 : U.card = 2
          · rw [if_pos hU2, Finset.sum_eq_single T']
            · obtain ⟨x, y, hxy, hUeq⟩ := Finset.card_eq_two.mp hU2
              rw [Matrix.trace_mul_comm, hUeq]
              exact hET_Hde T' x y hT' hxy (hUeq ▸ (hdisjUV T' (Finset.mem_powerset.mpr le_rfl)).symm)
            · intro V hV hVne
              have hVlt : V.card < 3 := by rw [← hT']; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hV, hVne⟩)
              rw [exactErrorOp_mul_eq_zero hP.toIsQMDSCode (by rw [Finset.card_union_of_disjoint (hdisjUV V hV)]; omega) (hUV_ne V hV), Matrix.trace_zero]
            · intro h; exact absurd (Finset.mem_powerset.mpr le_rfl) h
          · rw [if_neg hU2]
            by_cases hUT : U = T
            · rw [if_pos hUT]
              have hsubV : (T'.powersetCard 2 ∪ {T'}) ⊆ T'.powerset := by
                intro V hV; rcases Finset.mem_union.mp hV with hV | hV
                · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hV).1
                · rw [Finset.mem_singleton.mp hV]; exact Finset.mem_powerset.mpr le_rfl
              rw [← Finset.sum_subset hsubV]
              · have hdV : Disjoint (T'.powersetCard 2) {T'} := by
                  rw [Finset.disjoint_left]; intro V h1 h2
                  rw [Finset.mem_singleton.mp h2] at h1; have := (Finset.mem_powersetCard.mp h1).2; omega
                rw [Finset.sum_union hdV, Finset.sum_singleton, hUT]
                congr 1
                have hterm2 : ∀ V ∈ T'.powersetCard 2,
                    (exactErrorOp B T P * exactErrorOp B V P).trace = (((Q - 1) * K : ℕ) : ℂ) := by
                  intro V hV
                  obtain ⟨u, v, huv, hVeq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hV).2
                  rw [hVeq]; exact hET_Hde T u v hT huv (hVeq ▸ Finset.disjoint_of_subset_right (Finset.mem_powersetCard.mp hV).1 hdisj)
                rw [Finset.sum_congr rfl hterm2, Finset.sum_const, Finset.card_powersetCard, hT',
                  show Nat.choose 3 2 = 3 by decide, nsmul_eq_mul]; norm_cast
              · intro V hV hnot
                have hVle1 : V.card ≤ 1 := by
                  have hV3 : V.card ≤ 3 := (Finset.card_le_card (Finset.mem_powerset.mp hV)).trans hT'.le
                  by_contra hgt
                  have hVge2 : 2 ≤ V.card := by omega
                  rcases eq_or_lt_of_le hV3 with h3 | hlt3
                  · exact hnot (Finset.mem_union_right _ (Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp hV) (by omega))))
                  · exact hnot (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hV, by omega⟩))
                rw [exactErrorOp_mul_eq_zero hP.toIsQMDSCode (by rw [Finset.card_union_of_disjoint (hdisjUV V hV), hUT, hT]; omega) (hUV_ne V hV), Matrix.trace_zero]
            · rw [if_neg hUT]
              have hUle1 : U.card ≤ 1 := by
                have hU3 : U.card ≤ 3 := (Finset.card_le_card hUsub).trans hT.le
                have hUne3 : U.card ≠ 3 := fun h => hUT (Finset.eq_of_subset_of_card_le hUsub (by omega))
                omega
              refine Finset.sum_eq_zero fun V hV => ?_
              have hV3 : V.card ≤ 3 := (Finset.card_le_card (Finset.mem_powerset.mp hV)).trans hT'.le
              rw [exactErrorOp_mul_eq_zero hP.toIsQMDSCode (by rw [Finset.card_union_of_disjoint (hdisjUV V hV)]; omega) (hUV_ne V hV), Matrix.trace_zero]
      rw [Finset.sum_congr rfl hinner]
      have hsubU : ({∅} ∪ T.powersetCard 2 ∪ {T} : Finset (Finset (Fin (q * q + 2)))) ⊆ T.powerset := by
        intro U hU; rcases Finset.mem_union.mp hU with hU | hU
        · rcases Finset.mem_union.mp hU with hU | hU
          · rw [Finset.mem_singleton.mp hU]; exact Finset.empty_mem_powerset _
          · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hU).1
        · rw [Finset.mem_singleton.mp hU]; exact Finset.mem_powerset.mpr le_rfl
      rw [← Finset.sum_subset hsubU]
      · have hd1 : Disjoint ({∅} : Finset (Finset (Fin (q * q + 2)))) (T.powersetCard 2) := by
          rw [Finset.disjoint_left]; intro U h1 h2; rw [Finset.mem_singleton.mp h1] at h2; simp [Finset.mem_powersetCard] at h2
        have hd2 : Disjoint ({∅} ∪ T.powersetCard 2 : Finset (Finset (Fin (q * q + 2)))) {T} := by
          rw [Finset.disjoint_left]; intro U h1 h2; rw [Finset.mem_singleton.mp h2] at h1
          rcases Finset.mem_union.mp h1 with h1' | h1'
          · rw [Finset.mem_singleton.mp h1'] at hT; simp at hT
          · have := (Finset.mem_powersetCard.mp h1').2; omega
        rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, Finset.sum_singleton]
        have hTne0 : T ≠ ∅ := by intro h; rw [h] at hT; simp at hT
        have hTne2 : T.card ≠ 2 := by omega
        simp only [ite_true, hTne0, hTne2, ite_false]
        have hsum2 : ∑ U ∈ T.powersetCard 2,
            (if U = ∅ then (K : ℂ) else if U.card = 2 then (((Q - 1) * K : ℕ) : ℂ)
             else if U = T then 3 * (((Q - 1) * K : ℕ) : ℂ) + (exactErrorOp B T P * exactErrorOp B T' P).trace else 0) =
            (3 : ℂ) * (((Q - 1) * K : ℕ) : ℂ) := by
          trans ∑ _U ∈ T.powersetCard 2, (((Q - 1) * K : ℕ) : ℂ)
          · refine Finset.sum_congr rfl fun U hU => ?_
            have hU2 := (Finset.mem_powersetCard.mp hU).2
            have hU0 : U ≠ ∅ := by intro h; rw [h] at hU2; simp at hU2
            simp [hU0, hU2]
          · rw [Finset.sum_const, Finset.card_powersetCard, hT, show Nat.choose 3 2 = 3 by decide, nsmul_eq_mul]
            push_cast; ring
        rw [hsum2]; ring
      · intro U _ hnot
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_powersetCard, not_or] at hnot
        have hU2 : U.card ≠ 2 := fun h => hnot.1.2 ⟨Finset.mem_powerset.mp (by assumption), h⟩
        simp [hnot.1.1, hU2, hnot.2]
    rw [htr_exp] at hPi_val
    push_cast at hPi_val ⊢; rw [hsubQ] at hPi_val ⊢; rw [hsubQ5]
    linear_combination hPi_val
  -- 4a. Exact mean on Hfree!
  have hmean_free : (((Q + 2).choose 2 : ℂ) • Hfree -
      (3 : ℂ) • ∑ T ∈ Finset.univ.powersetCard 3, exactErrorOp B T P * Hfree).trace / Hfree.trace =
      (((Q + 2 : ℕ) : ℂ) * ((Q + 1 : ℕ) : ℂ) ^ 2) / (2 * (((Q : ℂ) ^ 2) + 1)) := by
    -- For each |T| = 3: 2 * Tr(E_T * Hfree) = Q (Q - 1)^2 K!
    have hET_Hfree : ∀ T ∈ Finset.univ.powersetCard 3,
        2 * (exactErrorOp B T P * Hfree).trace = ((Q * (Q - 1) ^ 2 * K : ℕ) : ℂ) := by
      intro T hT
      have hT3 := (Finset.mem_powersetCard.mp hT).2
      simp only [Hfree, Matrix.mul_sub, Matrix.mul_one, Finset.mul_sum, Matrix.trace_sub, Matrix.trace_sum]
      have hTP : exactErrorOp B T P * P = 0 :=
        exactErrorOp_mul_P_eq_zero hP.toIsQMDSCode (by omega) (by intro h; rw [h] at hT3; simp at hT3)
      have hTG : ∑ a : Fin (q * q + 2), (exactErrorOp B T P * exactErrorOp B {a} P).trace = 0 :=
        Finset.sum_eq_zero fun a _ => by
          rw [exactErrorOp_mul_eq_zero hP.toIsQMDSCode ((Finset.card_union_le _ _).trans (by rw [hT3]; simp))
            (fun h => by have := congr_arg Finset.card h; rw [hT3, Finset.card_singleton] at this; omega), Matrix.trace_zero]
      have hTH : ∑ S ∈ Finset.univ.powersetCard 2, (exactErrorOp B T P * exactErrorOp B S P).trace =
          (((Q - 1).choose 2 : ℕ) : ℂ) * (((Q - 1) * K : ℕ) : ℂ) := by
        have hsub : Tᶜ.powersetCard 2 ⊆ Finset.univ.powersetCard 2 :=
          Finset.powersetCard_mono (Finset.subset_univ _)
        rw [← Finset.sum_subset hsub]
        · have hterm : ∀ S ∈ Tᶜ.powersetCard 2, (exactErrorOp B T P * exactErrorOp B S P).trace = (((Q - 1) * K : ℕ) : ℂ) := by
            intro S hS
            obtain ⟨d, e, hde, hSeq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
            rw [hSeq]; exact hET_Hde T d e hT3 hde (hSeq ▸ Disjoint.mono_right (Finset.mem_powersetCard.mp hS).1 disjoint_compl_right)
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_compl, Fintype.card_fin, hT3, show Q + 2 - 3 = Q - 1 by omega, nsmul_eq_mul]
        · intro S hS hnot
          have hS2 := (Finset.mem_powersetCard.mp hS).2
          have hnot_disj : ¬ Disjoint T S := by
            intro hd; exact hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_compl_iff_disjoint_left.mpr hd, hS2⟩)
          obtain ⟨x, hxT, hxS⟩ := Finset.not_disjoint_iff.mp hnot_disj
          have hU4 : (T ∪ S).card ≤ 4 := by
            have h1 := Finset.card_union_add_card_inter T S
            have h2 : 1 ≤ (T ∩ S).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxT, hxS⟩⟩
            omega
          rw [exactErrorOp_mul_eq_zero hP.toIsQMDSCode hU4
            (fun h => by have := congr_arg Finset.card h; rw [hT3, hS2] at this; omega), Matrix.trace_zero]
      rw [hTP, Matrix.trace_zero, hTG, hTH, (hE_proj T (by omega)).2.2, hT3]
      have hch_m1 : (2 : ℂ) * (((Q - 1).choose 2 : ℕ) : ℂ) = ((Q - 1 : ℕ) : ℂ) * ((Q - 2 : ℕ) : ℂ) := by
        have hnat : 2 * (Q - 1).choose 2 = (Q - 1) * (Q - 2) := by
          rw [Nat.choose_two_right, show Q - 1 - 1 = Q - 2 by omega]
          have hev : Even ((Q - 1) * (Q - 2)) := by
            rcases hQ_odd with ⟨m, hm⟩
            refine ⟨m * (2 * m - 1), ?_⟩
            have hm1 : 1 ≤ m := by omega
            rw [hm, show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m + 1 - 2 = 2 * m - 1 by omega]; ring
          rcases hev with ⟨r, hr⟩; omega
        exact_mod_cast hnat
      push_cast; rw [hsubQ, hsubQ2] at hch_m1; rw [hsubQ]
      linear_combination -(((K : ℂ) * ((Q : ℂ) - 1)) * hch_m1)
    have hHfree_ne : Hfree.trace ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hHfreeTr2
      have hpos : 0 < Q * (Q - 1) * (Q ^ 2 + 1) * K :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hKpos
      exact absurd hHfreeTr2.symm (by exact_mod_cast (ne_of_gt hpos))
    have hden_ne : (2 : ℂ) * ((Q : ℂ) ^ 2 + 1) ≠ 0 := by
      have : (0 : ℝ) < 2 * ((Q : ℝ) ^ 2 + 1) := by positivity
      exact_mod_cast ne_of_gt this
    have hsum_ET : 2 * (∑ T ∈ Finset.univ.powersetCard 3, exactErrorOp B T P * Hfree).trace =
        (((Q + 2).choose 3 : ℕ) : ℂ) * ((Q * (Q - 1) ^ 2 * K : ℕ) : ℂ) := by
      rw [Matrix.trace_sum, Finset.mul_sum, Finset.sum_congr rfl hET_Hfree, Finset.sum_const,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hch2 : (2 : ℂ) * (((Q + 2).choose 2 : ℕ) : ℂ) = ((Q + 2 : ℕ) : ℂ) * ((Q + 1 : ℕ) : ℂ) := by
      have hnat : 2 * (Q + 2).choose 2 = (Q + 2) * (Q + 1) := by
        rw [Nat.choose_two_right, show Q + 2 - 1 = Q + 1 by omega]
        rcases hQ_odd with ⟨m, hm⟩
        have hev : Even ((Q + 2) * (Q + 1)) := ⟨(2 * m + 3) * (m + 1), by rw [hm]; ring⟩
        rcases hev with ⟨r, hr⟩; omega
      exact_mod_cast hnat
    have hch3 : (6 : ℂ) * (((Q + 2).choose 3 : ℕ) : ℂ) = ((Q + 2 : ℕ) : ℂ) * ((Q + 1 : ℕ) : ℂ) * (Q : ℂ) := by
      have hnat : 6 * (Q + 2).choose 3 = (Q + 2) * (Q + 1) * Q := by
        have := Nat.descFactorial_eq_factorial_mul_choose (Q + 2) 3
        simp [Nat.descFactorial_succ, Nat.factorial] at this
        linarith
      exact_mod_cast hnat
    rw [div_eq_div_iff hHfree_ne hden_ne, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    -- Multiply both sides by 4 and substitute hHfreeTr2, hsum_ET, hch2, hch3!
    have h4 : (4 : ℂ) * ((((Q + 2).choose 2 : ℂ) * Hfree.trace -
        3 * (∑ T ∈ Finset.univ.powersetCard 3, exactErrorOp B T P * Hfree).trace) * (2 * ((Q : ℂ) ^ 2 + 1))) =
        (4 : ℂ) * ((((Q + 2 : ℕ) : ℂ) * ((Q + 1 : ℕ) : ℂ) ^ 2) * Hfree.trace) := by
      have h1 : 4 * (((Q + 2).choose 2 : ℂ) * Hfree.trace) =
          (((Q + 2 : ℕ) : ℂ) * ((Q + 1 : ℕ) : ℂ)) * ((Q * (Q - 1) * (Q ^ 2 + 1) * K : ℕ) : ℂ) := by
        rw [← hch2, ← hHfreeTr2]; ring
      have h2 : 4 * (3 * (∑ T ∈ Finset.univ.powersetCard 3, exactErrorOp B T P * Hfree).trace) =
          (((Q + 2 : ℕ) : ℂ) * ((Q + 1 : ℕ) : ℂ) * (Q : ℂ)) * ((Q * (Q - 1) ^ 2 * K : ℕ) : ℂ) := by
        calc 4 * (3 * (∑ T ∈ Finset.univ.powersetCard 3, exactErrorOp B T P * Hfree).trace)
            = 6 * (2 * (∑ T ∈ Finset.univ.powersetCard 3, exactErrorOp B T P * Hfree).trace) := by ring
          _ = 6 * ((((Q + 2).choose 3 : ℕ) : ℂ) * ((Q * (Q - 1) ^ 2 * K : ℕ) : ℂ)) := by rw [hsum_ET]
          _ = (6 * (((Q + 2).choose 3 : ℕ) : ℂ)) * ((Q * (Q - 1) ^ 2 * K : ℕ) : ℂ) := by ring
          _ = _ := by rw [hch3]
      calc (4 : ℂ) * ((((Q + 2).choose 2 : ℂ) * Hfree.trace -
            3 * (∑ T ∈ Finset.univ.powersetCard 3, exactErrorOp B T P * Hfree).trace) * (2 * ((Q : ℂ) ^ 2 + 1)))
          = (4 * (((Q + 2).choose 2 : ℂ) * Hfree.trace) -
              4 * (3 * (∑ T ∈ Finset.univ.powersetCard 3, exactErrorOp B T P * Hfree).trace)) * (2 * ((Q : ℂ) ^ 2 + 1)) := by ring
        _ = ((((Q + 2 : ℕ) : ℂ) * ((Q + 1 : ℕ) : ℂ)) * ((Q * (Q - 1) * (Q ^ 2 + 1) * K : ℕ) : ℂ) -
              (((Q + 2 : ℕ) : ℂ) * ((Q + 1 : ℕ) : ℂ) * (Q : ℂ)) * ((Q * (Q - 1) ^ 2 * K : ℕ) : ℂ)) * (2 * ((Q : ℂ) ^ 2 + 1)) := by
            rw [h1, h2]
        _ = 2 * ((((Q + 2 : ℕ) : ℂ) * ((Q + 1 : ℕ) : ℂ) ^ 2) * ((Q * (Q - 1) * (Q ^ 2 + 1) * K : ℕ) : ℂ)) := by
            push_cast; rw [hsubQ]; ring
        _ = 4 * ((((Q + 2 : ℕ) : ℂ) * ((Q + 1 : ℕ) : ℂ) ^ 2) * Hfree.trace) := by
            rw [← hHfreeTr2]; ring
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4
  -- 4b. Exact mean on H_{d, e}!
  have hmean_Hde : ∀ d e : Fin (q * q + 2), d ≠ e →
      let Hde := exactErrorOp B {d, e} P
      let V' := Finset.univ \ ({d, e} : Finset (Fin (q * q + 2)))
      (((Q.choose 2 : ℂ) • Hde -
          (3 : ℂ) • ∑ T ∈ V'.powersetCard 3, exactErrorOp B T P * Hde).trace / Hde.trace =
        (Q : ℂ) / 2) := by
    intro d e hde Hde V'
    have hV'_card : V'.card = Q := by
      dsimp [V']; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hde]; omega
    have hHde_tr : Hde.trace = ((K * (Q - 1) ^ 2 : ℕ) : ℂ) := by
      simpa [Hde, Finset.card_pair hde] using (hE_proj {d, e} (by rw [Finset.card_pair hde]; omega)).2.2
    have hHde_ne : Hde.trace ≠ 0 := by
      rw [hHde_tr]
      exact_mod_cast ne_of_gt (Nat.mul_pos hKpos (pow_pos (by omega) 2))
    have hsum_V' : (∑ T ∈ V'.powersetCard 3, exactErrorOp B T P * Hde).trace =
        ((Q.choose 3 : ℕ) : ℂ) * (((Q - 1) * K : ℕ) : ℂ) := by
      rw [Matrix.trace_sum]
      have hterm : ∀ T ∈ V'.powersetCard 3, (exactErrorOp B T P * Hde).trace = (((Q - 1) * K : ℕ) : ℂ) := by
        intro T hT
        have hT3 := (Finset.mem_powersetCard.mp hT).2
        have hdisj : Disjoint T {d, e} := by
          rw [Finset.disjoint_left]; intro x hxT hxde
          exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hT).1 hxT)).2 hxde
        exact hET_Hde T d e hT3 hde hdisj
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, hV'_card, nsmul_eq_mul]
    have hch2 : (2 : ℂ) * ((Q.choose 2 : ℕ) : ℂ) = (Q : ℂ) * ((Q - 1 : ℕ) : ℂ) := by
      have hnat : 2 * Q.choose 2 = Q * (Q - 1) := by
        rw [Nat.choose_two_right]
        rcases hQ_odd with ⟨m, hm⟩
        have hev : Even (Q * (Q - 1)) := ⟨(2 * m + 1) * m, by
          rw [hm, show 2 * m + 1 - 1 = 2 * m by omega]; ring⟩
        rcases hev with ⟨r, hr⟩; omega
      exact_mod_cast hnat
    have hch3 : (6 : ℂ) * ((Q.choose 3 : ℕ) : ℂ) = (Q : ℂ) * ((Q - 1 : ℕ) : ℂ) * ((Q - 2 : ℕ) : ℂ) := by
      have hnat : 6 * Q.choose 3 = Q * (Q - 1) * (Q - 2) := by
        have := Nat.descFactorial_eq_factorial_mul_choose Q 3
        simp [Nat.descFactorial_succ, Nat.factorial] at this
        linarith
      exact_mod_cast hnat
    rw [div_eq_div_iff hHde_ne (by norm_num : (2 : ℂ) ≠ 0), Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hsum_V', hHde_tr]
    push_cast; rw [hsubQ] at hch2 hch3 ⊢; rw [hsubQ2] at hch3
    linear_combination (((K : ℂ) * ((Q : ℂ) - 1) ^ 2) * hch2) - (((K : ℂ) * ((Q : ℂ) - 1)) * hch3)
  exact ⟨hHfreeH, hHfreeI, hHfreeTr2, hTa_odd, hET_Hde, hET_inter1, hET_disj, hmean_free, hmean_Hde⟩

end

end InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds
