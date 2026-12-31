import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.SpreadsCompletion

/-!
# Section V: Moore-Determinant Spread Products and Additive Tangent Geometry

Formalizes Theorem 4 (`thm:moore`) of `paper/quantum-mds-length-geometry-bounds/main.tex`:
- **Theorem 4(a) (`mooreDet_factorization`, `moore_spread_det_prod`, `coord_free_spread_prod`)**:
  For every prime power `q₀`, every `ℓ ≥ 1`, and every `ℓ × ℓ` spread set `𝒳 ⊂ M_ℓ(F)`
  (`0 ∈ 𝒳`, `|𝒳| = q₀^ℓ`, `X - Y ∈ GL_ℓ(F)` for `X ≠ Y`),
  `∏_{X ∈ 𝒳 \ {0}} det(X) = (-1)^ℓ ∈ Fˣ`.
  Coordinate-freely, for every `(ℓ - 1)`-spread `{L_0, ..., L_{q₀^ℓ}}` of `PG(2ℓ - 1, q₀)`
  and nonzero bases `B_k` of `L_k`,
  `∏_{k ∉ {i, j}} det([B_i | B_k]) / det([B_j | B_k]) = (-1)^ℓ`.
- **Theorem 4(b) (`additive_segre_cocycle_d5`, `additive_segre_symmetric_d5`,
  `additive_segre_cocycle_d6`, `additive_segre_symmetric_d6`)**:
  Block-level Segre lemma of tangents over any subfield `F` (`Q = |F|^{2m₀} ≥ 4`) at `d = 5`
  (`r = 4`) and `d = 6` (`r = 5`), with strictly symmetric rescaled pairings.
- **Theorem 4(c) (`symplectic_self_orth_iff_bivector_sum_zero`, `plucker_linear_relation`,
  `offdiag_symplectic_eq`, `complete_spread_sum_zero`, `d5_plucker_nonconstant`)**:
  Exterior bivector characterization of trace-symplectic self-orthogonality, Pl\"ucker
  relation `∑_{j ∉ A} c(A ∪ {j}) = 0`, off-diagonal matrix identity, and non-constancy of
  off-basis Pl\"ucker scalars at `d = 5, n = Q + 2`.
-/

namespace InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds

open scoped BigOperators Classical Matrix

/-! ### Part (a): Moore Determinant Factorization and Universal Spread Product -/

section MooreDeterminant

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- The Moore matrix `M(x_0, ..., x_{ℓ-1})_{i, j} = (x_i)^{q_0^j}`. -/
def mooreMatrix (q₀ : ℕ) {ℓ : ℕ} (x : Fin ℓ → K) : Matrix (Fin ℓ) (Fin ℓ) K :=
  Matrix.of fun i j => (x i) ^ (q₀ ^ (j : ℕ))

/-- The Moore determinant `det((x_i)^{q_0^j})`. -/
def mooreDet (q₀ : ℕ) {ℓ : ℕ} (x : Fin ℓ → K) : K :=
  (mooreMatrix q₀ x).det

/-- Helper: `a ^ (|F|^j) = a` for any `a` in a finite field `F`. -/
lemma pow_card_pow {F : Type*} [Field F] [Fintype F] (a : F) :
    ∀ j : ℕ, a ^ ((Fintype.card F) ^ j) = a
  | 0 => by simp
  | j + 1 => by rw [pow_succ, pow_mul, pow_card_pow a j, FiniteField.pow_card]

omit [Fintype K] in
/-- Frobenius linearity over `F`: for `a ∈ F`, `(a • x)^{q_0^j} = a • (x^{q_0^j})` when `q₀ = |F|`. -/
lemma frobenius_smul_pow {q₀ : ℕ} (hq : q₀ = Fintype.card F) (a : F) (x : K) (j : ℕ) :
    (a • x) ^ (q₀ ^ j) = a • (x ^ (q₀ ^ j)) := by
  rw [Algebra.smul_def, mul_pow, ← map_pow, Algebra.smul_def, hq, pow_card_pow]

omit [Fintype K] in
/-- Frobenius additivity in characteristic `p` when `q₀ = |F|`. -/
lemma frobenius_add_pow {q₀ : ℕ} (hq : q₀ = Fintype.card F) (x y : K) (j : ℕ) :
    (x + y) ^ (q₀ ^ j) = x ^ (q₀ ^ j) + y ^ (q₀ ^ j) := by
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hcard⟩ := FiniteField.card F p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have hq_pow : q₀ ^ j = p ^ ((n : ℕ) * j) := by
    rw [hq, hcard.2, ← pow_mul]
  rw [hq_pow]
  exact add_pow_char_pow (R := K) (p := p) x y ((n : ℕ) * j)

omit [Fintype K] in
/-- Frobenius linearity on finite sums over `F`. -/
lemma frobenius_sum_smul_pow {q₀ : ℕ} (hq : q₀ = Fintype.card F) {ι : Type*} (s : Finset ι)
    (c : ι → F) (v : ι → K) (j : ℕ) :
    (∑ i ∈ s, c i • v i) ^ (q₀ ^ j) = ∑ i ∈ s, c i • (v i) ^ (q₀ ^ j) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have hpos : 0 < q₀ ^ j := by rw [hq]; exact pow_pos Fintype.card_pos j
    exact zero_pow (Nat.ne_of_gt hpos)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frobenius_add_pow hq, frobenius_smul_pow hq, ih, Finset.sum_insert ha]

omit [Fintype K] in
/-- If `c : Fin n → K` is nonzero and `vecMul c M = 0`, then `M.det = 0`. -/
lemma det_eq_zero_of_vecMul_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    {c : Fin n → K} (hc : c ≠ 0) (h : Matrix.vecMul c M = 0) : M.det = 0 := by
  rw [← Matrix.det_transpose]
  by_contra hdet
  have hmul : Mᵀ.mulVec c = 0 := by
    simpa [Matrix.mulVec_transpose] using h
  have hunit : IsUnit Mᵀ.det := isUnit_iff_ne_zero.mpr hdet
  have hinv := congr_arg (Mᵀ⁻¹.mulVec) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv
  exact hc hinv

/-- If `x : Fin n → K` is `F`-linearly dependent, then `mooreDet q₀ x = 0`. -/
lemma mooreDet_eq_zero_of_not_linearIndependent {q₀ : ℕ} (hq : q₀ = Fintype.card F)
    {n : ℕ} {x : Fin n → K} (hdep : ¬ LinearIndependent F x) : mooreDet q₀ x = 0 := by
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hgsum, i₀, hi₀⟩ := hdep
  apply det_eq_zero_of_vecMul_eq_zero (c := fun i => algebraMap F K (g i))
  · intro hc
    have := congr_fun hc i₀
    simp only [Pi.zero_apply] at this
    exact hi₀ ((algebraMap F K).injective (by simpa using this))
  · ext j
    simp only [Matrix.vecMul, dotProduct, mooreMatrix, Matrix.of_apply, Pi.zero_apply]
    have h1 := frobenius_sum_smul_pow hq Finset.univ g x j.1
    rw [hgsum] at h1
    have hpos : 0 < q₀ ^ j.1 := by rw [hq]; exact pow_pos Fintype.card_pos j.1
    rw [zero_pow (Nat.ne_of_gt hpos)] at h1
    simp only [Algebra.smul_def] at h1
    exact h1.symm

/-- **Moore's Determinant Factorization** (Moore 1896):
`det((x_i)^{q_0^j}) = ∏_{k < ℓ} ∏_{a : Fin k → F} (x_k + ∑_{s < k} a_s • x_s)`. -/
theorem mooreDet_factorization {q₀ : ℕ} (hq : q₀ = Fintype.card F) :
    ∀ {ℓ : ℕ} (x : Fin ℓ → K),
      mooreDet q₀ x =
        ∏ k : Fin ℓ, ∏ a : Fin k.1 → F,
          (x k + ∑ s : Fin k.1, a s • x ⟨s.1, Nat.lt_trans s.2 k.2⟩) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro x
    simp [mooreDet, mooreMatrix]
  | succ m ih =>
    intro x
    let x' : Fin m → K := fun i => x i.castSucc
    rw [Fin.prod_univ_castSucc]
    have hprod_split :
        (∏ i : Fin m, ∏ a : Fin (i.castSucc : Fin (m + 1)).1 → F,
          (x i.castSucc + ∑ s : Fin (i.castSucc : Fin (m + 1)).1, a s • x ⟨s.1, Nat.lt_trans s.2 i.castSucc.2⟩)) =
        mooreDet q₀ x' := by
      simpa [x'] using (ih x').symm
    rw [hprod_split]
    by_cases hli : LinearIndependent F x'
    · -- Polynomial interpolation in the last row variable T
      let P : Polynomial K :=
        ∑ j : Fin (m + 1),
          Polynomial.C (((-1 : K) ^ (m + j.1)) *
            ((mooreMatrix q₀ x).submatrix Fin.castSucc j.succAbove).det) *
          Polynomial.X ^ (q₀ ^ j.1)
      have hP_eval : ∀ t : K, P.eval t = mooreDet q₀ (Fin.snoc x' t) := by
        intro t
        unfold mooreDet
        rw [Matrix.det_succ_row (mooreMatrix q₀ (Fin.snoc x' t)) (Fin.last m)]
        have heval_sum : P.eval t = ∑ j : Fin (m + 1),
            ((-1 : K) ^ (m + j.1) * ((mooreMatrix q₀ x).submatrix Fin.castSucc j.succAbove).det) *
              t ^ (q₀ ^ j.1) := by
          dsimp only [P]
          rw [← Polynomial.coe_evalRingHom, map_sum]
          simp [Polynomial.coe_evalRingHom]
        rw [heval_sum]
        simp only [Fin.val_last]
        apply Finset.sum_congr rfl
        intro j _
        have hrow : mooreMatrix q₀ (Fin.snoc x' t) (Fin.last m) j = t ^ (q₀ ^ j.1) := by
          simp [mooreMatrix, Fin.snoc_last]
        have hsub : (mooreMatrix q₀ (Fin.snoc x' t)).submatrix (Fin.last m).succAbove j.succAbove =
            (mooreMatrix q₀ x).submatrix Fin.castSucc j.succAbove := by
          ext i k
          simp [mooreMatrix, Fin.succAbove_last, Fin.snoc_castSucc, x']
        rw [hrow, hsub]
        ring
      have hsnoc : Fin.snoc x' (x (Fin.last m)) = x := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc, x']
      let linComb : (Fin m → F) → K := fun a => -(∑ s : Fin m, a s • x' s)
      have hlinComb_inj : Function.Injective linComb := by
        intro a b hab
        have h0 : ∑ s : Fin m, (a s - b s) • x' s = 0 := by
          have : ∑ s : Fin m, a s • x' s = ∑ s : Fin m, b s • x' s := neg_inj.mp hab
          simp_rw [sub_smul, Finset.sum_sub_distrib, this, sub_self]
        have hfun := Fintype.linearIndependent_iff.mp hli (fun s => a s - b s) h0
        ext s; exact sub_eq_zero.mp (hfun s)
      have hlinComb_root : ∀ a : Fin m → F, P.eval (linComb a) = 0 := by
        intro a
        rw [hP_eval]
        apply mooreDet_eq_zero_of_not_linearIndependent hq
        rw [Fintype.linearIndependent_iff]
        push Not
        refine ⟨Fin.snoc a (1 : F), ?_, Fin.last m, by simp [Fin.snoc_last]⟩
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last, linComb]
      -- Define Q(T) = mooreDet(x') * ∏ a, (T - linComb a)
      let Q : Polynomial K :=
        Polynomial.C (mooreDet q₀ x') *
          ∏ a : Fin m → F, (Polynomial.X - Polynomial.C (linComb a))
      have hmonic : (∏ a : Fin m → F, (Polynomial.X - Polynomial.C (linComb a))).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C (linComb a))
      have hdeg_prod :
          (∏ a : Fin m → F, (Polynomial.X - Polynomial.C (linComb a))).natDegree = q₀ ^ m := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C (linComb a))]
        simp [Polynomial.natDegree_X_sub_C, hq]
      have hP_deg_le : ∀ k : ℕ, q₀ ^ m < k → P.coeff k = 0 := by
        intro k hk
        have hcsum : P.coeff k = ∑ j : Fin (m + 1),
            (Polynomial.C (((-1 : K) ^ (m + j.1)) *
              ((mooreMatrix q₀ x).submatrix Fin.castSucc j.succAbove).det) *
              Polynomial.X ^ (q₀ ^ j.1)).coeff k := by
          dsimp only [P]
          exact map_sum (Polynomial.lcoeff K k) _ _
        rw [hcsum]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        apply Finset.sum_eq_zero
        intro j _
        have hjle : q₀ ^ j.1 ≤ q₀ ^ m :=
          Nat.pow_le_pow_right (by rw [hq]; exact Fintype.card_pos) (Nat.lt_succ_iff.mp j.2)
        have hne : k ≠ q₀ ^ j.1 := by omega
        simp [hne]
      have hP_top : P.coeff (q₀ ^ m) = mooreDet q₀ x' := by
        have hcsum : P.coeff (q₀ ^ m) = ∑ j : Fin (m + 1),
            (Polynomial.C (((-1 : K) ^ (m + j.1)) *
              ((mooreMatrix q₀ x).submatrix Fin.castSucc j.succAbove).det) *
              Polynomial.X ^ (q₀ ^ j.1)).coeff (q₀ ^ m) := by
          dsimp only [P]
          exact map_sum (Polynomial.lcoeff K (q₀ ^ m)) _ _
        rw [hcsum]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single (Fin.last m)]
        · have hsign : (-1 : K) ^ (m + m) = 1 := by
            rw [← two_mul, pow_mul]; norm_num
          have hsub_last : (mooreMatrix q₀ x).submatrix Fin.castSucc (Fin.last m).succAbove =
              mooreMatrix q₀ x' := by
            ext i k; simp [mooreMatrix, Fin.succAbove_last, x']
          simp only [Fin.val_last, ↓reduceIte, hsign, one_mul, mooreDet]
          rw [hsub_last, mul_one]
        · intro j _ hjne
          have hjlt : j.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
            (fun h => hjne (Fin.ext h))
          have hF2 : 1 < q₀ := by rw [hq]; exact Fintype.one_lt_card
          have hlt : q₀ ^ j.1 < q₀ ^ m := Nat.pow_lt_pow_right hF2 hjlt
          have hne : q₀ ^ m ≠ q₀ ^ j.1 := by omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hQ_deg_le : ∀ k : ℕ, q₀ ^ m < k → Q.coeff k = 0 := by
        intro k hk
        simp only [Q, Polynomial.coeff_C_mul]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      have hQ_top : Q.coeff (q₀ ^ m) = mooreDet q₀ x' := by
        simp only [Q, Polynomial.coeff_C_mul]
        rw [← hdeg_prod, ← Polynomial.leadingCoeff, hmonic.leadingCoeff, mul_one]
      have hPQ : P = Q := by
        by_contra hne
        have hRne : P - Q ≠ 0 := sub_ne_zero.mpr hne
        have hRdeg : (P - Q).natDegree < q₀ ^ m := by
          apply Polynomial.natDegree_lt_iff_degree_lt hRne |>.mpr
          rw [Polynomial.degree_lt_iff_coeff_zero]
          intro k hk
          rw [Polynomial.coeff_sub]
          by_cases heq : k = q₀ ^ m
          · rw [heq, hP_top, hQ_top, sub_self]
          · rw [hP_deg_le k (by omega), hQ_deg_le k (by omega), sub_self]
        -- P - Q has q₀^m distinct roots `linComb a`
        let rootsSet : Finset K := Finset.univ.image linComb
        have hroots_card : rootsSet.card = q₀ ^ m := by
          rw [Finset.card_image_of_injective _ hlinComb_inj, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, hq]
        have hroots_sub : rootsSet.val ⊆ (P - Q).roots := by
          intro r hr
          rw [Finset.mem_val, Finset.mem_image] at hr
          rcases hr with ⟨a, _, rfl⟩
          rw [Polynomial.mem_roots hRne, Polynomial.IsRoot.def, Polynomial.eval_sub,
            hlinComb_root a]
          simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
          have h0 : ∏ b : Fin m → F, (Polynomial.X - Polynomial.C (linComb b)).eval (linComb a) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_univ a)
            simp
          rw [h0, mul_zero, sub_self]
        have hle1 : rootsSet.card ≤ (P - Q).roots.card := by
          have hnd : rootsSet.val.Nodup := rootsSet.nodup
          exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hroots_sub)
        have hle2 : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
        omega
      have heval := congr_arg (Polynomial.eval (x (Fin.last m))) hPQ
      rw [hP_eval, hsnoc] at heval
      rw [heval]
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, linComb, sub_neg_eq_add]
      rfl
    · -- x' is linearly dependent: both mooreDet q₀ x = 0 and mooreDet q₀ x' = 0
      have hx'0 : mooreDet q₀ x' = 0 := mooreDet_eq_zero_of_not_linearIndependent hq hli
      have hx0 : mooreDet q₀ x = 0 := by
        apply mooreDet_eq_zero_of_not_linearIndependent hq
        intro hli_x
        exact hli (hli_x.comp Fin.castSucc (Fin.castSucc_injective m))
      rw [hx0, hx'0, zero_mul]

/-- Wilson's theorem for any finite field `K`: `∏ x ∈ Finset.univ.erase (0 : K), x = -1`. -/
lemma prod_nonzero_eq_neg_one (K : Type*) [Field K] [Fintype K] :
    ∏ x ∈ Finset.univ.erase (0 : K), x = (-1 : K) := by
  have h1 : ∏ x ∈ Finset.univ.erase (0 : K), x = ∏ u : Kˣ, (u : K) := by
    refine Finset.prod_bij (fun x hx => Units.mk0 x (Finset.ne_of_mem_erase hx)) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact congr_arg Units.val h
    · intro u _; exact ⟨(u : K), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩
    · intro x _; rfl
  rw [h1, ← Units.coe_prod, FiniteField.prod_univ_units_id_eq_neg_one]
  rfl

/-- Existence of a degree-`ℓ` finite field extension `K` of a finite field `F` (`ℓ ≥ 1`). -/
lemma exists_fin_field_ext.{u} (F : Type u) [Field F] [Fintype F] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : Algebra F K),
      Fintype.card K = (Fintype.card F) ^ ℓ ∧ Module.finrank F K = ℓ := by
  set q₀ := Fintype.card F
  have hq_pos : 0 < q₀ := Fintype.card_pos
  have hq_pow_ge2 : 2 ≤ q₀ ^ ℓ := by
    have h2 : 2 ≤ q₀ := Fintype.one_lt_card
    calc 2 = 2 ^ 1 := by simp
      _ ≤ q₀ ^ 1 := Nat.pow_le_pow_left h2 1
      _ ≤ q₀ ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ
  let f : Polynomial F := Polynomial.X ^ (q₀ ^ ℓ) - Polynomial.X
  let K := Polynomial.SplittingField f
  letI : Fintype K := Fintype.ofFinite K
  have hf_sep : f.Separable := by
    rw [Polynomial.Separable]
    have hq_zero : ((q₀ ^ ℓ : ℕ) : F) = 0 := by
      have hchar : ((Fintype.card F : ℕ) : F) = 0 := by
        set p := ringChar F
        obtain ⟨n, hc⟩ := FiniteField.card F p
        rw [hc.2]; push_cast
        rw [CharP.cast_eq_zero F p, zero_pow (PNat.ne_zero n)]
      push_cast [q₀]
      rw [hchar, zero_pow (by omega)]
    have hderiv : Polynomial.derivative f = -1 := by
      simp [f, Polynomial.derivative_sub, Polynomial.derivative_X_pow, hq_zero]
    rw [hderiv]
    exact ⟨0, -1, by ring⟩
  have hsplits : (f.map (algebraMap F K)).Splits := Polynomial.SplittingField.splits f
  have hroots_nd : (f.map (algebraMap F K)).roots.Nodup :=
    Polynomial.nodup_roots hf_sep.map
  have hroots_card : (f.map (algebraMap F K)).roots.card = q₀ ^ ℓ := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits]
    have hdeg_f : f.natDegree = q₀ ^ ℓ := by
      have hlt : (Polynomial.X : Polynomial F).natDegree < (Polynomial.X ^ (q₀ ^ ℓ) : Polynomial F).natDegree := by
        simp; omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hdeg_f]
  have hf_ne : f.map (algebraMap F K) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.roots_zero, Multiset.card_zero] at hroots_card
    omega
  have hf_ne_F : f ≠ 0 := fun h0 => hf_ne (by simp [h0])
  have hmem_root : ∀ x : K, x ∈ (f.map (algebraMap F K)).roots ↔ x ^ (q₀ ^ ℓ) = x := by
    intro x
    rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    simp [f, sub_eq_zero]
  let L : Subalgebra F K :=
    { carrier := {x : K | x ^ (q₀ ^ ℓ) = x}
      mul_mem' := fun {a b} ha hb => by
        show (a * b) ^ (q₀ ^ ℓ) = a * b
        rw [mul_pow, ha, hb]
      one_mem' := one_pow _
      add_mem' := fun {a b} ha hb => by
        show (a + b) ^ (q₀ ^ ℓ) = a + b
        rw [frobenius_add_pow (F := F) rfl a b ℓ, ha, hb]
      zero_mem' := zero_pow (by omega)
      algebraMap_mem' := fun a => by
        show (algebraMap F K a) ^ (q₀ ^ ℓ) = algebraMap F K a
        rw [← map_pow, pow_card_pow a ℓ] }
  have hL_top : L = ⊤ := by
    rw [eq_top_iff]
    have hgen := Polynomial.SplittingField.adjoin_rootSet (K := F) (f := f)
    rw [← hgen, Algebra.adjoin_le_iff]
    intro x hx
    rw [Polynomial.mem_rootSet_of_ne hf_ne_F] at hx
    show x ^ (q₀ ^ ℓ) = x
    have : Polynomial.aeval x f = 0 := hx
    simp only [f, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] at this
    exact this
  have hK_card : Fintype.card K = q₀ ^ ℓ := by
    have h1 : (f.map (algebraMap F K)).roots.toFinset = Finset.univ := by
      ext x
      simp only [Multiset.mem_toFinset, hmem_root, Finset.mem_univ, iff_true]
      have hxL : x ∈ L := by rw [hL_top]; trivial
      exact hxL
    rw [← Finset.card_univ, ← h1, Multiset.toFinset_card_of_nodup hroots_nd, hroots_card]
  have hK_dim : Module.finrank F K = ℓ := by
    have hpow := Module.card_eq_pow_finrank (K := F) (V := K)
    rw [hK_card] at hpow
    exact Nat.pow_right_injective (Fintype.one_lt_card (α := F)) hpow.symm
  exact ⟨K, inferInstance, inferInstance, inferInstance, hK_card, hK_dim⟩

/-- **Theorem 4(a) (`thm:moore`, Matrix Form)**:
For every finite field `F` of order `q₀`, every `ℓ ≥ 1`, and every `ℓ × ℓ` spread set
`𝒳 ⊂ M_ℓ(F)` (`0 ∈ 𝒳`, `|𝒳| = q₀^ℓ`, `det(X - Y) ≠ 0` for all `X ≠ Y ∈ 𝒳`),
`∏_{X ∈ 𝒳 \ {0}} det(X) = (-1)^ℓ ∈ Fˣ`. -/
theorem moore_spread_det_prod
    {F : Type*} [Field F] [Fintype F]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (𝒳 : Finset (Matrix (Fin ℓ) (Fin ℓ) F))
    (h0 : (0 : Matrix (Fin ℓ) (Fin ℓ) F) ∈ 𝒳)
    (hcard : 𝒳.card = (Fintype.card F) ^ ℓ)
    (hspread : ∀ X ∈ 𝒳, ∀ Y ∈ 𝒳, X ≠ Y → (X - Y).det ≠ 0) :
    ∏ X ∈ 𝒳.erase 0, X.det = (-1 : F) ^ ℓ := by
  obtain ⟨K, _, _, _, hK_card, hK_dim⟩ := exists_fin_field_ext F hℓ
  set q₀ := Fintype.card F
  -- Choose an F-basis v of K indexed by Fin ℓ
  let v : Module.Basis (Fin ℓ) F K := Module.finBasisOfFinrankEq F K hK_dim
  -- Moore determinant M(v) is nonzero in K
  have hMv_ne : mooreDet q₀ v ≠ 0 := by
    rw [mooreDet_factorization (F := F) rfl v]
    rw [Finset.prod_ne_zero_iff]
    intro k _
    rw [Finset.prod_ne_zero_iff]
    intro a _
    intro hzero
    -- v k + ∑_{s < k} a s • v s = 0 contradicts linear independence of v
    let c : Fin ℓ → F := fun i =>
      if h : i.1 < k.1 then a ⟨i.1, h⟩ else if i = k then 1 else 0
    have hsum : ∑ i : Fin ℓ, c i • v i = 0 := by
      have hsplit : ∑ i : Fin ℓ, c i • v i =
          v k + ∑ s : Fin k.1, a s • v ⟨s.1, Nat.lt_trans s.2 k.2⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hk_c : c k = 1 := by simp [c]
        rw [hk_c, one_smul]
        congr 1
        have hsub : ∑ i ∈ Finset.univ.erase k, c i • v i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.1 < k.1), c i • v i := by
          symm
          apply Finset.sum_subset
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt hi.2, Finset.mem_univ i⟩
          · intro i hi hni
            have hki : i ≠ k := Finset.ne_of_mem_erase hi
            have hnotlt : ¬(i.1 < k.1) := by simpa using hni
            dsimp only [c]
            rw [dite_eq_right_iff.mpr (fun h => absurd h hnotlt), if_neg hki, zero_smul]
        rw [hsub]
        symm
        refine Finset.sum_bij (fun (s : Fin k.1) _ => (⟨s.1, Nat.lt_trans s.2 k.2⟩ : Fin ℓ))
          ?_ ?_ ?_ ?_
        · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩
        · intro s₁ _ s₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact ⟨⟨i.1, hi.2⟩, Finset.mem_univ _, rfl⟩
        · intro s _
          have hcs : c ⟨s.1, Nat.lt_trans s.2 k.2⟩ = a s := by
            dsimp only [c]; split_ifs with h <;> first | rfl | exact absurd s.2 h
          rw [hcs]
      rw [hsplit, hzero]
    have hck := Fintype.linearIndependent_iff.mp v.linearIndependent c hsum k
    simp [c] at hck
  -- Action of X ∈ M_ℓ(F) on K via the basis v: act X (v i) = ∑ t, X t i • v t
  let act (X : Matrix (Fin ℓ) (Fin ℓ) F) : K →ₗ[F] K :=
    v.constr F (fun i => ∑ t : Fin ℓ, X t i • v t)
  have hact_v : ∀ X i, act X (v i) = ∑ t : Fin ℓ, X t i • v t := fun X i => by
    simp [act]
  have hact_sub : ∀ X Y w, act (X - Y) w = act X w - act Y w := by
    intro X Y w
    have hlin : act (X - Y) = act X - act Y := by
      apply v.ext; intro i
      simp [hact_v, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [hlin, LinearMap.sub_apply]
  have hact_zero : ∀ w, act 0 w = 0 := by
    intro w
    have hlin : act 0 = 0 := by apply v.ext; intro i; simp [hact_v]
    rw [hlin, LinearMap.zero_apply]
  have hact_inj : ∀ X : Matrix (Fin ℓ) (Fin ℓ) F, X.det ≠ 0 → Function.Injective (act X) := by
    intro X hdet
    rw [injective_iff_map_eq_zero]
    intro w hw
    -- Express w in basis v: w = ∑ i, c i • v i
    let c : Fin ℓ → F := fun i => v.repr w i
    have hw_eq : w = ∑ i : Fin ℓ, c i • v i := (v.sum_repr w).symm
    have hmul : X.mulVec c = 0 := by
      have h1 : ∑ t : Fin ℓ, (X.mulVec c t) • v t = 0 := by
        calc ∑ t : Fin ℓ, (X.mulVec c t) • v t
            = ∑ t : Fin ℓ, (∑ i : Fin ℓ, X t i * c i) • v t := rfl
          _ = ∑ i : Fin ℓ, c i • ∑ t : Fin ℓ, X t i • v t := by
              simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
              rw [mul_comm]
          _ = act X w := by rw [hw_eq, map_sum]; simp [hact_v]
          _ = 0 := hw
      ext t
      exact Fintype.linearIndependent_iff.mp v.linearIndependent (X.mulVec c) h1 t
    have hc0 : c = 0 := by
      have hunit : IsUnit X.det := isUnit_iff_ne_zero.mpr hdet
      have hinv := congr_arg X⁻¹.mulVec hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact hinv
    rw [hw_eq, hc0]; simp
  -- Key determinant identity Eq. (17): det(X) * M(v) = M(act X v)
  have hkey : ∀ X : Matrix (Fin ℓ) (Fin ℓ) F,
      algebraMap F K X.det * mooreDet q₀ v = mooreDet q₀ (fun i => act X (v i)) := by
    intro X
    unfold mooreDet
    have hmat : mooreMatrix q₀ (fun i => act X (v i)) =
        (X.map (algebraMap F K))ᵀ * mooreMatrix q₀ v := by
      ext i j
      simp only [mooreMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, hact_v]
      rw [frobenius_sum_smul_pow (F := F) rfl Finset.univ (fun t => X t i) v j.1]
      apply Finset.sum_congr rfl
      intro t _
      rw [Algebra.smul_def]
    rw [hmat, Matrix.det_mul, Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  -- Multiply hkey over all X ∈ 𝒳.erase 0
  have hprod_eq :
      (∏ X ∈ 𝒳.erase 0, algebraMap F K X.det) * (mooreDet q₀ v) ^ (q₀ ^ ℓ - 1) =
        ∏ k : Fin ℓ, ∏ a : Fin k.1 → F,
          ∏ X ∈ 𝒳.erase 0, act X (v k + ∑ s : Fin k.1, a s • v ⟨s.1, Nat.lt_trans s.2 k.2⟩) := by
    have hcard_er : (𝒳.erase 0).card = q₀ ^ ℓ - 1 := by
      rw [Finset.card_erase_of_mem h0, hcard]
    calc (∏ X ∈ 𝒳.erase 0, algebraMap F K X.det) * (mooreDet q₀ v) ^ (q₀ ^ ℓ - 1)
        = ∏ X ∈ 𝒳.erase 0, (algebraMap F K X.det * mooreDet q₀ v) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_er]
      _ = ∏ X ∈ 𝒳.erase 0, mooreDet q₀ (fun i => act X (v i)) :=
          Finset.prod_congr rfl (fun X _ => hkey X)
      _ = ∏ X ∈ 𝒳.erase 0, ∏ k : Fin ℓ, ∏ a : Fin k.1 → F,
            act X (v k + ∑ s : Fin k.1, a s • v ⟨s.1, Nat.lt_trans s.2 k.2⟩) := by
          refine Finset.prod_congr rfl fun X _ => ?_
          rw [mooreDet_factorization (F := F) rfl]
          refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun a _ => ?_
          simp [map_add, map_sum, map_smul]
      _ = ∏ k : Fin ℓ, ∏ a : Fin k.1 → F,
            ∏ X ∈ 𝒳.erase 0, act X (v k + ∑ s : Fin k.1, a s • v ⟨s.1, Nat.lt_trans s.2 k.2⟩) := by
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun k _ => Finset.prod_comm
  -- For each nonzero w ∈ K, ∏ X ∈ 𝒳.erase 0, act X w = -1 by Wilson's theorem
  have hwilson : ∀ w : K, w ≠ 0 → ∏ X ∈ 𝒳.erase 0, act X w = (-1 : K) := by
    intro w hw
    rw [← prod_nonzero_eq_neg_one K]
    refine Finset.prod_bij (fun X _ => act X w) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro X hX
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0w
      have hXne : X ≠ 0 := Finset.ne_of_mem_erase hX
      have hdet : X.det ≠ 0 := by
        simpa using hspread X (Finset.mem_of_mem_erase hX) 0 h0 hXne
      have := hact_inj X hdet (h0w.trans (map_zero (act X)).symm)
      exact hw this
    · intro X₁ hX₁ X₂ hX₂ heq
      by_contra hne
      have hdet := hspread X₁ (Finset.mem_of_mem_erase hX₁) X₂ (Finset.mem_of_mem_erase hX₂) hne
      have hsub0 : act (X₁ - X₂) w = 0 := by rw [hact_sub, heq, sub_self]
      exact hw (hact_inj (X₁ - X₂) hdet (hsub0.trans (map_zero _).symm))
    · intro y hy
      have himg_sub : (𝒳.erase 0).image (fun X => act X w) ⊆ Finset.univ.erase (0 : K) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨X, hX, rfl⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h0w
        have hdet : X.det ≠ 0 := by
          simpa using hspread X (Finset.mem_of_mem_erase hX) 0 h0 (Finset.ne_of_mem_erase hX)
        exact hw (hact_inj X hdet (h0w.trans (map_zero _).symm))
      have himg_inj : Set.InjOn (fun X => act X w) ↑(𝒳.erase 0) := by
        intro X₁ hX₁ X₂ hX₂ heq
        dsimp only at heq
        by_contra hne
        have hdet := hspread X₁ (Finset.mem_of_mem_erase hX₁) X₂ (Finset.mem_of_mem_erase hX₂) hne
        have hsub0 : act (X₁ - X₂) w = 0 := by rw [hact_sub, heq, sub_self]
        exact hw (hact_inj (X₁ - X₂) hdet (hsub0.trans (map_zero _).symm))
      have himg_eq : (𝒳.erase 0).image (fun X => act X w) = Finset.univ.erase (0 : K) := by
        apply Finset.eq_of_subset_of_card_le himg_sub
        rw [Finset.card_image_of_injOn himg_inj, Finset.card_erase_of_mem h0, hcard,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hK_card]
      rw [← himg_eq, Finset.mem_image] at hy
      rcases hy with ⟨X, hX, rfl⟩
      exact ⟨X, hX, rfl⟩
  -- Simplify LHS: (mooreDet q₀ v)^(q₀^ℓ - 1) = 1
  have hMv_pow : (mooreDet q₀ v) ^ (q₀ ^ ℓ - 1) = 1 := by
    rw [← hK_card]
    exact FiniteField.pow_card_sub_one_eq_one (mooreDet q₀ v) hMv_ne
  rw [hMv_pow, mul_one] at hprod_eq
  -- Simplify RHS: ∏ k, ∏ a, (-1) = (-1)^(∑ k, q₀^k) = (-1)^ℓ
  have hfactor_ne : ∀ (k : Fin ℓ) (a : Fin k.1 → F),
      v k + ∑ s : Fin k.1, a s • v ⟨s.1, Nat.lt_trans s.2 k.2⟩ ≠ 0 := by
    intro k a hzero
    -- Already in mooreDet_factorization, so if this were 0 then mooreDet q₀ v = 0!
    apply hMv_ne
    rw [mooreDet_factorization (F := F) rfl v]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    exact hzero
  have hrhs :
      ∏ k : Fin ℓ, ∏ a : Fin k.1 → F,
        ∏ X ∈ 𝒳.erase 0, act X (v k + ∑ s : Fin k.1, a s • v ⟨s.1, Nat.lt_trans s.2 k.2⟩) =
      (-1 : K) ^ ℓ := by
    have h1 : ∀ k : Fin ℓ,
        ∏ a : Fin k.1 → F,
          ∏ X ∈ 𝒳.erase 0, act X (v k + ∑ s : Fin k.1, a s • v ⟨s.1, Nat.lt_trans s.2 k.2⟩) =
        (-1 : K) ^ (q₀ ^ k.1) := by
      intro k
      calc ∏ a : Fin k.1 → F,
            ∏ X ∈ 𝒳.erase 0, act X (v k + ∑ s : Fin k.1, a s • v ⟨s.1, Nat.lt_trans s.2 k.2⟩)
          = ∏ _a : Fin k.1 → F, (-1 : K) :=
            Finset.prod_congr rfl (fun a _ => hwilson _ (hfactor_ne k a))
        _ = (-1 : K) ^ (q₀ ^ k.1) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [Finset.prod_congr rfl (fun k _ => h1 k), Finset.prod_pow_eq_pow_sum]
    by_cases h2 : (2 : K) = 0
    · have hneg1 : (-1 : K) = 1 := by
        have : (1 : K) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
        exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact this)
      rw [hneg1, one_pow, one_pow]
    · have hq_odd : Odd q₀ := by
        set p := ringChar F
        have hp : p.Prime := CharP.char_is_prime F p
        obtain ⟨n, hc⟩ := FiniteField.card F p
        have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
        have hp_ne2 : p ≠ 2 := by
          intro hp2
          have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
          rw [hp2] at hp0
          exact h2 (by simpa using hp0)
        have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
        rw [show q₀ = p ^ (n : ℕ) from hc.2]
        exact hp_odd.pow
      have hpar : (∑ k : Fin ℓ, q₀ ^ k.1) % 2 = ℓ % 2 := by
        have hsum_mod : (∑ k : Fin ℓ, q₀ ^ k.1) % 2 = (∑ _k : Fin ℓ, 1) % 2 := by
          rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          rw [Nat.odd_iff.mp (hq_odd.pow (n := k.1))]
        rw [hsum_mod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [neg_one_pow_eq_pow_mod_two, hpar, ← neg_one_pow_eq_pow_mod_two]
  rw [hrhs, ← map_prod] at hprod_eq
  exact (algebraMap F K).injective (by simpa using hprod_eq)

end MooreDeterminant

/-! ### Part (a) Coordinate-Free Form & Part (b): Additive Segre Lemma of Tangents -/

section CoordFreeAndTangents

variable {F : Type*} [Field F] [Fintype F]

/-- Concatenate two `(2ℓ) × ℓ` matrices horizontally into a `(2ℓ) × (2ℓ)` matrix. -/
def concatCols {ℓ : ℕ} (A B : Matrix (Fin (2 * ℓ)) (Fin ℓ) F) :
    Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) F :=
  Matrix.of fun i j =>
    if h : j.1 < ℓ then A i ⟨j.1, h⟩ else B i ⟨j.1 - ℓ, by omega⟩

/-- Left-multiplying `concatCols A B` by `M` equals `concatCols (M * A) (M * B)`. -/
lemma mul_concatCols {ℓ : ℕ} (M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) F)
    (A B : Matrix (Fin (2 * ℓ)) (Fin ℓ) F) :
    M * concatCols A B = concatCols (M * A) (M * B) := by
  ext i j
  simp only [Matrix.mul_apply, concatCols, Matrix.of_apply]
  split_ifs with h <;> rfl

/-- Block determinant of `concatCols [I_ℓ; 0] [A; C]` equals `det C`. -/
lemma det_concatCols_topId {ℓ : ℕ} (A C : Matrix (Fin ℓ) (Fin ℓ) F) :
    let topId : Matrix (Fin (2 * ℓ)) (Fin ℓ) F :=
      Matrix.of fun i j => if i.1 = j.1 then 1 else 0
    let colAC : Matrix (Fin (2 * ℓ)) (Fin ℓ) F :=
      Matrix.of fun i j => if h : i.1 < ℓ then A ⟨i.1, h⟩ j else C ⟨i.1 - ℓ, by omega⟩ j
    (concatCols topId colAC).det = C.det := by
  intro topId colAC
  -- Reindex Fin (2 * ℓ) ≃ Fin ℓ ⊕ Fin ℓ to use Matrix.det_fromBlocks_zero₂₁
  let e : Fin ℓ ⊕ Fin ℓ ≃ Fin (2 * ℓ) :=
    { toFun := Sum.elim (fun i => ⟨i.1, by omega⟩) (fun i => ⟨i.1 + ℓ, by omega⟩)
      invFun := fun i => if h : i.1 < ℓ then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - ℓ, by omega⟩
      left_inv := fun x => by cases x with | inl i => simp [i.2] | inr i => simp [show ¬(i.1 + ℓ < ℓ) by omega]
      right_inv := fun i => by ext; dsimp; split_ifs with h <;> simp <;> omega }
  rw [← Matrix.det_reindex_self e.symm (concatCols topId colAC)]
  have hblk : Matrix.reindex e.symm e.symm (concatCols topId colAC) =
      Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) F) A 0 C := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [Matrix.reindex_apply, e, concatCols, topId, Matrix.one_apply, Fin.ext_iff, i.2, j.2]
      | inr j =>
        simp [Matrix.reindex_apply, e, concatCols, colAC, i.2, show ¬(j.1 + ℓ < ℓ) by omega]
    | inr i =>
      cases j with
      | inl j =>
        simp [Matrix.reindex_apply, e, concatCols, topId, j.2, show i.1 + ℓ ≠ j.1 by omega]
      | inr j =>
        simp [Matrix.reindex_apply, e, concatCols, colAC, show ¬(i.1 + ℓ < ℓ) by omega,
          show ¬(j.1 + ℓ < ℓ) by omega]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- Block determinant of `concatCols [0; I_ℓ] [A; C]` equals `(-1)^ℓ * det A`. -/
lemma det_concatCols_botId {ℓ : ℕ} (A C : Matrix (Fin ℓ) (Fin ℓ) F) :
    let botId : Matrix (Fin (2 * ℓ)) (Fin ℓ) F :=
      Matrix.of fun i j => if i.1 = j.1 + ℓ then 1 else 0
    let colAC : Matrix (Fin (2 * ℓ)) (Fin ℓ) F :=
      Matrix.of fun i j => if h : i.1 < ℓ then A ⟨i.1, h⟩ j else C ⟨i.1 - ℓ, by omega⟩ j
    (concatCols botId colAC).det = (-1 : F) ^ ℓ * A.det := by
  intro botId colAC
  let e : Fin ℓ ⊕ Fin ℓ ≃ Fin (2 * ℓ) :=
    { toFun := Sum.elim (fun i => ⟨i.1, by omega⟩) (fun i => ⟨i.1 + ℓ, by omega⟩)
      invFun := fun i => if h : i.1 < ℓ then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - ℓ, by omega⟩
      left_inv := fun x => by cases x with | inl i => simp [i.2] | inr i => simp [show ¬(i.1 + ℓ < ℓ) by omega]
      right_inv := fun i => by ext; dsimp; split_ifs with h <;> simp <;> omega }
  rw [← Matrix.det_reindex_self e.symm (concatCols botId colAC)]
  have hblk : Matrix.reindex e.symm e.symm (concatCols botId colAC) =
      Matrix.fromBlocks (0 : Matrix (Fin ℓ) (Fin ℓ) F) A 1 C := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [Matrix.reindex_apply, e, concatCols, botId, j.2, show i.1 ≠ j.1 + ℓ by omega]
      | inr j =>
        simp [Matrix.reindex_apply, e, concatCols, colAC, i.2, show ¬(j.1 + ℓ < ℓ) by omega]
    | inr i =>
      cases j with
      | inl j =>
        simp [Matrix.reindex_apply, e, concatCols, botId, Matrix.one_apply, Fin.ext_iff, j.2]
      | inr j =>
        simp [Matrix.reindex_apply, e, concatCols, colAC, show ¬(i.1 + ℓ < ℓ) by omega,
          show ¬(j.1 + ℓ < ℓ) by omega]
  rw [hblk]
  -- Swap the two block rows via Sum.swap (sign (-1)^ℓ)
  let sw : Fin ℓ ⊕ Fin ℓ ≃ Fin ℓ ⊕ Fin ℓ := Equiv.sumComm (Fin ℓ) (Fin ℓ)
  have hsign : (Equiv.Perm.sign sw : F) = (-1 : F) ^ ℓ := by
    have hsw_eq : sw = (List.finRange ℓ).foldl
        (fun p (i : Fin ℓ) => p * Equiv.swap (Sum.inl i) (Sum.inr i)) 1 := by
      have hfold : ∀ (L : List (Fin ℓ)) (p : Equiv.Perm (Fin ℓ ⊕ Fin ℓ)),
          L.Nodup →
          ∀ x : Fin ℓ ⊕ Fin ℓ,
            (L.foldl (fun q i => q * Equiv.swap (Sum.inl i) (Sum.inr i)) p) x =
              match x with
              | Sum.inl j => if j ∈ L then p (Sum.inr j) else p (Sum.inl j)
              | Sum.inr j => if j ∈ L then p (Sum.inl j) else p (Sum.inr j) := by
        intro L
        induction L with
        | nil => intro p _ x; cases x <;> simp
        | cons a t ih =>
          intro p hnd x
          rw [List.nodup_cons] at hnd
          simp only [List.foldl_cons]
          rw [ih (p * Equiv.swap (Sum.inl a) (Sum.inr a)) hnd.2 x]
          cases x with
          | inl j =>
            by_cases hjt : j ∈ t
            · have hja : j ≠ a := fun h => hnd.1 (h ▸ hjt)
              simp [hjt, hja, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
            · by_cases hja : j = a
              · subst hja; simp [hjt, Equiv.Perm.mul_apply]
              · simp [hjt, hja, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
          | inr j =>
            by_cases hjt : j ∈ t
            · have hja : j ≠ a := fun h => hnd.1 (h ▸ hjt)
              simp [hjt, hja, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
            · by_cases hja : j = a
              · subst hja; simp [hjt, Equiv.Perm.mul_apply]
              · simp [hjt, hja, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      ext x
      rw [hfold (List.finRange ℓ) 1 (List.nodup_finRange ℓ) x]
      cases x with
      | inl j => simp [sw]
      | inr j => simp [sw]
    have hsign_fold : ∀ (L : List (Fin ℓ)) (p : Equiv.Perm (Fin ℓ ⊕ Fin ℓ)),
        Equiv.Perm.sign (L.foldl (fun q i => q * Equiv.swap (Sum.inl i) (Sum.inr i)) p) =
          Equiv.Perm.sign p * (-1 : ℤˣ) ^ L.length := by
      intro L
      induction L with
      | nil => intro p; simp
      | cons a t ih =>
        intro p
        simp only [List.foldl_cons, List.length_cons]
        rw [ih, map_mul, Equiv.Perm.sign_swap (by simp : (Sum.inl a : Fin ℓ ⊕ Fin ℓ) ≠ Sum.inr a),
          pow_succ]
        simp [mul_assoc, mul_comm, mul_left_comm]
    rw [hsw_eq, hsign_fold, map_one, one_mul, List.length_finRange]
    simp
  have hrow : Matrix.fromBlocks (0 : Matrix (Fin ℓ) (Fin ℓ) F) A 1 C =
      (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) F) C 0 A).submatrix sw id := by
    ext i j; cases i <;> cases j <;> simp [sw]
  rw [hrow, Matrix.det_permute, hsign, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- **Theorem 4(a) (`thm:moore`, Coordinate-Free Form)**:
For every `(ℓ - 1)`-spread `{B_0, ..., B_{q₀^ℓ}}` in `F^{2ℓ}` (given by `(2ℓ) × ℓ` basis
matrices `B_k` with `det([B_a | B_b]) ≠ 0` for all `a ≠ b`), and any `i ≠ j`,
`∏_{k ∉ {i, j}} det([B_i | B_k]) / det([B_j | B_k]) = (-1)^ℓ`. -/
theorem coord_free_spread_prod
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (B : Fin ((Fintype.card F) ^ ℓ + 1) → Matrix (Fin (2 * ℓ)) (Fin ℓ) F)
    (hspread : ∀ a b, a ≠ b → (concatCols (B a) (B b)).det ≠ 0)
    {i j : Fin ((Fintype.card F) ^ ℓ + 1)} (hij : i ≠ j) :
    ∏ k ∈ (Finset.univ.erase i).erase j,
      (concatCols (B i) (B k)).det / (concatCols (B j) (B k)).det = (-1 : F) ^ ℓ := by
  let q₀ := Fintype.card F
  let M : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) F := (concatCols (B i) (B j))⁻¹
  have hM_unit : IsUnit (concatCols (B i) (B j)).det := isUnit_iff_ne_zero.mpr (hspread i j hij)
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (hspread i j hij)
  let A (k : Fin ((Fintype.card F) ^ ℓ + 1)) : Matrix (Fin ℓ) (Fin ℓ) F :=
    Matrix.of fun r c => (M * B k) ⟨r.1, by omega⟩ c
  let C (k : Fin ((Fintype.card F) ^ ℓ + 1)) : Matrix (Fin ℓ) (Fin ℓ) F :=
    Matrix.of fun r c => (M * B k) ⟨r.1 + ℓ, by omega⟩ c
  have hMB_eq : ∀ k, M * B k =
      Matrix.of fun r c => if h : r.1 < ℓ then A k ⟨r.1, h⟩ c else C k ⟨r.1 - ℓ, by omega⟩ c := by
    intro k; ext r c; dsimp [A, C]; split_ifs with h
    · rfl
    · show (M * B k) r c = (M * B k) ⟨r.1 - ℓ + ℓ, by omega⟩ c
      have hr_eq : r = ⟨r.1 - ℓ + ℓ, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hr_eq]
  have hMBi : M * B i = Matrix.of fun r c => if r.1 = c.1 then 1 else 0 := by
    have h1 : M * concatCols (B i) (B j) = 1 := Matrix.nonsing_inv_mul _ hM_unit
    ext r c
    have := congr_fun (congr_fun h1 r) ⟨c.1, by omega⟩
    rw [mul_concatCols] at this
    simpa [concatCols, c.2, Matrix.one_apply, Fin.ext_iff] using this
  have hMBj : M * B j = Matrix.of fun r c => if r.1 = c.1 + ℓ then 1 else 0 := by
    have h1 : M * concatCols (B i) (B j) = 1 := Matrix.nonsing_inv_mul _ hM_unit
    ext r c
    have := congr_fun (congr_fun h1 r) ⟨c.1 + ℓ, by omega⟩
    rw [mul_concatCols] at this
    have hnot : ¬(c.1 + ℓ < ℓ) := by omega
    simpa [concatCols, hnot, Matrix.one_apply, Fin.ext_iff] using this
  have hdet_ik : ∀ k, M.det * (concatCols (B i) (B k)).det = (C k).det := by
    intro k
    rw [← Matrix.det_mul, mul_concatCols, hMBi, hMB_eq k, det_concatCols_topId]
  have hdet_jk : ∀ k, M.det * (concatCols (B j) (B k)).det = (-1 : F) ^ ℓ * (A k).det := by
    intro k
    rw [← Matrix.det_mul, mul_concatCols, hMBj, hMB_eq k, det_concatCols_botId]
  let S : Finset (Fin ((Fintype.card F) ^ ℓ + 1)) := (Finset.univ.erase i).erase j
  have hS_card : S.card = q₀ ^ ℓ - 1 := by
    dsimp only [S, q₀]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hCk_ne : ∀ k ∈ S, (C k).det ≠ 0 := by
    intro k hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    rw [← hdet_ik k]
    exact mul_ne_zero hM_det (hspread i k hki.symm)
  have hAk_ne : ∀ k ∈ S, (A k).det ≠ 0 := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hne : (-1 : F) ^ ℓ * (A k).det ≠ 0 := by
      rw [← hdet_jk k]
      exact mul_ne_zero hM_det (hspread j k hkj.symm)
    exact right_ne_zero_of_mul hne
  let X (k : Fin (q₀ ^ ℓ + 1)) : Matrix (Fin ℓ) (Fin ℓ) F := A k * (C k)⁻¹
  have hX_det : ∀ k ∈ S, (X k).det = (A k).det / (C k).det := by
    intro k hk
    simp [X, Matrix.det_mul, Matrix.det_nonsing_inv, div_eq_mul_inv]
  have hX_ne0 : ∀ k ∈ S, (X k).det ≠ 0 := by
    intro k hk; rw [hX_det k hk]; exact div_ne_zero (hAk_ne k hk) (hCk_ne k hk)
  -- For distinct k₁, k₂ ∈ S, det(X k₁ - X k₂) ≠ 0
  have hX_diff : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ → (X k₁ - X k₂).det ≠ 0 := by
    intro k₁ hk₁ k₂ hk₂ hne
    -- M * [B k₁ | B k₂] = [A k₁, A k₂; C k₁, C k₂] = [X k₁, X k₂; I, I] * diag(C k₁, C k₂)
    -- so det(M) * det([B k₁ | B k₂]) = (-1)^ℓ * det(X k₁ - X k₂) * det(C k₁) * det(C k₂)
    have hprod_ne : (M * concatCols (B k₁) (B k₂)).det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero hM_det (hspread k₁ k₂ hne)
    intro h0
    apply hprod_ne
    -- Column operations: if det(X k₁ - X k₂) = 0, there is nonzero v with (X k₁ - X k₂) v = 0,
    -- hence w = [C k₁⁻¹ v; -C k₂⁻¹ v] ≠ 0 is in kernel of M * [B k₁ | B k₂]
    obtain ⟨v, hv0, hXv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let w : Fin (2 * ℓ) → F := fun r =>
      if h : r.1 < ℓ then ((C k₁)⁻¹.mulVec v) ⟨r.1, h⟩ else -((C k₂)⁻¹.mulVec v) ⟨r.1 - ℓ, by omega⟩
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv0
      have h1 : (C k₁)⁻¹.mulVec v = 0 := by
        ext r
        have := congr_fun hw0 ⟨r.1, by omega⟩
        simpa [w, r.2] using this
      have h2 := congr_arg (C k₁).mulVec h1
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hCk_ne k₁ hk₁)),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      exact h2
    have hMw : (M * concatCols (B k₁) (B k₂)).mulVec w = 0 := by
      rw [mul_concatCols, hMB_eq k₁, hMB_eq k₂]
      ext r
      simp only [Matrix.mulVec, dotProduct, concatCols, Matrix.of_apply, Pi.zero_apply]
      -- Split sum over Fin (2 * ℓ) into < ℓ and ≥ ℓ
      let e : Fin ℓ ⊕ Fin ℓ ≃ Fin (2 * ℓ) :=
        { toFun := Sum.elim (fun a => ⟨a.1, by omega⟩) (fun a => ⟨a.1 + ℓ, by omega⟩)
          invFun := fun a => if h : a.1 < ℓ then Sum.inl ⟨a.1, h⟩ else Sum.inr ⟨a.1 - ℓ, by omega⟩
          left_inv := fun a => by cases a with | inl a => simp [a.2] | inr a => simp [show ¬(a.1 + ℓ < ℓ) by omega]
          right_inv := fun a => by ext; dsimp; split_ifs with h <;> simp <;> omega }
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      by_cases hr : r.1 < ℓ
      · have hL : ∑ a : Fin ℓ, A k₁ ⟨r.1, hr⟩ a * ((C k₁)⁻¹.mulVec v) a = (X k₁).mulVec v ⟨r.1, hr⟩ := by
          have := congr_fun (Matrix.mulVec_mulVec v (A k₁) (C k₁)⁻¹) ⟨r.1, hr⟩
          simpa [X, Matrix.mulVec, dotProduct] using this
        have hR : ∑ a : Fin ℓ, A k₂ ⟨r.1, hr⟩ a * (-((C k₂)⁻¹.mulVec v) a) =
            -((X k₂).mulVec v ⟨r.1, hr⟩) := by
          have := congr_fun (Matrix.mulVec_mulVec v (A k₂) (C k₂)⁻¹) ⟨r.1, hr⟩
          simp only [mul_neg, Finset.sum_neg_distrib]
          exact congr_arg Neg.neg (by simpa [X, Matrix.mulVec, dotProduct] using this)
        have h1 : (∑ a : Fin ℓ,
            (if h : (e (Sum.inl a)).1 < ℓ then (if h' : r.1 < ℓ then A k₁ ⟨r.1, h'⟩ ⟨(e (Sum.inl a)).1, h⟩ else C k₁ ⟨r.1 - ℓ, by omega⟩ ⟨(e (Sum.inl a)).1, h⟩)
             else (if h' : r.1 < ℓ then A k₂ ⟨r.1, h'⟩ ⟨(e (Sum.inl a)).1 - ℓ, by omega⟩ else C k₂ ⟨r.1 - ℓ, by omega⟩ ⟨(e (Sum.inl a)).1 - ℓ, by omega⟩)) *
            w (e (Sum.inl a))) = ∑ a : Fin ℓ, A k₁ ⟨r.1, hr⟩ a * ((C k₁)⁻¹.mulVec v) a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp [e, w]; simp [a.2, hr]
        have h2 : (∑ a : Fin ℓ,
            (if h : (e (Sum.inr a)).1 < ℓ then (if h' : r.1 < ℓ then A k₁ ⟨r.1, h'⟩ ⟨(e (Sum.inr a)).1, h⟩ else C k₁ ⟨r.1 - ℓ, by omega⟩ ⟨(e (Sum.inr a)).1, h⟩)
             else (if h' : r.1 < ℓ then A k₂ ⟨r.1, h'⟩ ⟨(e (Sum.inr a)).1 - ℓ, by omega⟩ else C k₂ ⟨r.1 - ℓ, by omega⟩ ⟨(e (Sum.inr a)).1 - ℓ, by omega⟩)) *
            w (e (Sum.inr a))) = ∑ a : Fin ℓ, A k₂ ⟨r.1, hr⟩ a * (-((C k₂)⁻¹.mulVec v) a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp [e, w]; simp [show ¬(a.1 + ℓ < ℓ) by omega, hr]
        rw [h1, h2, hL, hR, ← sub_eq_add_neg]
        have := congr_fun hXv ⟨r.1, hr⟩
        simpa [Matrix.sub_mulVec] using this
      · have hL : ∑ a : Fin ℓ, C k₁ ⟨r.1 - ℓ, by omega⟩ a * ((C k₁)⁻¹.mulVec v) a = v ⟨r.1 - ℓ, by omega⟩ := by
          have := congr_fun (by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hCk_ne k₁ hk₁)),
              Matrix.one_mulVec] : (C k₁).mulVec ((C k₁)⁻¹.mulVec v) = v) ⟨r.1 - ℓ, by omega⟩
          simpa [Matrix.mulVec, dotProduct] using this
        have hR : ∑ a : Fin ℓ, C k₂ ⟨r.1 - ℓ, by omega⟩ a * (-((C k₂)⁻¹.mulVec v) a) = -(v ⟨r.1 - ℓ, by omega⟩) := by
          have := congr_fun (by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hCk_ne k₂ hk₂)),
              Matrix.one_mulVec] : (C k₂).mulVec ((C k₂)⁻¹.mulVec v) = v) ⟨r.1 - ℓ, by omega⟩
          simp only [mul_neg, Finset.sum_neg_distrib]
          exact congr_arg Neg.neg (by simpa [Matrix.mulVec, dotProduct] using this)
        have h1 : (∑ a : Fin ℓ,
            (if h : (e (Sum.inl a)).1 < ℓ then (if h' : r.1 < ℓ then A k₁ ⟨r.1, h'⟩ ⟨(e (Sum.inl a)).1, h⟩ else C k₁ ⟨r.1 - ℓ, by omega⟩ ⟨(e (Sum.inl a)).1, h⟩)
             else (if h' : r.1 < ℓ then A k₂ ⟨r.1, h'⟩ ⟨(e (Sum.inl a)).1 - ℓ, by omega⟩ else C k₂ ⟨r.1 - ℓ, by omega⟩ ⟨(e (Sum.inl a)).1 - ℓ, by omega⟩)) *
            w (e (Sum.inl a))) = ∑ a : Fin ℓ, C k₁ ⟨r.1 - ℓ, by omega⟩ a * ((C k₁)⁻¹.mulVec v) a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp [e, w]; simp [a.2, hr]
        have h2 : (∑ a : Fin ℓ,
            (if h : (e (Sum.inr a)).1 < ℓ then (if h' : r.1 < ℓ then A k₁ ⟨r.1, h'⟩ ⟨(e (Sum.inr a)).1, h⟩ else C k₁ ⟨r.1 - ℓ, by omega⟩ ⟨(e (Sum.inr a)).1, h⟩)
             else (if h' : r.1 < ℓ then A k₂ ⟨r.1, h'⟩ ⟨(e (Sum.inr a)).1 - ℓ, by omega⟩ else C k₂ ⟨r.1 - ℓ, by omega⟩ ⟨(e (Sum.inr a)).1 - ℓ, by omega⟩)) *
            w (e (Sum.inr a))) = ∑ a : Fin ℓ, C k₂ ⟨r.1 - ℓ, by omega⟩ a * (-((C k₂)⁻¹.mulVec v) a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp [e, w]; simp [show ¬(a.1 + ℓ < ℓ) by omega, hr]
        rw [h1, h2, hL, hR, add_neg_cancel]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hMw⟩
  let 𝒳 : Finset (Matrix (Fin ℓ) (Fin ℓ) F) := insert 0 (S.image X)
  have hne_fin : Nonempty (Fin ℓ) := ⟨⟨0, by omega⟩⟩
  have h0_not : (0 : Matrix (Fin ℓ) (Fin ℓ) F) ∉ S.image X := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨k, hk, hk0⟩
    have := hX_ne0 k hk
    rw [hk0, Matrix.det_zero] at this
    exact this rfl
  have hX_inj : Set.InjOn X ↑S := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    have := hX_diff k₁ hk₁ k₂ hk₂ hne
    rw [heq, sub_self, Matrix.det_zero] at this
    exact this rfl
  have h𝒳_card : 𝒳.card = q₀ ^ ℓ := by
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injOn hX_inj, hS_card]
    have : 1 ≤ q₀ ^ ℓ := Nat.one_le_pow ℓ q₀ Fintype.card_pos
    omega
  have h𝒳_spread : ∀ Y₁ ∈ 𝒳, ∀ Y₂ ∈ 𝒳, Y₁ ≠ Y₂ → (Y₁ - Y₂).det ≠ 0 := by
    intro Y₁ hY₁ Y₂ hY₂ hne
    rcases Finset.mem_insert.mp hY₁ with rfl | h1
    · rcases Finset.mem_insert.mp hY₂ with rfl | h2
      · exact absurd rfl hne
      · rcases Finset.mem_image.mp h2 with ⟨k, hk, rfl⟩
        rw [zero_sub, Matrix.det_neg]
        exact mul_ne_zero (pow_ne_zero _ (by simp)) (hX_ne0 k hk)
    · rcases Finset.mem_image.mp h1 with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_insert.mp hY₂ with rfl | h2
      · simpa using hX_ne0 k₁ hk₁
      · rcases Finset.mem_image.mp h2 with ⟨k₂, hk₂, rfl⟩
        exact hX_diff k₁ hk₁ k₂ hk₂ (fun h => hne (h ▸ rfl))
  have hprodX := moore_spread_det_prod hℓ 𝒳 (Finset.mem_insert_self 0 _) h𝒳_card h𝒳_spread
  have herase : 𝒳.erase 0 = S.image X := Finset.erase_insert h0_not
  rw [herase, Finset.prod_image hX_inj] at hprodX
  -- Now relate each ratio det([B i | B k]) / det([B j | B k]) to (-1)^ℓ * (X k).det⁻¹
  have hratio : ∀ k ∈ S,
      (concatCols (B i) (B k)).det / (concatCols (B j) (B k)).det =
        (-1 : F) ^ ℓ * (X k).det⁻¹ := by
    intro k hk
    have h1 := hdet_ik k
    have h2 := hdet_jk k
    rw [hX_det k hk]
    have hCk := hCk_ne k hk
    have hAk := hAk_ne k hk
    have hjk_ne : (concatCols (B j) (B k)).det ≠ 0 := hspread j k (Finset.ne_of_mem_erase hk).symm
    have hsign_sq : ((-1 : F) ^ ℓ) * ((-1 : F) ^ ℓ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    field_simp
    calc (concatCols (B i) (B k)).det * (A k).det
        = (M.det * (concatCols (B i) (B k)).det) * (A k).det * M.det⁻¹ := by
          field_simp
      _ = (C k).det * (A k).det * M.det⁻¹ := by rw [h1]
      _ = (C k).det * (((-1 : F) ^ ℓ) * ((-1 : F) ^ ℓ) * (A k).det) * M.det⁻¹ := by
          rw [hsign_sq, one_mul]
      _ = (-1 : F) ^ ℓ * (C k).det * (M.det * (concatCols (B j) (B k)).det) * M.det⁻¹ := by
          rw [h2]; ring
      _ = (-1 : F) ^ ℓ * (C k).det * (concatCols (B j) (B k)).det := by
          field_simp
      _ = (concatCols (B j) (B k)).det * (-1 : F) ^ ℓ * (C k).det := by ring
  rw [Finset.prod_congr rfl hratio, Finset.prod_mul_distrib, Finset.prod_const, hS_card,
    Finset.prod_inv_distrib, hprodX]
  have hsign_pow : ((-1 : F) ^ ℓ) ^ (q₀ ^ ℓ - 1) = 1 := by
    by_cases h2 : (2 : F) = 0
    · have hneg1 : (-1 : F) = 1 := by
        have : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
        exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact this)
      rw [hneg1, one_pow, one_pow]
    · have hq_odd : Odd q₀ := by
        set p := ringChar F
        have hp : p.Prime := CharP.char_is_prime F p
        obtain ⟨n, hc⟩ := FiniteField.card F p
        have hp_ne2 : p ≠ 2 := by
          intro hp2
          have hp0 : (p : F) = 0 := CharP.cast_eq_zero F p
          rw [hp2] at hp0
          exact h2 (by simpa using hp0)
        rw [show q₀ = p ^ (n : ℕ) from hc.2]
        exact (hp.odd_of_ne_two hp_ne2).pow
      have heven : Even (q₀ ^ ℓ - 1) := by
        rcases hq_odd.pow (n := ℓ) with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      rcases heven with ⟨m, hm⟩
      rw [hm, ← two_mul, ← pow_mul, show ℓ * (2 * m) = 2 * (ℓ * m) by ring, pow_mul]
      norm_num
  have hsign_inv : ((-1 : F) ^ ℓ)⁻¹ = (-1 : F) ^ ℓ :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, pow_mul]; norm_num)
  rw [hsign_pow, one_mul, hsign_inv]

omit [Fintype F] in
/-- **Theorem 4(b) (`thm:moore`, Abstract Cyclic Cocycle & Symmetric Rescaling)**:
Whenever an even-`ℓ` spread-ratio identity gives
`(η(a, b, x) / η(a, b, y)) * ∏_{k ∉ {a, b, x, y}} (c(a, b, x, k) / c(a, b, y, k)) = 1`
with symmetric `c` (non-vanishing on distinct 4-tuples), cycling `(b, x, y)` yields the
strictly symmetric cocycle Eq. (15) and rescales `η(a, ·, ·)` to a symmetric pairing. -/
theorem additive_segre_cocycle_d5
    {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ι → F)
    (hc_symm : ∀ a b x y, c a b x y = c a x b y ∧ c a b x y = c a b y x)
    (hc_ne : ∀ a b x y, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y → c a b x y ≠ 0)
    (η : ι → ι → ι → F)
    (hη_ne : ∀ a b x, a ≠ b → a ≠ x → b ≠ x → η a b x ≠ 0)
    (hspread : ∀ a b x y, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y →
      (η a b x / η a b y) *
        ∏ k ∈ (((Finset.univ.erase a).erase b).erase x).erase y,
          (c a b x k / c a b y k) = 1)
    {a b x y : ι} (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y) :
    η a b x * η a x y * η a y b = η a b y * η a y x * η a x b := by
  let S : Finset ι := (((Finset.univ.erase a).erase b).erase x).erase y
  have hS_perm1 : (((Finset.univ.erase a).erase x).erase y).erase b = S := by
    ext k; simp [S]; tauto
  have hS_perm2 : (((Finset.univ.erase a).erase y).erase b).erase x = S := by
    ext k; simp [S]; tauto
  have h1 := hspread a b x y hab hax hay hbx hby hxy
  have h2 := hspread a x y b hax hay hab hxy hbx.symm hby.symm
  have h3 := hspread a y b x hay hab hax hby.symm hxy.symm hbx
  rw [hS_perm1] at h2
  rw [hS_perm2] at h3
  have hmul : ((η a b x / η a b y) * ∏ k ∈ S, (c a b x k / c a b y k)) *
      ((η a x y / η a x b) * ∏ k ∈ S, (c a x y k / c a x b k)) *
      ((η a y b / η a y x) * ∏ k ∈ S, (c a y b k / c a y x k)) = 1 := by
    rw [h1, h2, h3]; ring
  have hprod_cancel :
      (∏ k ∈ S, (c a b x k / c a b y k)) *
      (∏ k ∈ S, (c a x y k / c a x b k)) *
      (∏ k ∈ S, (c a y b k / c a y x k)) = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro k hk
    have hka : k ≠ a := by simp [S] at hk; exact hk.2.2.2
    have hkb : k ≠ b := by simp [S] at hk; exact hk.2.2.1
    have hkx : k ≠ x := by simp [S] at hk; exact hk.2.1
    have hky : k ≠ y := by simp [S] at hk; exact hk.1
    have hcbx : c a b x k = c a x b k := (hc_symm a b x k).1
    have hcby : c a b y k = c a y b k := (hc_symm a b y k).1
    have hcxy : c a x y k = c a y x k := (hc_symm a x y k).1
    have hne1 := hc_ne a x b k hax hab hka.symm hbx.symm hkx.symm hkb.symm
    have hne2 := hc_ne a y b k hay hab hka.symm hby.symm hky.symm hkb.symm
    have hne3 := hc_ne a y x k hay hax hka.symm hxy.symm hky.symm hkx.symm
    rw [hcbx, hcby, hcxy]
    field_simp
  have hη_prod : (η a b x / η a b y) * (η a x y / η a x b) * (η a y b / η a y x) = 1 := by
    have : ((η a b x / η a b y) * (η a x y / η a x b) * (η a y b / η a y x)) *
        ((∏ k ∈ S, (c a b x k / c a b y k)) * (∏ k ∈ S, (c a x y k / c a x b k)) *
         (∏ k ∈ S, (c a y b k / c a y x k))) = 1 := by
      calc _ = ((η a b x / η a b y) * ∏ k ∈ S, (c a b x k / c a b y k)) *
            ((η a x y / η a x b) * ∏ k ∈ S, (c a x y k / c a x b k)) *
            ((η a y b / η a y x) * ∏ k ∈ S, (c a y b k / c a y x k)) := by ring
        _ = 1 := hmul
    rw [hprod_cancel, mul_one] at this
    exact this
  have hne1 := hη_ne a b y hab hay hby
  have hne2 := hη_ne a x b hax hab hbx.symm
  have hne3 := hη_ne a y x hay hax hxy.symm
  field_simp at hη_prod
  linear_combination hη_prod

omit [Fintype F] in
/-- **Theorem 4(b) (`thm:moore`, Symmetric Rescaling at `d = 5`)**:
Fixing any reference index `b₀ ≠ a`, rescaling `η'(a, b, x) = (η(a, b₀, b) / η(a, b, b₀)) * η(a, b, x)`
for `b ≠ b₀` (and `η'(a, b₀, x) = η(a, b₀, x)`) produces a strictly symmetric `Fˣ`-valued pairing. -/
theorem additive_segre_symmetric_d5
    {ι : Type*}
    (η : ι → ι → ι → F)
    (hη_ne : ∀ a b x, a ≠ b → a ≠ x → b ≠ x → η a b x ≠ 0)
    (hcocycle : ∀ a b x y, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y →
      η a b x * η a x y * η a y b = η a b y * η a y x * η a x b)
    (a b₀ : ι) (hab₀ : a ≠ b₀) :
    let η' : ι → ι → F := fun b x =>
      if b = b₀ then η a b₀ x else (η a b₀ b / η a b b₀) * η a b x
    ∀ b x : ι, b ≠ a → x ≠ a → b ≠ x → η' b x = η' x b := by
  intro η' b x hba hxa hbx
  by_cases hbb₀ : b = b₀
  · subst hbb₀
    have hxb₀ : x ≠ b := hbx.symm
    simp only [η', ↓reduceIte, hxb₀]
    have hne := hη_ne a x b hxa.symm hab₀ hxb₀
    field_simp
  · by_cases hxb₀ : x = b₀
    · subst hxb₀
      simp only [η', ↓reduceIte, hbb₀]
      have hne := hη_ne a b x hba.symm hab₀ hbx
      field_simp
    · simp only [η', hbb₀, hxb₀, ↓reduceIte]
      have hcoc := hcocycle a b₀ b x hab₀ hba.symm hxa.symm (Ne.symm hbb₀) (Ne.symm hxb₀) hbx
      have hne1 := hη_ne a b b₀ hba.symm hab₀ hbb₀
      have hne2 := hη_ne a x b₀ hxa.symm hab₀ hxb₀
      field_simp
      linear_combination hcoc

omit [Fintype F] in
/-- **Theorem 4(b) (`thm:moore`, `d = 6` Cocycle and Symmetric Rescaling)**:
Exact same cocycle identity Eq. (16) and symmetric rescaling for the degree-2 tangent form
`F_{a,b,c}(x) = ⟨η^{(1)}_{a,b,c}, Λ_x⟩ ⟨η^{(2)}_{a,b,c}, Λ_x⟩` at `d = 6` (`r = 5`). -/
theorem additive_segre_cocycle_d6
    {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ι → ι → F)
    (hc_symm : ∀ a b u x y, c a b u x y = c a b x u y ∧ c a b u x y = c a b u y x)
    (hc_ne : ∀ a b u x y,
      a ≠ b → a ≠ u → a ≠ x → a ≠ y → b ≠ u → b ≠ x → b ≠ y → u ≠ x → u ≠ y → x ≠ y →
      c a b u x y ≠ 0)
    (T : ι → ι → ι → ι → F)
    (hT_ne : ∀ a b u x, a ≠ b → a ≠ u → a ≠ x → b ≠ u → b ≠ x → u ≠ x → T a b u x ≠ 0)
    (hspread : ∀ a b u x y,
      a ≠ b → a ≠ u → a ≠ x → a ≠ y → b ≠ u → b ≠ x → b ≠ y → u ≠ x → u ≠ y → x ≠ y →
      (T a b u x / T a b u y) *
        ∏ k ∈ ((((Finset.univ.erase a).erase b).erase u).erase x).erase y,
          (c a b u x k / c a b u y k) = 1)
    {a b u x y : ι}
    (hab : a ≠ b) (hau : a ≠ u) (hax : a ≠ x) (hay : a ≠ y)
    (hbu : b ≠ u) (hbx : b ≠ x) (hby : b ≠ y)
    (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    T a b u x * T a b x y * T a b y u = T a b u y * T a b y x * T a b x u := by
  -- Apply additive_segre_cocycle_d5 to the subtype `{k : ι // k ≠ a}` with fixed `b`!
  let S : Finset ι := ((((Finset.univ.erase a).erase b).erase u).erase x).erase y
  have hS1 : ((((Finset.univ.erase a).erase b).erase x).erase y).erase u = S := by
    ext k; simp [S]; tauto
  have hS2 : ((((Finset.univ.erase a).erase b).erase y).erase u).erase x = S := by
    ext k; simp [S]; tauto
  have h1 := hspread a b u x y hab hau hax hay hbu hbx hby hux huy hxy
  have h2 := hspread a b x y u hab hax hay hau hbx hby hbu hxy hux.symm huy.symm
  have h3 := hspread a b y u x hab hay hau hax hby hbu hbx huy.symm hxy.symm hux
  rw [hS1] at h2
  rw [hS2] at h3
  have hmul : ((T a b u x / T a b u y) * ∏ k ∈ S, (c a b u x k / c a b u y k)) *
      ((T a b x y / T a b x u) * ∏ k ∈ S, (c a b x y k / c a b x u k)) *
      ((T a b y u / T a b y x) * ∏ k ∈ S, (c a b y u k / c a b y x k)) = 1 := by
    rw [h1, h2, h3]; ring
  have hprod_cancel :
      (∏ k ∈ S, (c a b u x k / c a b u y k)) *
      (∏ k ∈ S, (c a b x y k / c a b x u k)) *
      (∏ k ∈ S, (c a b y u k / c a b y x k)) = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro k hk
    have hka : k ≠ a := by simp [S] at hk; exact hk.2.2.2.2
    have hkb : k ≠ b := by simp [S] at hk; exact hk.2.2.2.1
    have hku : k ≠ u := by simp [S] at hk; exact hk.2.2.1
    have hkx : k ≠ x := by simp [S] at hk; exact hk.2.1
    have hky : k ≠ y := by simp [S] at hk; exact hk.1
    have h1' : c a b u x k = c a b x u k := (hc_symm a b u x k).1
    have h2' : c a b u y k = c a b y u k := (hc_symm a b u y k).1
    have h3' : c a b x y k = c a b y x k := (hc_symm a b x y k).1
    have hne1 := hc_ne a b x u k hab hax hau hka.symm hbx hbu hkb.symm hux.symm hkx.symm hku.symm
    have hne2 := hc_ne a b y u k hab hay hau hka.symm hby hbu hkb.symm huy.symm hky.symm hku.symm
    have hne3 := hc_ne a b y x k hab hay hax hka.symm hby hbx hkb.symm hxy.symm hky.symm hkx.symm
    rw [h1', h2', h3']
    field_simp
  have hT_prod : (T a b u x / T a b u y) * (T a b x y / T a b x u) * (T a b y u / T a b y x) = 1 := by
    have : ((T a b u x / T a b u y) * (T a b x y / T a b x u) * (T a b y u / T a b y x)) *
        ((∏ k ∈ S, (c a b u x k / c a b u y k)) * (∏ k ∈ S, (c a b x y k / c a b x u k)) *
         (∏ k ∈ S, (c a b y u k / c a b y x k))) = 1 := by
      calc _ = ((T a b u x / T a b u y) * ∏ k ∈ S, (c a b u x k / c a b u y k)) *
            ((T a b x y / T a b x u) * ∏ k ∈ S, (c a b x y k / c a b x u k)) *
            ((T a b y u / T a b y x) * ∏ k ∈ S, (c a b y u k / c a b y x k)) := by ring
        _ = 1 := hmul
    rw [hprod_cancel, mul_one] at this
    exact this
  have hne1 := hT_ne a b u y hab hau hay hbu hby huy
  have hne2 := hT_ne a b x u hab hax hau hbx hbu hux.symm
  have hne3 := hT_ne a b y x hab hay hax hby hbx hxy.symm
  field_simp at hT_prod
  linear_combination hT_prod

omit [Fintype F] in
theorem additive_segre_symmetric_d6
    {ι : Type*}
    (T : ι → ι → ι → ι → F)
    (hT_ne : ∀ a b u x, a ≠ b → a ≠ u → a ≠ x → b ≠ u → b ≠ x → u ≠ x → T a b u x ≠ 0)
    (hcocycle : ∀ a b u x y,
      a ≠ b → a ≠ u → a ≠ x → a ≠ y → b ≠ u → b ≠ x → b ≠ y → u ≠ x → u ≠ y → x ≠ y →
      T a b u x * T a b x y * T a b y u = T a b u y * T a b y x * T a b x u)
    (a b c₀ : ι) (hab : a ≠ b) (hac₀ : a ≠ c₀) (hbc₀ : b ≠ c₀) :
    let T' : ι → ι → F := fun u x =>
      if u = c₀ then T a b c₀ x else (T a b c₀ u / T a b u c₀) * T a b u x
    ∀ u x : ι, u ≠ a → u ≠ b → x ≠ a → x ≠ b → u ≠ x → T' u x = T' x u := by
  intro T' u x hua hub hxa hxb hux
  by_cases huc₀ : u = c₀
  · subst huc₀
    have hxc₀ : x ≠ u := hux.symm
    simp only [T', ↓reduceIte, hxc₀]
    have hne := hT_ne a b x u hab hxa.symm hac₀ hxb.symm hbc₀ hxc₀
    field_simp
  · by_cases hxc₀ : x = c₀
    · subst hxc₀
      simp only [T', ↓reduceIte, huc₀]
      have hne := hT_ne a b u x hab hua.symm hac₀ hub.symm hbc₀ hux
      field_simp
    · simp only [T', huc₀, hxc₀, ↓reduceIte]
      have hcoc := hcocycle a b c₀ u x hab hac₀ hua.symm hxa.symm hbc₀ hub.symm hxb.symm
        (Ne.symm huc₀) (Ne.symm hxc₀) hux
      have hne1 := hT_ne a b u c₀ hab hua.symm hac₀ hub.symm hbc₀ huc₀
      have hne2 := hT_ne a b x c₀ hab hxa.symm hac₀ hxb.symm hbc₀ hxc₀
      field_simp
      linear_combination hcoc

/-! ### Part (b) End-to-End: Wiring `d5_unique_tangent`, `d6_unique_tangent_pair`, and `coord_free_spread_prod` -/

/-- Concatenate `4` column blocks of size `(4 * ℓ) × ℓ` into a `(4 * ℓ) × (4 * ℓ)` matrix. -/
def concat4Cols {F : Type*} {ℓ : ℕ}
    (B₀ B₁ B₂ B₃ : Matrix (Fin (4 * ℓ)) (Fin ℓ) F) : Matrix (Fin (4 * ℓ)) (Fin (4 * ℓ)) F :=
  Matrix.of fun r c =>
    if h0 : c.1 < ℓ then B₀ r ⟨c.1, h0⟩
    else if h1 : c.1 < 2 * ℓ then B₁ r ⟨c.1 - ℓ, by omega⟩
    else if h2 : c.1 < 3 * ℓ then B₂ r ⟨c.1 - 2 * ℓ, by omega⟩
    else B₃ r ⟨c.1 - 3 * ℓ, by omega⟩

/-- Concatenate `5` column blocks of size `(5 * ℓ) × ℓ` into a `(5 * ℓ) × (5 * ℓ)` matrix. -/
def concat5Cols {F : Type*} {ℓ : ℕ}
    (B₀ B₁ B₂ B₃ B₄ : Matrix (Fin (5 * ℓ)) (Fin ℓ) F) : Matrix (Fin (5 * ℓ)) (Fin (5 * ℓ)) F :=
  Matrix.of fun r c =>
    if h0 : c.1 < ℓ then B₀ r ⟨c.1, h0⟩
    else if h1 : c.1 < 2 * ℓ then B₁ r ⟨c.1 - ℓ, by omega⟩
    else if h2 : c.1 < 3 * ℓ then B₂ r ⟨c.1 - 2 * ℓ, by omega⟩
    else if h3 : c.1 < 4 * ℓ then B₃ r ⟨c.1 - 3 * ℓ, by omega⟩
    else B₄ r ⟨c.1 - 4 * ℓ, by omega⟩

/-- Column space of an `N × ℓ` matrix as a submodule of `Fin N → F`. -/
def colSpace {F : Type*} [Field F] {N ℓ : ℕ} (B : Matrix (Fin N) (Fin ℓ) F) :
    Submodule F (Fin N → F) :=
  Submodule.span F (Set.range fun j : Fin ℓ => fun r : Fin N => B r j)

omit [Fintype F] in
private lemma mul_concat4Cols {ℓ : ℕ} (M : Matrix (Fin (4 * ℓ)) (Fin (4 * ℓ)) F)
    (B₀ B₁ B₂ B₃ : Matrix (Fin (4 * ℓ)) (Fin ℓ) F) :
    M * concat4Cols B₀ B₁ B₂ B₃ = concat4Cols (M * B₀) (M * B₁) (M * B₂) (M * B₃) := by
  ext r c
  simp only [Matrix.mul_apply, concat4Cols, Matrix.of_apply]
  split_ifs <;> rfl

omit [Fintype F] in
private lemma mul_concat5Cols {ℓ : ℕ} (M : Matrix (Fin (5 * ℓ)) (Fin (5 * ℓ)) F)
    (B₀ B₁ B₂ B₃ B₄ : Matrix (Fin (5 * ℓ)) (Fin ℓ) F) :
    M * concat5Cols B₀ B₁ B₂ B₃ B₄ = concat5Cols (M * B₀) (M * B₁) (M * B₂) (M * B₃) (M * B₄) := by
  ext r c
  simp only [Matrix.mul_apply, concat5Cols, Matrix.of_apply]
  split_ifs <;> rfl

omit [Fintype F] in
private lemma nat_div_mod_of_between {x ℓ k : ℕ} (hℓ : 0 < ℓ) (hlo : k * ℓ ≤ x)
    (hhi : x < (k + 1) * ℓ) : x / ℓ = k ∧ x % ℓ = x - k * ℓ := by
  have hx : x = ℓ * k + (x - k * ℓ) := by rw [mul_comm]; omega
  have hr : x - k * ℓ < ℓ := by nlinarith
  constructor
  · conv_lhs => rw [hx]
    rw [Nat.mul_add_div hℓ, Nat.div_eq_of_lt hr, add_zero]
  · conv_lhs => rw [hx]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma lt_mul_comm {a b x : ℕ} (h : x < a * b) : x < b * a := by
  rw [mul_comm]; exact h

omit [Fintype F] in
/-- Permuting `r` blocks of even width `2 * m₀` preserves `det` (sign `(-1)^(2*m₀)^2 = 1`). -/
private lemma det_perm_even_blocks {r m₀ : ℕ} (hr : 1 ≤ r) (π : Equiv.Perm (Fin r))
    (A : Matrix (Fin (r * (2 * m₀))) (Fin (r * (2 * m₀))) F) :
    let ℓ := 2 * m₀
    let σ : Equiv.Perm (Fin (r * ℓ)) :=
      { toFun := fun i => ⟨ℓ * (π ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).1 + i.1 % ℓ, by
          have hℓ : 0 < ℓ := by
            by_cases hm : m₀ = 0
            · exfalso; have := i.2; simp [ℓ, hm] at this
            · omega
          have h1 := (π ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).2
          have h2 : i.1 % ℓ < ℓ := Nat.mod_lt _ hℓ
          nlinarith⟩
        invFun := fun i => ⟨ℓ * (π.symm ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).1 + i.1 % ℓ, by
          have hℓ : 0 < ℓ := by
            by_cases hm : m₀ = 0
            · exfalso; have := i.2; simp [ℓ, hm] at this
            · omega
          have h1 := (π.symm ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).2
          have h2 : i.1 % ℓ < ℓ := Nat.mod_lt _ hℓ
          nlinarith⟩
        left_inv := fun i => by
          by_cases hm : m₀ = 0
          · exfalso; have := i.2; simp [ℓ, hm] at this
          · have hℓ : 0 < ℓ := by omega
            ext; dsimp only
            have hdiv : (ℓ * (π ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).1 + i.1 % ℓ) / ℓ =
                (π ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).1 := by
              rw [Nat.mul_add_div hℓ, Nat.div_eq_of_lt (Nat.mod_lt _ hℓ), add_zero]
            have hmod : (ℓ * (π ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).1 + i.1 % ℓ) % ℓ = i.1 % ℓ := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hℓ)]
            have hfin : (⟨(ℓ * (π ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).1 + i.1 % ℓ) / ℓ,
                Nat.div_lt_of_lt_mul (lt_mul_comm (by have := (π ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).2; have := Nat.mod_lt i.1 hℓ; nlinarith))⟩ : Fin r) =
                π ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩ :=
              Fin.ext hdiv
            have hπ : π.symm ⟨(ℓ * (π ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).1 + i.1 % ℓ) / ℓ,
                Nat.div_lt_of_lt_mul (lt_mul_comm (by have := (π ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).2; have := Nat.mod_lt i.1 hℓ; nlinarith))⟩ =
                ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩ := by
              rw [hfin, π.symm_apply_apply]
            have hπv : (π.symm ⟨(ℓ * (π ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).1 + i.1 % ℓ) / ℓ, _⟩).1 = i.1 / ℓ :=
              congr_arg Fin.val hπ
            rw [hπv, hmod]
            exact Nat.div_add_mod i.1 ℓ
        right_inv := fun i => by
          by_cases hm : m₀ = 0
          · exfalso; have := i.2; simp [ℓ, hm] at this
          · have hℓ : 0 < ℓ := by omega
            ext; dsimp only
            have hdiv : (ℓ * (π.symm ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).1 + i.1 % ℓ) / ℓ =
                (π.symm ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).1 := by
              rw [Nat.mul_add_div hℓ, Nat.div_eq_of_lt (Nat.mod_lt _ hℓ), add_zero]
            have hmod : (ℓ * (π.symm ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).1 + i.1 % ℓ) % ℓ = i.1 % ℓ := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hℓ)]
            have hfin : (⟨(ℓ * (π.symm ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).1 + i.1 % ℓ) / ℓ,
                Nat.div_lt_of_lt_mul (lt_mul_comm (by have := (π.symm ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).2; have := Nat.mod_lt i.1 hℓ; nlinarith))⟩ : Fin r) =
                π.symm ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩ :=
              Fin.ext hdiv
            have hπ : π ⟨(ℓ * (π.symm ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).1 + i.1 % ℓ) / ℓ,
                Nat.div_lt_of_lt_mul (lt_mul_comm (by have := (π.symm ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).2; have := Nat.mod_lt i.1 hℓ; nlinarith))⟩ =
                ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩ := by
              rw [hfin, π.apply_symm_apply]
            have hπv : (π ⟨(ℓ * (π.symm ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩).1 + i.1 % ℓ) / ℓ, _⟩).1 = i.1 / ℓ :=
              congr_arg Fin.val hπ
            rw [hπv, hmod]
            exact Nat.div_add_mod i.1 ℓ }
    (A.submatrix id σ).det = A.det := by
  intro ℓ σ
  have hsign : Equiv.Perm.sign σ = 1 := by
    by_cases hm : m₀ = 0
    · have hσ : σ = 1 := by ext i; exfalso; have := i.2; simp [ℓ, hm] at this
      rw [hσ, map_one]
    · have hℓ : 0 < ℓ := by omega
      let e : Fin (r * ℓ) ≃ Fin r × Fin ℓ :=
        { toFun := fun i => (⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (lt_mul_comm i.2)⟩,
            ⟨i.1 % ℓ, Nat.mod_lt _ hℓ⟩)
          invFun := fun p => ⟨ℓ * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; nlinarith⟩
          left_inv := fun i => by ext; dsimp; exact Nat.div_add_mod i.1 ℓ
          right_inv := fun p => by
            ext <;> dsimp
            · rw [Nat.mul_add_div hℓ, Nat.div_eq_of_lt p.2.2, add_zero]
            · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2] }
      have hconj : σ = (Equiv.permCongr e.symm) (Equiv.prodCongr π (Equiv.refl (Fin ℓ))) := by
        ext i; simp [σ, e, Equiv.permCongr_apply, Equiv.prodCongr_apply]
      rw [hconj, Equiv.Perm.sign_permCongr]
      let e2 : Fin ℓ ≃ Fin m₀ × Fin 2 :=
        { toFun := fun j => (⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩)
          invFun := fun p => ⟨2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
          left_inv := fun j => by ext; dsimp; omega
          right_inv := fun p => by ext <;> dsimp <;> omega }
      let e3 : Fin r × Fin ℓ ≃ (Fin r × Fin m₀) × Fin 2 :=
        (Equiv.prodCongr (Equiv.refl _) e2).trans (Equiv.prodAssoc _ _ _).symm
      let π' : Equiv.Perm (Fin r × Fin m₀) := Equiv.prodCongr π (Equiv.refl (Fin m₀))
      have hconj2 : Equiv.prodCongr π (Equiv.refl (Fin ℓ)) =
          Equiv.permCongr e3.symm (Equiv.prodCongr π' (Equiv.refl (Fin 2))) := by
        ext ⟨a, b⟩
        · simp [e3, e2, π', Equiv.permCongr_apply, Equiv.prodCongr_apply]
        · simp [e3, e2, π', Equiv.permCongr_apply, Equiv.prodCongr_apply]; omega
      rw [hconj2, Equiv.Perm.sign_permCongr]
      let copy0 : Equiv.Perm ((Fin r × Fin m₀) × Fin 2) :=
        { toFun := fun p => if p.2 = 0 then (π' p.1, 0) else p
          invFun := fun p => if p.2 = 0 then (π'.symm p.1, 0) else p
          left_inv := fun ⟨a, b⟩ => by fin_cases b <;> simp
          right_inv := fun ⟨a, b⟩ => by fin_cases b <;> simp }
      let copy1 : Equiv.Perm ((Fin r × Fin m₀) × Fin 2) :=
        { toFun := fun p => if p.2 = 1 then (π' p.1, 1) else p
          invFun := fun p => if p.2 = 1 then (π'.symm p.1, 1) else p
          left_inv := fun ⟨a, b⟩ => by fin_cases b <;> simp
          right_inv := fun ⟨a, b⟩ => by fin_cases b <;> simp }
      have hprod : Equiv.prodCongr π' (Equiv.refl (Fin 2)) = copy0 * copy1 := by
        ext ⟨a, b⟩ <;> fin_cases b <;> simp [copy0, copy1]
      let swapBit : Equiv.Perm ((Fin r × Fin m₀) × Fin 2) :=
        Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1)
      have hconj01 : copy1 = Equiv.permCongr swapBit copy0 := by
        ext ⟨a, b⟩ <;> fin_cases b <;> simp [copy0, copy1, swapBit]
      rw [hprod, map_mul, hconj01, Equiv.Perm.sign_permCongr, Int.units_mul_self]
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, hsign]
  simp

omit [Fintype F] in
private lemma det_concat4Cols_swap12 {m₀ : ℕ}
    (B₀ B₁ B₂ B₃ : Matrix (Fin (4 * (2 * m₀))) (Fin (2 * m₀)) F) :
    (concat4Cols B₀ B₂ B₁ B₃).det = (concat4Cols B₀ B₁ B₂ B₃).det := by
  have h := det_perm_even_blocks (F := F) (r := 4) (m₀ := m₀) (by omega) (Equiv.swap 1 2)
    (concat4Cols B₀ B₁ B₂ B₃)
  dsimp only at h
  rw [← h]; congr 1
  ext r c
  simp only [Matrix.submatrix_apply, id_eq, concat4Cols, Matrix.of_apply, Equiv.coe_fn_mk]
  by_cases hm : m₀ = 0
  · exfalso; have := c.2; simp [hm] at this
  · have hℓ : 0 < 2 * m₀ := by omega
    by_cases h0 : c.1 < 2 * m₀
    · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 0) (by omega) (by linarith)
      have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 4) = 0 := Fin.ext hd
      have hsw : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
      simp only [h0, ↓reduceDIte, hf, hsw, hm', Fin.val_zero, mul_zero, zero_mul, zero_add, Nat.sub_zero]
    · by_cases h1 : c.1 < 2 * (2 * m₀)
      · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 1) (by nlinarith) (by nlinarith)
        have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 4) = 1 := Fin.ext hd
        simp only [h0, h1, ↓reduceDIte, hf, Equiv.swap_apply_left, hm', Fin.val_two, one_mul,
          show ¬(2 * m₀ * 2 + (c.1 - 2 * m₀) < 2 * m₀) by omega,
          show ¬(2 * m₀ * 2 + (c.1 - 2 * m₀) < 2 * (2 * m₀)) by omega,
          show 2 * m₀ * 2 + (c.1 - 2 * m₀) < 3 * (2 * m₀) by omega]
        try exact congr_arg (B₂ r) (Fin.ext (by dsimp; omega))
      · by_cases h2 : c.1 < 3 * (2 * m₀)
        · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 2) (by nlinarith) (by nlinarith)
          have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 4) = 2 := Fin.ext hd
          simp only [h0, h1, h2, ↓reduceDIte, hf, Equiv.swap_apply_right, hm', Fin.val_one, mul_one,
            show ¬(2 * m₀ + (c.1 - 2 * (2 * m₀)) < 2 * m₀) by omega,
            show 2 * m₀ + (c.1 - 2 * (2 * m₀)) < 2 * (2 * m₀) by omega]
          try exact congr_arg (B₁ r) (Fin.ext (by dsimp; omega))
        · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 3) (by nlinarith) (by have := c.2; nlinarith)
          have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 4) = 3 := Fin.ext hd
          have hsw : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
          have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
          simp only [h0, h1, h2, ↓reduceDIte, hf, hsw, hm', h3,
            show ¬(2 * m₀ * 3 + (c.1 - 3 * (2 * m₀)) < 2 * m₀) by omega,
            show ¬(2 * m₀ * 3 + (c.1 - 3 * (2 * m₀)) < 2 * (2 * m₀)) by omega,
            show ¬(2 * m₀ * 3 + (c.1 - 3 * (2 * m₀)) < 3 * (2 * m₀)) by omega]
          try exact congr_arg (B₃ r) (Fin.ext (by dsimp; omega))

omit [Fintype F] in
private lemma det_concat4Cols_swap23 {m₀ : ℕ}
    (B₀ B₁ B₂ B₃ : Matrix (Fin (4 * (2 * m₀))) (Fin (2 * m₀)) F) :
    (concat4Cols B₀ B₁ B₃ B₂).det = (concat4Cols B₀ B₁ B₂ B₃).det := by
  have h := det_perm_even_blocks (F := F) (r := 4) (m₀ := m₀) (by omega) (Equiv.swap 2 3)
    (concat4Cols B₀ B₁ B₂ B₃)
  dsimp only at h
  rw [← h]; congr 1
  ext r c
  simp only [Matrix.submatrix_apply, id_eq, concat4Cols, Matrix.of_apply, Equiv.coe_fn_mk]
  by_cases hm : m₀ = 0
  · exfalso; have := c.2; simp [hm] at this
  · have hℓ : 0 < 2 * m₀ := by omega
    by_cases h0 : c.1 < 2 * m₀
    · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 0) (by omega) (by linarith)
      have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 4) = 0 := Fin.ext hd
      have hsw : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
      simp only [h0, ↓reduceDIte, hf, hsw, hm', Fin.val_zero, mul_zero, zero_mul, zero_add, Nat.sub_zero]
    · by_cases h1 : c.1 < 2 * (2 * m₀)
      · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 1) (by nlinarith) (by nlinarith)
        have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 4) = 1 := Fin.ext hd
        have hsw : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
        simp only [h0, h1, ↓reduceDIte, hf, hsw, hm', Fin.val_one, mul_one, one_mul,
          show ¬(2 * m₀ + (c.1 - 2 * m₀) < 2 * m₀) by omega,
          show 2 * m₀ + (c.1 - 2 * m₀) < 2 * (2 * m₀) by omega]
        try exact congr_arg (B₁ r) (Fin.ext (by dsimp; omega))
      · by_cases h2 : c.1 < 3 * (2 * m₀)
        · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 2) (by nlinarith) (by nlinarith)
          have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 4) = 2 := Fin.ext hd
          have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
          simp only [h0, h1, h2, ↓reduceDIte, hf, Equiv.swap_apply_left, hm', h3,
            show ¬(2 * m₀ * 3 + (c.1 - 2 * (2 * m₀)) < 2 * m₀) by omega,
            show ¬(2 * m₀ * 3 + (c.1 - 2 * (2 * m₀)) < 2 * (2 * m₀)) by omega,
            show ¬(2 * m₀ * 3 + (c.1 - 2 * (2 * m₀)) < 3 * (2 * m₀)) by omega]
          try exact congr_arg (B₃ r) (Fin.ext (by dsimp; omega))
        · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 3) (by nlinarith) (by have := c.2; nlinarith)
          have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 4) = 3 := Fin.ext hd
          simp only [h0, h1, h2, ↓reduceDIte, hf, Equiv.swap_apply_right, hm', Fin.val_two,
            show ¬(2 * m₀ * 2 + (c.1 - 3 * (2 * m₀)) < 2 * m₀) by omega,
            show ¬(2 * m₀ * 2 + (c.1 - 3 * (2 * m₀)) < 2 * (2 * m₀)) by omega,
            show 2 * m₀ * 2 + (c.1 - 3 * (2 * m₀)) < 3 * (2 * m₀) by omega]
          try exact congr_arg (B₂ r) (Fin.ext (by dsimp; omega))

omit [Fintype F] in
/-- Block upper-triangular determinant for `concat4Cols` when the first 2 blocks are `[I_{2ℓ}; 0]`. -/
private lemma det_concat4Cols_left_id {ℓ : ℕ}
    (U₁ U₂ L₁ L₂ : Matrix (Fin (2 * ℓ)) (Fin ℓ) F) :
    let I0 : Matrix (Fin (4 * ℓ)) (Fin ℓ) F := Matrix.of fun r c => if r.1 = c.1 then 1 else 0
    let I1 : Matrix (Fin (4 * ℓ)) (Fin ℓ) F := Matrix.of fun r c => if r.1 = c.1 + ℓ then 1 else 0
    let B2 : Matrix (Fin (4 * ℓ)) (Fin ℓ) F := Matrix.of fun r c =>
      if h : r.1 < 2 * ℓ then U₁ ⟨r.1, h⟩ c else L₁ ⟨r.1 - 2 * ℓ, by omega⟩ c
    let B3 : Matrix (Fin (4 * ℓ)) (Fin ℓ) F := Matrix.of fun r c =>
      if h : r.1 < 2 * ℓ then U₂ ⟨r.1, h⟩ c else L₂ ⟨r.1 - 2 * ℓ, by omega⟩ c
    (concat4Cols I0 I1 B2 B3).det = (concatCols L₁ L₂).det := by
  intro I0 I1 B2 B3
  let e : Fin (4 * ℓ) ≃ Fin (2 * ℓ) ⊕ Fin (2 * ℓ) :=
    { toFun := fun i => if h : i.1 < 2 * ℓ then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 2 * ℓ, by omega⟩
      invFun := fun s => match s with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr i => ⟨i.1 + 2 * ℓ, by omega⟩
      left_inv := fun i => by by_cases h : i.1 < 2 * ℓ <;> simp [h] <;> ext <;> dsimp <;> omega
      right_inv := fun s => by
        rcases s with i | i
        · simp [i.2]
        · simp [show ¬(i.1 + 2 * ℓ < 2 * ℓ) by omega] }
  rw [← Matrix.det_reindex_self e (concat4Cols I0 I1 B2 B3)]
  have hblk : Matrix.reindex e e (concat4Cols I0 I1 B2 B3) =
      Matrix.fromBlocks (1 : Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) F) (concatCols U₁ U₂) 0 (concatCols L₁ L₂) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.one_apply, e, Equiv.coe_fn_symm_mk, concat4Cols, I0, I1, Matrix.of_apply]
      by_cases hj : j.1 < ℓ
      · simp [hj, Fin.ext_iff]
      · have hj2 : j.1 < 2 * ℓ := j.2
        simp only [hj, hj2, ↓reduceDIte, Fin.ext_iff]
        have hiff : i.1 = j.1 - ℓ + ℓ ↔ i.1 = j.1 := by omega
        simp [hiff]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
        e, Equiv.coe_fn_symm_mk, concat4Cols, concatCols, B2, B3, Matrix.of_apply]
      have h1 : ¬(j.1 + 2 * ℓ < ℓ) := by omega
      have h2 : ¬(j.1 + 2 * ℓ < 2 * ℓ) := by omega
      by_cases hj : j.1 < ℓ
      · have h3 : j.1 + 2 * ℓ < 3 * ℓ := by omega
        simp only [h1, h2, h3, hj, i.2, ↓reduceDIte]; congr 1; ext; dsimp; omega
      · have h3 : ¬(j.1 + 2 * ℓ < 3 * ℓ) := by omega
        simp only [h1, h2, h3, hj, i.2, ↓reduceDIte]; congr 1; ext; dsimp; omega
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, e, Equiv.coe_fn_symm_mk, concat4Cols, I0, I1, Matrix.of_apply]
      by_cases hj : j.1 < ℓ
      · simp [hj, show ¬(i.1 + 2 * ℓ = j.1) by omega]
      · have hj2 : j.1 < 2 * ℓ := j.2
        simp [hj, hj2, show ¬(i.1 + 2 * ℓ = j.1 - ℓ + ℓ) by omega]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
        e, Equiv.coe_fn_symm_mk, concat4Cols, concatCols, B2, B3, Matrix.of_apply]
      have h1 : ¬(j.1 + 2 * ℓ < ℓ) := by omega
      have h2 : ¬(j.1 + 2 * ℓ < 2 * ℓ) := by omega
      have hi : ¬(i.1 + 2 * ℓ < 2 * ℓ) := by omega
      by_cases hj : j.1 < ℓ
      · have h3 : j.1 + 2 * ℓ < 3 * ℓ := by omega
        simp only [h1, h2, h3, hj, hi, ↓reduceDIte]; congr 1 <;> ext <;> dsimp <;> omega
      · have h3 : ¬(j.1 + 2 * ℓ < 3 * ℓ) := by omega
        simp only [h1, h2, h3, hj, hi, ↓reduceDIte]; congr 1 <;> ext <;> dsimp <;> omega
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

omit [Fintype F] in
private lemma colSpace_disj_of_det_concatCols {ℓ : ℕ}
    (A₁ A₂ : Matrix (Fin (2 * ℓ)) (Fin ℓ) F) (hdet : (concatCols A₁ A₂).det ≠ 0) :
    Module.finrank F (colSpace A₁) = ℓ ∧ colSpace A₁ ⊓ colSpace A₂ = ⊥ := by
  have hli : LinearIndependent F (fun j : Fin (2 * ℓ) => fun r => concatCols A₁ A₂ r j) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A := (concatCols A₁ A₂)ᵀ) (by rw [Matrix.det_transpose]; exact hdet)
  let e2 : Fin ℓ ⊕ Fin ℓ ≃ Fin (2 * ℓ) :=
    { toFun := fun s => match s with | Sum.inl j => ⟨j.1, by omega⟩ | Sum.inr j => ⟨j.1 + ℓ, by omega⟩
      invFun := fun k => if h : k.1 < ℓ then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - ℓ, by omega⟩
      left_inv := fun s => by rcases s with j | j; simp [j.2]; simp [show ¬(j.1 + ℓ < ℓ) by omega]
      right_inv := fun k => by by_cases h : k.1 < ℓ <;> simp [h] <;> ext <;> dsimp <;> omega }
  have hli1 : LinearIndependent F (fun j : Fin ℓ => fun r => A₁ r j) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg j
    let g2 : Fin (2 * ℓ) → F := fun k => if h : k.1 < ℓ then g ⟨k.1, h⟩ else 0
    have hg2 : ∑ k : Fin (2 * ℓ), g2 k • (fun r => concatCols A₁ A₂ r k) = 0 := by
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      rw [← Equiv.sum_comp e2, Fintype.sum_sum_type]
      have h1 : ∑ k : Fin ℓ, g2 (e2 (Sum.inl k)) * concatCols A₁ A₂ r (e2 (Sum.inl k)) = ∑ k : Fin ℓ, g k * A₁ r k :=
        Finset.sum_congr rfl fun k _ => by simp [e2, g2, concatCols, k.2]
      have h2 : ∑ k : Fin ℓ, g2 (e2 (Sum.inr k)) * concatCols A₁ A₂ r (e2 (Sum.inr k)) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [e2, g2, show ¬(k.1 + ℓ < ℓ) by omega]
      rw [h1, h2, add_zero]
      simpa [Finset.sum_apply] using congr_fun hg r
    simpa [g2, j.2] using hli g2 hg2 ⟨j.1, by omega⟩
  have hdim1 : Module.finrank F (colSpace A₁) = ℓ := by
    rw [colSpace, finrank_span_eq_card hli1, Fintype.card_fin]
  have hdisj : colSpace A₁ ⊓ colSpace A₂ = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
    have hv1' : v ∈ Submodule.span F (Set.range fun j : Fin ℓ => fun r => A₁ r j) := hv1
    have hv2' : v ∈ Submodule.span F (Set.range fun j : Fin ℓ => fun r => A₂ r j) := hv2
    rw [Submodule.mem_span_range_iff_exists_fun] at hv1' hv2'
    obtain ⟨c1, hc1⟩ := hv1'; obtain ⟨c2, hc2⟩ := hv2'
    rw [Fintype.linearIndependent_iff] at hli
    let g2 : Fin (2 * ℓ) → F := fun k => if h : k.1 < ℓ then c1 ⟨k.1, h⟩ else -c2 ⟨k.1 - ℓ, by omega⟩
    have hg2 : ∑ k : Fin (2 * ℓ), g2 k • (fun r => concatCols A₁ A₂ r k) = 0 := by
      ext r; simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      rw [← Equiv.sum_comp e2, Fintype.sum_sum_type]
      have hL1 : ∑ j : Fin ℓ, g2 (e2 (Sum.inl j)) * concatCols A₁ A₂ r (e2 (Sum.inl j)) = v r := by
        have := congr_fun hc1 r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [← this]; refine Finset.sum_congr rfl fun j _ => by simp [e2, g2, concatCols, j.2]
      have hL2 : ∑ j : Fin ℓ, g2 (e2 (Sum.inr j)) * concatCols A₁ A₂ r (e2 (Sum.inr j)) = -v r := by
        have := congr_fun hc2 r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [← this, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        have hj : ¬(j.1 + ℓ < ℓ) := by omega
        have hsub : (⟨j.1 + ℓ - ℓ, by have := j.2; omega⟩ : Fin ℓ) = j := Fin.ext (by dsimp; omega)
        simp only [e2, g2, concatCols, Equiv.coe_fn_mk, hj, ↓reduceDIte, Matrix.of_apply, neg_mul, hsub]
      rw [hL1, hL2, add_neg_cancel]
    have hc10 : ∀ j : Fin ℓ, c1 j = 0 := fun j => by
      have hj : j.1 < 2 * ℓ := by have := j.2; omega
      simpa [g2, j.2] using hli g2 hg2 ⟨j.1, hj⟩
    rw [Submodule.mem_bot, ← hc1]; exact Finset.sum_eq_zero fun j _ => by rw [hc10 j, zero_smul]
  exact ⟨hdim1, hdisj⟩

omit [Fintype F] in
private lemma colSpace_li_of_finrank {N ℓ : ℕ} (A : Matrix (Fin N) (Fin ℓ) F)
    (hd : Module.finrank F (colSpace A) = ℓ) :
    LinearIndependent F (fun c : Fin ℓ => fun r => A r c) := by
  let f : (Fin ℓ → F) →ₗ[F] colSpace A :=
    { toFun := fun g => ⟨∑ c : Fin ℓ, g c • (fun r => A r c),
        Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)⟩
      map_add' := fun g₁ g₂ => by ext r; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a g => by ext r; simp [Finset.smul_sum, smul_smul] }
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    have hv' : v ∈ Submodule.span F (Set.range fun c : Fin ℓ => fun r => A r c) := hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv'
    obtain ⟨g, hg⟩ := hv'
    exact ⟨g, Subtype.ext hg⟩
  have hfin : Module.finrank F (Fin ℓ → F) = Module.finrank F (colSpace A) := by
    rw [Module.finrank_fin_fun, hd]
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hf0 : f g = f 0 := by ext r; simp [f, congr_fun hg r]
  exact fun c => congr_fun (hinj hf0) c

omit [Fintype F] in
private lemma det_concatCols_of_colSpace_disj {ℓ : ℕ}
    (A₁ A₂ : Matrix (Fin (2 * ℓ)) (Fin ℓ) F)
    (hd1 : Module.finrank F (colSpace A₁) = ℓ) (hd2 : Module.finrank F (colSpace A₂) = ℓ)
    (hdisj : colSpace A₁ ⊓ colSpace A₂ = ⊥) : (concatCols A₁ A₂).det ≠ 0 := by
  have hli1 : LinearIndependent F (fun c : Fin ℓ => fun r => A₁ r c) := colSpace_li_of_finrank A₁ hd1
  have hli2 : LinearIndependent F (fun c : Fin ℓ => fun r => A₂ r c) := colSpace_li_of_finrank A₂ hd2
  let e2 : Fin ℓ ⊕ Fin ℓ ≃ Fin (2 * ℓ) :=
    { toFun := fun s => match s with | Sum.inl j => ⟨j.1, by omega⟩ | Sum.inr j => ⟨j.1 + ℓ, by omega⟩
      invFun := fun k => if h : k.1 < ℓ then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - ℓ, by omega⟩
      left_inv := fun s => by rcases s with j | j; simp [j.2]; simp [show ¬(j.1 + ℓ < ℓ) by omega]
      right_inv := fun k => by by_cases h : k.1 < ℓ <;> simp [h] <;> ext <;> dsimp <;> omega }
  have hli : LinearIndependent F (fun k : Fin (2 * ℓ) => fun r => concatCols A₁ A₂ r k) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum_eq : (∑ j : Fin ℓ, g ⟨j.1, by have := j.2; omega⟩ • (fun r => A₁ r j)) +
        (∑ j : Fin ℓ, g ⟨j.1 + ℓ, by have := j.2; omega⟩ • (fun r => A₂ r j)) = 0 := by
      ext r; have hr := congr_fun hg r
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hr ⊢
      rw [← Equiv.sum_comp e2, Fintype.sum_sum_type] at hr; rw [← hr]; congr 1
      · refine Finset.sum_congr rfl fun j _ => by simp [e2, concatCols, j.2]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : (⟨j.1 + ℓ - ℓ, by have := j.2; omega⟩ : Fin ℓ) = j := Fin.ext (by dsimp; omega)
        simp only [e2, concatCols, Equiv.coe_fn_mk, show ¬(j.1 + ℓ < ℓ) by omega, ↓reduceDIte, Matrix.of_apply, hsub]
    have hneg := eq_neg_of_add_eq_zero_left hsum_eq
    have hm1 : (∑ j : Fin ℓ, g ⟨j.1, by have := j.2; omega⟩ • (fun r => A₁ r j)) ∈ colSpace A₁ :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hm2 : (∑ j : Fin ℓ, g ⟨j.1, by have := j.2; omega⟩ • (fun r => A₁ r j)) ∈ colSpace A₂ := by
      rw [hneg]; exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    have hbot1 : ∑ j : Fin ℓ, g ⟨j.1, by have := j.2; omega⟩ • (fun r => A₁ r j) = 0 := by
      have : _ ∈ colSpace A₁ ⊓ colSpace A₂ := ⟨hm1, hm2⟩; rw [hdisj, Submodule.mem_bot] at this; exact this
    have hbot2 : ∑ j : Fin ℓ, g ⟨j.1 + ℓ, by have := j.2; omega⟩ • (fun r => A₂ r j) = 0 := by
      rw [hbot1] at hneg; exact neg_eq_zero.mp hneg.symm
    rw [Fintype.linearIndependent_iff] at hli1 hli2
    intro k; by_cases hk : k.1 < ℓ
    · exact hli1 (fun j => g ⟨j.1, by have := j.2; omega⟩) hbot1 ⟨k.1, hk⟩
    · have h' := hli2 (fun j => g ⟨j.1 + ℓ, by have := j.2; omega⟩) hbot2 ⟨k.1 - ℓ, by have := k.2; omega⟩
      have hk_eq : (⟨k.1 - ℓ + ℓ, by have := k.2; omega⟩ : Fin (2 * ℓ)) = k := Fin.ext (by dsimp; omega)
      rwa [hk_eq] at h'
  rw [← Matrix.det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero

omit [Fintype F] in
private lemma colSpace_finBasis {N ℓ : ℕ} (W : Submodule F (Fin N → F))
    (hW : Module.finrank F W = ℓ) :
    colSpace (Matrix.of fun r c => ((Module.finBasisOfFinrankEq F W hW) c).1 r) = W := by
  let b := Module.finBasisOfFinrankEq F W hW
  apply le_antisymm
  · rw [colSpace, Submodule.span_le]; rintro v ⟨c, rfl⟩; exact (b c).2
  · intro v hv
    have hrepr := b.sum_repr ⟨v, hv⟩
    have hv_eq : v = ∑ c : Fin ℓ, (b.repr ⟨v, hv⟩ c) • (fun r => (b c).1 r) := by
      ext r
      have h' := congr_fun (congr_arg Subtype.val hrepr) r
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at h' ⊢
      exact h'.symm
    rw [hv_eq]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

set_option maxHeartbeats 1600000 in
/-- **Theorem 4(b) (`thm:moore`, End-to-End Block-Level Segre Lemma of Tangents at `d = 5`)**:
Given any `𝔽_{q₀}`-linear `[Q + 2, 4, Q - 1]_Q` MDS code (`Q = q₀^{2m₀}`, `m₀ ≥ 1`)
represented by `Q + 2` column blocks `B_k ∈ M_{8m₀ × 2m₀}(𝔽_{q₀})` with every 4 direct
(`det(concat4Cols B_a B_b B_x B_y) ≠ 0`), `d5_unique_tangent` + `coord_free_spread_prod`
yields for every pair `a ≠ b` a nonzero tangent pairing `η a b x ∈ Fˣ` satisfying the
multiplicative cocycle identity Eq. (15) and strictly symmetric rescaling! -/
theorem additive_mds_segre_d5 {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (B : Fin ((Fintype.card F) ^ (2 * m₀) + 2) → Matrix (Fin (4 * (2 * m₀))) (Fin (2 * m₀)) F)
    (hmds : ∀ a b x y, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y →
      (concat4Cols (B a) (B b) (B x) (B y)).det ≠ 0) :
    ∃ η : Fin ((Fintype.card F) ^ (2 * m₀) + 2) →
          Fin ((Fintype.card F) ^ (2 * m₀) + 2) →
          Fin ((Fintype.card F) ^ (2 * m₀) + 2) → F,
      (∀ a b x, a ≠ b → a ≠ x → b ≠ x → η a b x ≠ 0) ∧
      (∀ a b x y, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y →
        η a b x * η a x y * η a y b = η a b y * η a y x * η a x b) ∧
      (∀ a b₀, a ≠ b₀ →
        let η' : Fin ((Fintype.card F) ^ (2 * m₀) + 2) →
                 Fin ((Fintype.card F) ^ (2 * m₀) + 2) → F := fun b x =>
          if b = b₀ then η a b₀ x else (η a b₀ b / η a b b₀) * η a b x
        ∀ b x, b ≠ a → x ≠ a → b ≠ x → η' b x = η' x b) := by
  let ℓ := 2 * m₀
  let n := (Fintype.card F) ^ ℓ + 2
  have hℓ : 1 ≤ ℓ := by omega
  have hQ4 : 4 ≤ (Fintype.card F) ^ ℓ := by
    have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (Fintype.card F) ^ 2 := Nat.pow_le_pow_left hF2 2
      _ ≤ (Fintype.card F) ^ ℓ := Nat.pow_le_pow_right (by omega) (by omega)
  -- Helper: given a ≠ b, construct the projected complete spread and tangent pairing η_{a,b}
  have hex_η : ∀ a b : Fin n, a ≠ b →
      ∃ f : Fin n → F,
        (∀ x, x ≠ a → x ≠ b → f x ≠ 0) ∧
        (∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b → x ≠ y →
          (f x / f y) *
            ∏ k ∈ (((Finset.univ.erase a).erase b).erase x).erase y,
              ((concat4Cols (B a) (B b) (B x) (B k)).det /
               (concat4Cols (B a) (B b) (B y) (B k)).det) = 1) := by
    intro a b hab
    have hcard_ab : (Finset.univ \ ({a, b} : Finset (Fin n))).card = (Fintype.card F) ^ ℓ := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hab]; dsimp [n]; omega
    obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq (n := 2) (by omega : 2 ≤ (Finset.univ \ ({a, b} : Finset (Fin n))).card)
    obtain ⟨c0, d0, hcd, rfl⟩ := Finset.card_eq_two.mp hS2card
    have hc0 := Finset.mem_sdiff.mp (hS2sub (Finset.mem_insert_self c0 _))
    have hd0 := Finset.mem_sdiff.mp (hS2sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self d0)))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc0 hd0
    let M : Matrix (Fin (4 * ℓ)) (Fin (4 * ℓ)) F := concat4Cols (B a) (B b) (B c0) (B d0)
    have hM_det : M.det ≠ 0 :=
      hmds a b c0 d0 hab (Ne.symm hc0.2.1) (Ne.symm hd0.2.1) (Ne.symm hc0.2.2) (Ne.symm hd0.2.2) hcd
    obtain ⟨M_inv, hM_inv, hM_inv_det⟩ : ∃ M_inv : Matrix (Fin (4 * ℓ)) (Fin (4 * ℓ)) F,
        M_inv * M = 1 ∧ M_inv.det = (M.det)⁻¹ :=
      ⟨M⁻¹, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det),
        by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']⟩
    let B' : Fin n → Matrix (Fin (4 * ℓ)) (Fin ℓ) F := fun k => M_inv * B k
    have hB'a : B' a = Matrix.of fun r c => if r.1 = c.1 then (1 : F) else 0 := by
      ext r c
      have hcol := congr_fun (congr_fun hM_inv r) ⟨c.1, by omega⟩
      have h1 : (M_inv * M) r ⟨c.1, by omega⟩ = B' a r c := by
        simp only [B', Matrix.mul_apply, M, concat4Cols, Matrix.of_apply, c.2, ↓reduceDIte]
      simp [← h1, hcol, Matrix.one_apply, Fin.ext_iff]
    have hB'b : B' b = Matrix.of fun r c => if r.1 = c.1 + ℓ then (1 : F) else 0 := by
      ext r c
      have hcol := congr_fun (congr_fun hM_inv r) ⟨c.1 + ℓ, by omega⟩
      have h1 : (M_inv * M) r ⟨c.1 + ℓ, by omega⟩ = B' b r c := by
        simp only [B', Matrix.mul_apply, M, concat4Cols, Matrix.of_apply]
        refine Finset.sum_congr rfl fun t _ => ?_
        have h1' : ¬(c.1 + ℓ < ℓ) := by omega
        have h2' : c.1 + ℓ < 2 * ℓ := by omega
        have hsub : (⟨c.1 + ℓ - ℓ, by have := c.2; omega⟩ : Fin ℓ) = c := Fin.ext (by dsimp; omega)
        simp only [h1', h2', ↓reduceDIte, hsub]
      simp [← h1, hcol, Matrix.one_apply, Fin.ext_iff]
    let U : Fin n → Matrix (Fin (2 * ℓ)) (Fin ℓ) F := fun k => Matrix.of fun r c => B' k ⟨r.1, by omega⟩ c
    let L : Fin n → Matrix (Fin (2 * ℓ)) (Fin ℓ) F := fun k => Matrix.of fun r c => B' k ⟨r.1 + 2 * ℓ, by omega⟩ c
    have hB'_split : ∀ k, B' k = Matrix.of fun r c =>
        if h : r.1 < 2 * ℓ then U k ⟨r.1, h⟩ c else L k ⟨r.1 - 2 * ℓ, by omega⟩ c := by
      intro k; ext r c
      by_cases h : r.1 < 2 * ℓ
      · simp [U, h]
      · simp [L, h, show r.1 - 2 * ℓ + 2 * ℓ = r.1 by omega]
    have hdet_rel : ∀ x y : Fin n,
        (concat4Cols (B a) (B b) (B x) (B y)).det = M.det * (concatCols (L x) (L y)).det := by
      intro x y
      have h1 : (concat4Cols (B' a) (B' b) (B' x) (B' y)).det = (concatCols (L x) (L y)).det := by
        have hmat : concat4Cols (B' a) (B' b) (B' x) (B' y) =
            concat4Cols (Matrix.of fun r c => if r.1 = c.1 then (1 : F) else 0)
              (Matrix.of fun r c => if r.1 = c.1 + ℓ then (1 : F) else 0)
              (Matrix.of fun r c => if h : r.1 < 2 * ℓ then U x ⟨r.1, h⟩ c else L x ⟨r.1 - 2 * ℓ, by omega⟩ c)
              (Matrix.of fun r c => if h : r.1 < 2 * ℓ then U y ⟨r.1, h⟩ c else L y ⟨r.1 - 2 * ℓ, by omega⟩ c) := by
          rw [hB'a, hB'b, hB'_split x, hB'_split y]
        rw [hmat]
        exact det_concat4Cols_left_id (U x) (U y) (L x) (L y)
      have h2 : concat4Cols (B' a) (B' b) (B' x) (B' y) = M_inv * concat4Cols (B a) (B b) (B x) (B y) :=
        (mul_concat4Cols M_inv (B a) (B b) (B x) (B y)).symm
      rw [h2, Matrix.det_mul, hM_inv_det] at h1
      calc (concat4Cols (B a) (B b) (B x) (B y)).det
          = M.det * ((M.det)⁻¹ * (concat4Cols (B a) (B b) (B x) (B y)).det) := by
            rw [← mul_assoc M.det, mul_inv_cancel₀ hM_det, one_mul]
        _ = M.det * (concatCols (L x) (L y)).det := by rw [h1]
    let ιQ := {u : Fin n // u ≠ a ∧ u ≠ b}
    have hιQ_card : Fintype.card ιQ = (Fintype.card F) ^ ℓ := by
      rw [← hcard_ab, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun u => ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [u.2.1, u.2.2]⟩⟩
          invFun := fun u => ⟨u.1, by have := (Finset.mem_sdiff.mp u.2).2; simp at this; exact this⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hL_det_ne : ∀ u v : ιQ, u ≠ v → (concatCols (L u.1) (L v.1)).det ≠ 0 := by
      intro u v huv
      have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
      have h1 := hmds a b u.1 v.1 hab u.2.1.symm v.2.1.symm u.2.2.symm v.2.2.symm hne
      rw [hdet_rel u.1 v.1] at h1
      exact right_ne_zero_of_mul h1
    have hW_dim : ∀ u : ιQ, Module.finrank F (colSpace (L u.1)) = ℓ := by
      intro u
      have hex : ∃ v : ιQ, u ≠ v := by
        by_contra hall; push Not at hall
        have hle : Fintype.card ιQ ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => by rw [← hall x, ← hall y]
        rw [hιQ_card] at hle; omega
      obtain ⟨v, huv⟩ := hex
      exact (colSpace_disj_of_det_concatCols (L u.1) (L v.1) (hL_det_ne u v huv)).1
    have hW_disj : ∀ u v : ιQ, u ≠ v → colSpace (L u.1) ⊓ colSpace (L v.1) = ⊥ :=
      fun u v huv => (colSpace_disj_of_det_concatCols (L u.1) (L v.1) (hL_det_ne u v huv)).2
    obtain ⟨WT, ⟨hWT_dim, hWT_disj⟩, _⟩ :=
      deficiency1_completion_unique (F := F) (V := Fin (2 * ℓ) → F) (d := ℓ)
        (by simp) hιQ_card (fun u : ιQ => colSpace (L u.1)) hW_dim hW_disj
    let bT := Module.finBasisOfFinrankEq F WT hWT_dim
    let LT : Matrix (Fin (2 * ℓ)) (Fin ℓ) F := Matrix.of fun r c => (bT c).1 r
    have hLT_space : colSpace LT = WT := colSpace_finBasis WT hWT_dim
    -- Assemble complete (ℓ - 1)-spread Sp : Fin (|F|^ℓ + 1) → Matrix (Fin (2*ℓ)) (Fin ℓ) F!
    let eQ : Fin ((Fintype.card F) ^ ℓ) ≃ ιQ := (Fintype.equivFinOfCardEq hιQ_card).symm
    let Sp : Fin ((Fintype.card F) ^ ℓ + 1) → Matrix (Fin (2 * ℓ)) (Fin ℓ) F := fun i =>
      if h : i.1 < (Fintype.card F) ^ ℓ then L (eQ ⟨i.1, h⟩).1 else LT
    have hSp : ∀ i j, i ≠ j → (concatCols (Sp i) (Sp j)).det ≠ 0 := by
      intro i j hij
      have hdim_Sp : ∀ k : Fin ((Fintype.card F) ^ ℓ + 1), Module.finrank F (colSpace (Sp k)) = ℓ := by
        intro k
        by_cases hk : k.1 < (Fintype.card F) ^ ℓ
        · have hSpk : Sp k = L (eQ ⟨k.1, hk⟩).1 := dif_pos hk
          rw [hSpk]; exact hW_dim _
        · have hSpk : Sp k = LT := dif_neg hk
          rw [hSpk, hLT_space]; exact hWT_dim
      apply det_concatCols_of_colSpace_disj (Sp i) (Sp j) (hdim_Sp i) (hdim_Sp j)
      dsimp only [Sp]
      by_cases hi : i.1 < (Fintype.card F) ^ ℓ <;> by_cases hj : j.1 < (Fintype.card F) ^ ℓ
      · simp only [hi, hj, ↓reduceDIte]
        apply hW_disj; intro h; apply hij; ext
        exact congr_arg (fun z : Fin ((Fintype.card F) ^ ℓ) => z.1) (eQ.injective h)
      · simp only [hi, hj, ↓reduceDIte, hLT_space, inf_comm]; exact hWT_disj _
      · simp only [hi, hj, ↓reduceDIte, hLT_space]; exact hWT_disj _
      · exfalso; apply hij; ext; have := i.2; have := j.2; omega
    -- Define f x := det(concatCols (L x) LT) and apply coord_free_spread_prod!
    refine ⟨fun x => (concatCols (L x) LT).det, ?_, ?_⟩
    · intro x hxa hxb
      have hxlt := (eQ.symm ⟨x, hxa, hxb⟩).2
      have hne := hSp ⟨(eQ.symm ⟨x, hxa, hxb⟩).1, Nat.lt_succ_of_lt hxlt⟩
        ⟨(Fintype.card F) ^ ℓ, Nat.lt_succ_self _⟩
        (by intro h; exact ne_of_lt hxlt (congr_arg Fin.val h))
      simpa [Sp, hxlt] using hne
    · intro x y hxa hxb hya hyb hxy
      have hxlt := (eQ.symm ⟨x, hxa, hxb⟩).2
      have hylt := (eQ.symm ⟨y, hya, hyb⟩).2
      let ix : Fin ((Fintype.card F) ^ ℓ + 1) := ⟨(eQ.symm ⟨x, hxa, hxb⟩).1, Nat.lt_succ_of_lt hxlt⟩
      let iy : Fin ((Fintype.card F) ^ ℓ + 1) := ⟨(eQ.symm ⟨y, hya, hyb⟩).1, Nat.lt_succ_of_lt hylt⟩
      let iT : Fin ((Fintype.card F) ^ ℓ + 1) := ⟨(Fintype.card F) ^ ℓ, Nat.lt_succ_self _⟩
      have hixy : ix ≠ iy := by
        intro h; apply hxy
        have hv : ix.1 = iy.1 := congr_arg Fin.val h
        dsimp only [ix, iy] at hv
        exact congr_arg Subtype.val (eQ.symm.injective (Fin.ext hv))
      have hprod := coord_free_spread_prod (F := F) (ℓ := ℓ) hℓ Sp hSp hixy
      have heven : (-1 : F) ^ ℓ = 1 := by
        show (-1 : F) ^ (2 * m₀) = 1
        rw [pow_mul]; simp
      rw [heven] at hprod
      have hiT_mem : iT ∈ (Finset.univ.erase ix).erase iy := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => by have hv : iT.1 = iy.1 := congr_arg Fin.val h; dsimp only [iT, iy] at hv; omega,
               fun h => by have hv : iT.1 = ix.1 := congr_arg Fin.val h; dsimp only [iT, ix] at hv; omega⟩
      rw [← Finset.mul_prod_erase _ _ hiT_mem] at hprod
      rw [← hprod]
      congr 1
      · have hs1 : Sp ix = L x := by dsimp only [Sp, ix]; rw [dif_pos hxlt]; simp [Fin.eta]
        have hs2 : Sp iy = L y := by dsimp only [Sp, iy]; rw [dif_pos hylt]; simp [Fin.eta]
        have hsT : Sp iT = LT := by dsimp only [Sp, iT]; rw [dif_neg (lt_irrefl _)]
        rw [hs1, hs2, hsT]
      · refine Finset.prod_bij (fun k hk =>
            ⟨(eQ.symm ⟨k, by simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk; exact hk.2.2.2,
              by simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk; exact hk.2.2.1⟩).1,
            Nat.lt_succ_of_lt (eQ.symm ⟨k, by simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk; exact hk.2.2.2,
              by simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk; exact hk.2.2.1⟩).2⟩)
          ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
          have hklt := (eQ.symm ⟨k, hk.2.2.2, hk.2.2.1⟩).2
          refine ⟨by intro h; have hv := congr_arg Fin.val h; dsimp only [iT] at hv; omega,
            by intro h; apply hk.1; have hv := congr_arg Fin.val h; dsimp only [iy] at hv
               exact congr_arg Subtype.val (eQ.symm.injective (Fin.ext hv)),
            by intro h; apply hk.2.1; have hv := congr_arg Fin.val h; dsimp only [ix] at hv
               exact congr_arg Subtype.val (eQ.symm.injective (Fin.ext hv))⟩
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk₁ hk₂
          have hv := congr_arg Fin.val heq; dsimp only at hv
          exact congr_arg Subtype.val (eQ.symm.injective (Fin.ext hv))
        · intro m hm
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm
          have hmlt : m.1 < (Fintype.card F) ^ ℓ := by
            have := m.2; have hne : m.1 ≠ (Fintype.card F) ^ ℓ := fun h => hm.1 (Fin.ext h); omega
          let u := eQ ⟨m.1, hmlt⟩
          refine ⟨u.1, ?_, ?_⟩
          · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨fun h => hm.2.1 (by
                ext; dsimp only [iy]
                have h' : (⟨y, hya, hyb⟩ : ιQ) = u := Subtype.ext h.symm
                have h'' : eQ.symm ⟨y, hya, hyb⟩ = ⟨m.1, hmlt⟩ := by rw [h']; exact eQ.symm_apply_apply _
                exact (congr_arg Fin.val h'').symm),
              fun h => hm.2.2 (by
                ext; dsimp only [ix]
                have h' : (⟨x, hxa, hxb⟩ : ιQ) = u := Subtype.ext h.symm
                have h'' : eQ.symm ⟨x, hxa, hxb⟩ = ⟨m.1, hmlt⟩ := by rw [h']; exact eQ.symm_apply_apply _
                exact (congr_arg Fin.val h'').symm),
              u.2.2, u.2.1⟩
          · ext; simp [u]
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          have hlt := (eQ.symm ⟨k, hk.2.2.2, hk.2.2.1⟩).2
          have hsx : Sp ix = L x := by dsimp only [Sp, ix]; rw [dif_pos hxlt]; simp [Fin.eta]
          have hsy : Sp iy = L y := by dsimp only [Sp, iy]; rw [dif_pos hylt]; simp [Fin.eta]
          have hsk : Sp ⟨(eQ.symm ⟨k, hk.2.2.2, hk.2.2.1⟩).1, Nat.lt_succ_of_lt hlt⟩ = L k := by
            dsimp only [Sp]; rw [dif_pos hlt]; simp [Fin.eta]
          rw [hdet_rel x k, hdet_rel y k, hsx, hsy, hsk]
          exact mul_div_mul_left _ _ hM_det
  -- Assemble η from hex_η via Classical.choose and apply additive_segre_cocycle_d5 + additive_segre_symmetric_d5!
  let η : Fin n → Fin n → Fin n → F := fun a b x =>
    if h : a ≠ b then (Classical.choose (hex_η a b h)) x else 1
  have hη_ne : ∀ a b x, a ≠ b → a ≠ x → b ≠ x → η a b x ≠ 0 := fun a b x hab hax hbx => by
    dsimp only [η]; rw [dif_pos hab]
    exact (Classical.choose_spec (hex_η a b hab)).1 x hax.symm hbx.symm
  have hη_spread : ∀ a b x y, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y →
      (η a b x / η a b y) *
        ∏ k ∈ (((Finset.univ.erase a).erase b).erase x).erase y,
          ((concat4Cols (B a) (B b) (B x) (B k)).det /
           (concat4Cols (B a) (B b) (B y) (B k)).det) = 1 := by
    intro a b x y hab hax hay hbx hby hxy
    dsimp only [η]; rw [dif_pos hab, dif_pos hab]
    exact (Classical.choose_spec (hex_η a b hab)).2 x y hax.symm hbx.symm hay.symm hby.symm hxy
  let c : Fin n → Fin n → Fin n → Fin n → F :=
    fun a b x y => (concat4Cols (B a) (B b) (B x) (B y)).det
  have hc_symm : ∀ a b x y : Fin n, c a b x y = c a x b y ∧ c a b x y = c a b y x :=
    fun a b x y => ⟨(det_concat4Cols_swap12 (B a) (B b) (B x) (B y)).symm,
                    (det_concat4Cols_swap23 (B a) (B b) (B x) (B y)).symm⟩
  have hc_ne : ∀ a b x y : Fin n, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y → c a b x y ≠ 0 := hmds
  have hcoc : ∀ a b x y : Fin n, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y →
      η a b x * η a x y * η a y b = η a b y * η a y x * η a x b :=
    fun a b x y hab hax hay hbx hby hxy =>
      additive_segre_cocycle_d5 c hc_symm hc_ne η hη_ne
        (fun a b x y hab hax hay hbx hby hxy => by convert hη_spread a b x y hab hax hay hbx hby hxy)
        hab hax hay hbx hby hxy
  exact ⟨η, hη_ne, hcoc, fun a b₀ hab₀ b x hba hxa hbx => by
    have h := additive_segre_symmetric_d5 η hη_ne hcoc a b₀ hab₀ b x hba hxa hbx
    dsimp only at h ⊢; split_ifs at h ⊢ <;> exact h⟩

omit [Fintype F] in
private lemma det_concat5Cols_swap23 {m₀ : ℕ}
    (B₀ B₁ B₂ B₃ B₄ : Matrix (Fin (5 * (2 * m₀))) (Fin (2 * m₀)) F) :
    (concat5Cols B₀ B₁ B₃ B₂ B₄).det = (concat5Cols B₀ B₁ B₂ B₃ B₄).det := by
  have h := det_perm_even_blocks (F := F) (r := 5) (m₀ := m₀) (by omega) (Equiv.swap 2 3)
    (concat5Cols B₀ B₁ B₂ B₃ B₄)
  dsimp only at h
  rw [← h]; congr 1
  ext r c
  simp only [Matrix.submatrix_apply, id_eq, concat5Cols, Matrix.of_apply, Equiv.coe_fn_mk]
  by_cases hm : m₀ = 0
  · exfalso; have := c.2; simp [hm] at this
  · have hℓ : 0 < 2 * m₀ := by omega
    have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    by_cases h0 : c.1 < 2 * m₀
    · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 0) (by omega) (by linarith)
      have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 5) = 0 := Fin.ext hd
      have hsw : Equiv.swap (2 : Fin 5) 3 0 = 0 := by decide
      simp only [h0, ↓reduceDIte, hf, hsw, hm', Fin.val_zero, mul_zero, zero_mul, zero_add, Nat.sub_zero]
    · by_cases h1 : c.1 < 2 * (2 * m₀)
      · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 1) (by nlinarith) (by nlinarith)
        have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 5) = 1 := Fin.ext hd
        have hsw : Equiv.swap (2 : Fin 5) 3 1 = 1 := by decide
        simp only [h0, h1, ↓reduceDIte, hf, hsw, hm', Fin.val_one, mul_one, one_mul,
          show ¬(2 * m₀ + (c.1 - 2 * m₀) < 2 * m₀) by omega,
          show 2 * m₀ + (c.1 - 2 * m₀) < 2 * (2 * m₀) by omega]
        try exact congr_arg (B₁ r) (Fin.ext (by dsimp; omega))
      · by_cases h2 : c.1 < 3 * (2 * m₀)
        · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 2) (by nlinarith) (by nlinarith)
          have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 5) = 2 := Fin.ext hd
          simp only [h0, h1, h2, ↓reduceDIte, hf, Equiv.swap_apply_left, hm', h3,
            show ¬(2 * m₀ * 3 + (c.1 - 2 * (2 * m₀)) < 2 * m₀) by omega,
            show ¬(2 * m₀ * 3 + (c.1 - 2 * (2 * m₀)) < 2 * (2 * m₀)) by omega,
            show ¬(2 * m₀ * 3 + (c.1 - 2 * (2 * m₀)) < 3 * (2 * m₀)) by omega,
            show 2 * m₀ * 3 + (c.1 - 2 * (2 * m₀)) < 4 * (2 * m₀) by omega]
          try exact congr_arg (B₃ r) (Fin.ext (by dsimp; omega))
        · by_cases h3' : c.1 < 4 * (2 * m₀)
          · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 3) (by nlinarith) (by nlinarith)
            have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 5) = 3 := Fin.ext hd
            simp only [h0, h1, h2, h3', ↓reduceDIte, hf, Equiv.swap_apply_right, hm', Fin.val_two,
              show ¬(2 * m₀ * 2 + (c.1 - 3 * (2 * m₀)) < 2 * m₀) by omega,
              show ¬(2 * m₀ * 2 + (c.1 - 3 * (2 * m₀)) < 2 * (2 * m₀)) by omega,
              show 2 * m₀ * 2 + (c.1 - 3 * (2 * m₀)) < 3 * (2 * m₀) by omega]
            try exact congr_arg (B₂ r) (Fin.ext (by dsimp; omega))
          · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 4) (by nlinarith) (by have := c.2; nlinarith)
            have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 5) = 4 := Fin.ext hd
            have hsw : Equiv.swap (2 : Fin 5) 3 4 = 4 := by decide
            simp only [h0, h1, h2, h3', ↓reduceDIte, hf, hsw, hm', h4,
              show ¬(2 * m₀ * 4 + (c.1 - 4 * (2 * m₀)) < 2 * m₀) by omega,
              show ¬(2 * m₀ * 4 + (c.1 - 4 * (2 * m₀)) < 2 * (2 * m₀)) by omega,
              show ¬(2 * m₀ * 4 + (c.1 - 4 * (2 * m₀)) < 3 * (2 * m₀)) by omega,
              show ¬(2 * m₀ * 4 + (c.1 - 4 * (2 * m₀)) < 4 * (2 * m₀)) by omega]
            try exact congr_arg (B₄ r) (Fin.ext (by dsimp; omega))

omit [Fintype F] in
private lemma det_concat5Cols_swap34 {m₀ : ℕ}
    (B₀ B₁ B₂ B₃ B₄ : Matrix (Fin (5 * (2 * m₀))) (Fin (2 * m₀)) F) :
    (concat5Cols B₀ B₁ B₂ B₄ B₃).det = (concat5Cols B₀ B₁ B₂ B₃ B₄).det := by
  have h := det_perm_even_blocks (F := F) (r := 5) (m₀ := m₀) (by omega) (Equiv.swap 3 4)
    (concat5Cols B₀ B₁ B₂ B₃ B₄)
  dsimp only at h
  rw [← h]; congr 1
  ext r c
  simp only [Matrix.submatrix_apply, id_eq, concat5Cols, Matrix.of_apply, Equiv.coe_fn_mk]
  by_cases hm : m₀ = 0
  · exfalso; have := c.2; simp [hm] at this
  · have hℓ : 0 < 2 * m₀ := by omega
    have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    by_cases h0 : c.1 < 2 * m₀
    · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 0) (by omega) (by linarith)
      have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 5) = 0 := Fin.ext hd
      have hsw : Equiv.swap (3 : Fin 5) 4 0 = 0 := by decide
      simp only [h0, ↓reduceDIte, hf, hsw, hm', Fin.val_zero, mul_zero, zero_mul, zero_add, Nat.sub_zero]
    · by_cases h1 : c.1 < 2 * (2 * m₀)
      · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 1) (by nlinarith) (by nlinarith)
        have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 5) = 1 := Fin.ext hd
        have hsw : Equiv.swap (3 : Fin 5) 4 1 = 1 := by decide
        simp only [h0, h1, ↓reduceDIte, hf, hsw, hm', Fin.val_one, mul_one, one_mul,
          show ¬(2 * m₀ + (c.1 - 2 * m₀) < 2 * m₀) by omega,
          show 2 * m₀ + (c.1 - 2 * m₀) < 2 * (2 * m₀) by omega]
        try exact congr_arg (B₁ r) (Fin.ext (by dsimp; omega))
      · by_cases h2 : c.1 < 3 * (2 * m₀)
        · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 2) (by nlinarith) (by nlinarith)
          have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 5) = 2 := Fin.ext hd
          have hsw : Equiv.swap (3 : Fin 5) 4 2 = 2 := by decide
          simp only [h0, h1, h2, ↓reduceDIte, hf, hsw, hm', Fin.val_two,
            show ¬(2 * m₀ * 2 + (c.1 - 2 * (2 * m₀)) < 2 * m₀) by omega,
            show ¬(2 * m₀ * 2 + (c.1 - 2 * (2 * m₀)) < 2 * (2 * m₀)) by omega,
            show 2 * m₀ * 2 + (c.1 - 2 * (2 * m₀)) < 3 * (2 * m₀) by omega]
          try exact congr_arg (B₂ r) (Fin.ext (by dsimp; omega))
        · by_cases h3' : c.1 < 4 * (2 * m₀)
          · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 3) (by nlinarith) (by nlinarith)
            have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 5) = 3 := Fin.ext hd
            simp only [h0, h1, h2, h3', ↓reduceDIte, hf, Equiv.swap_apply_left, hm', h4,
              show ¬(2 * m₀ * 4 + (c.1 - 3 * (2 * m₀)) < 2 * m₀) by omega,
              show ¬(2 * m₀ * 4 + (c.1 - 3 * (2 * m₀)) < 2 * (2 * m₀)) by omega,
              show ¬(2 * m₀ * 4 + (c.1 - 3 * (2 * m₀)) < 3 * (2 * m₀)) by omega,
              show ¬(2 * m₀ * 4 + (c.1 - 3 * (2 * m₀)) < 4 * (2 * m₀)) by omega]
            try exact congr_arg (B₄ r) (Fin.ext (by dsimp; omega))
          · obtain ⟨hd, hm'⟩ := nat_div_mod_of_between hℓ (k := 4) (by nlinarith) (by have := c.2; nlinarith)
            have hf : (⟨c.1 / (2 * m₀), Nat.div_lt_of_lt_mul (lt_mul_comm c.2)⟩ : Fin 5) = 4 := Fin.ext hd
            simp only [h0, h1, h2, h3', ↓reduceDIte, hf, Equiv.swap_apply_right, hm', h3,
              show ¬(2 * m₀ * 3 + (c.1 - 4 * (2 * m₀)) < 2 * m₀) by omega,
              show ¬(2 * m₀ * 3 + (c.1 - 4 * (2 * m₀)) < 2 * (2 * m₀)) by omega,
              show ¬(2 * m₀ * 3 + (c.1 - 4 * (2 * m₀)) < 3 * (2 * m₀)) by omega,
              show 2 * m₀ * 3 + (c.1 - 4 * (2 * m₀)) < 4 * (2 * m₀) by omega]
            try exact congr_arg (B₃ r) (Fin.ext (by dsimp; omega))

omit [Fintype F] in
/-- Block upper-triangular determinant for `concat5Cols` when the first 3 blocks are `[I_{3ℓ}; 0]`. -/
private lemma det_concat5Cols_left_id {ℓ : ℕ}
    (U₁ U₂ : Matrix (Fin (3 * ℓ)) (Fin ℓ) F)
    (L₁ L₂ : Matrix (Fin (2 * ℓ)) (Fin ℓ) F) :
    let I0 : Matrix (Fin (5 * ℓ)) (Fin ℓ) F := Matrix.of fun r c => if r.1 = c.1 then 1 else 0
    let I1 : Matrix (Fin (5 * ℓ)) (Fin ℓ) F := Matrix.of fun r c => if r.1 = c.1 + ℓ then 1 else 0
    let I2 : Matrix (Fin (5 * ℓ)) (Fin ℓ) F := Matrix.of fun r c => if r.1 = c.1 + 2 * ℓ then 1 else 0
    let B3 : Matrix (Fin (5 * ℓ)) (Fin ℓ) F := Matrix.of fun r c =>
      if h : r.1 < 3 * ℓ then U₁ ⟨r.1, h⟩ c else L₁ ⟨r.1 - 3 * ℓ, by omega⟩ c
    let B4 : Matrix (Fin (5 * ℓ)) (Fin ℓ) F := Matrix.of fun r c =>
      if h : r.1 < 3 * ℓ then U₂ ⟨r.1, h⟩ c else L₂ ⟨r.1 - 3 * ℓ, by omega⟩ c
    (concat5Cols I0 I1 I2 B3 B4).det = (concatCols L₁ L₂).det := by
  intro I0 I1 I2 B3 B4
  let e : Fin (5 * ℓ) ≃ Fin (3 * ℓ) ⊕ Fin (2 * ℓ) :=
    { toFun := fun i => if h : i.1 < 3 * ℓ then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 3 * ℓ, by omega⟩
      invFun := fun s => match s with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr i => ⟨i.1 + 3 * ℓ, by omega⟩
      left_inv := fun i => by by_cases h : i.1 < 3 * ℓ <;> simp [h] <;> ext <;> dsimp <;> omega
      right_inv := fun s => by
        rcases s with i | i
        · simp [i.2]
        · simp [show ¬(i.1 + 3 * ℓ < 3 * ℓ) by omega] }
  rw [← Matrix.det_reindex_self e (concat5Cols I0 I1 I2 B3 B4)]
  have hblk : Matrix.reindex e e (concat5Cols I0 I1 I2 B3 B4) =
      Matrix.fromBlocks (1 : Matrix (Fin (3 * ℓ)) (Fin (3 * ℓ)) F)
        (Matrix.of fun r c => if h : c.1 < ℓ then U₁ r ⟨c.1, h⟩ else U₂ r ⟨c.1 - ℓ, by omega⟩)
        0 (concatCols L₁ L₂) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.one_apply, e, Equiv.coe_fn_symm_mk, concat5Cols, I0, I1, I2, Matrix.of_apply]
      by_cases hj : j.1 < ℓ
      · simp [hj, Fin.ext_iff]
      · by_cases hj2 : j.1 < 2 * ℓ
        · simp only [hj, hj2, ↓reduceDIte, Fin.ext_iff]
          have : i.1 = j.1 - ℓ + ℓ ↔ i.1 = j.1 := by omega
          simp [this]
        · have hj3 : j.1 < 3 * ℓ := j.2
          simp only [hj, hj2, hj3, ↓reduceDIte, Fin.ext_iff]
          have : i.1 = j.1 - 2 * ℓ + 2 * ℓ ↔ i.1 = j.1 := by omega
          simp [this]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
        e, Equiv.coe_fn_symm_mk, concat5Cols, B3, B4, Matrix.of_apply]
      have h1 : ¬(j.1 + 3 * ℓ < ℓ) := by omega
      have h2 : ¬(j.1 + 3 * ℓ < 2 * ℓ) := by omega
      have h3 : ¬(j.1 + 3 * ℓ < 3 * ℓ) := by omega
      by_cases hj : j.1 < ℓ
      · have h4 : j.1 + 3 * ℓ < 4 * ℓ := by omega
        simp only [h1, h2, h3, h4, hj, i.2, ↓reduceDIte]; congr 1; ext; dsimp; omega
      · have h4 : ¬(j.1 + 3 * ℓ < 4 * ℓ) := by omega
        simp only [h1, h2, h3, h4, hj, i.2, ↓reduceDIte]; congr 1; ext; dsimp; omega
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, e, Equiv.coe_fn_symm_mk, concat5Cols, I0, I1, I2, Matrix.of_apply]
      by_cases hj : j.1 < ℓ
      · simp [hj, show ¬(i.1 + 3 * ℓ = j.1) by omega]
      · by_cases hj2 : j.1 < 2 * ℓ
        · simp [hj, hj2, show ¬(i.1 + 3 * ℓ = j.1 - ℓ + ℓ) by omega]
        · have hj3 : j.1 < 3 * ℓ := j.2
          simp [hj, hj2, hj3, show ¬(i.1 + 3 * ℓ = j.1 - 2 * ℓ + 2 * ℓ) by omega]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
        e, Equiv.coe_fn_symm_mk, concat5Cols, concatCols, B3, B4, Matrix.of_apply]
      have h1 : ¬(j.1 + 3 * ℓ < ℓ) := by omega
      have h2 : ¬(j.1 + 3 * ℓ < 2 * ℓ) := by omega
      have h3 : ¬(j.1 + 3 * ℓ < 3 * ℓ) := by omega
      have hi : ¬(i.1 + 3 * ℓ < 3 * ℓ) := by omega
      by_cases hj : j.1 < ℓ
      · have h4 : j.1 + 3 * ℓ < 4 * ℓ := by omega
        simp only [h1, h2, h3, h4, hj, hi, ↓reduceDIte]; congr 1 <;> ext <;> dsimp <;> omega
      · have h4 : ¬(j.1 + 3 * ℓ < 4 * ℓ) := by omega
        simp only [h1, h2, h3, h4, hj, hi, ↓reduceDIte]; congr 1 <;> ext <;> dsimp <;> omega
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

set_option maxHeartbeats 1600000 in
/-- **Theorem 4(b) (`thm:moore`, End-to-End Block-Level Segre Lemma of Tangents at `d = 6`)**:
Given any `𝔽_{q₀}`-linear `[Q + 2, 5, Q - 2]_Q` MDS code (`Q = q₀^{2m₀} ≥ 4`, `m₀ ≥ 1`)
represented by `Q + 2` column blocks `B_k ∈ M_{10m₀ × 2m₀}(𝔽_{q₀})` with every 5 direct,
`deficiency2_completion_unique` + `coord_free_spread_prod` yields for every triple `(a, b, c)`
a nonzero degree-2 tangent pairing `T a b c x ∈ Fˣ` satisfying the multiplicative cocycle
identity Eq. (16) and strictly symmetric rescaling! -/
theorem additive_mds_segre_d6 {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (B : Fin ((Fintype.card F) ^ (2 * m₀) + 2) → Matrix (Fin (5 * (2 * m₀))) (Fin (2 * m₀)) F)
    (hmds : ∀ a b u x y,
      a ≠ b → a ≠ u → a ≠ x → a ≠ y → b ≠ u → b ≠ x → b ≠ y → u ≠ x → u ≠ y → x ≠ y →
      (concat5Cols (B a) (B b) (B u) (B x) (B y)).det ≠ 0) :
    ∃ T : Fin ((Fintype.card F) ^ (2 * m₀) + 2) →
          Fin ((Fintype.card F) ^ (2 * m₀) + 2) →
          Fin ((Fintype.card F) ^ (2 * m₀) + 2) →
          Fin ((Fintype.card F) ^ (2 * m₀) + 2) → F,
      (∀ a b u x, a ≠ b → a ≠ u → a ≠ x → b ≠ u → b ≠ x → u ≠ x → T a b u x ≠ 0) ∧
      (∀ a b u x y,
        a ≠ b → a ≠ u → a ≠ x → a ≠ y → b ≠ u → b ≠ x → b ≠ y → u ≠ x → u ≠ y → x ≠ y →
        T a b u x * T a b x y * T a b y u = T a b u y * T a b y x * T a b x u) ∧
      (∀ a b c₀, a ≠ b → a ≠ c₀ → b ≠ c₀ →
        let T' : Fin ((Fintype.card F) ^ (2 * m₀) + 2) →
                 Fin ((Fintype.card F) ^ (2 * m₀) + 2) → F := fun u x =>
          if u = c₀ then T a b c₀ x else (T a b c₀ u / T a b u c₀) * T a b u x
        ∀ u x, u ≠ a → u ≠ b → x ≠ a → x ≠ b → u ≠ x → T' u x = T' x u) := by
  let ℓ := 2 * m₀
  let n := (Fintype.card F) ^ ℓ + 2
  have hℓ : 1 ≤ ℓ := by omega
  have hQ4 : 4 ≤ (Fintype.card F) ^ ℓ := by
    have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (Fintype.card F) ^ 2 := Nat.pow_le_pow_left hF2 2
      _ ≤ (Fintype.card F) ^ ℓ := Nat.pow_le_pow_right (by omega) (by omega)
  have hex_T : ∀ a b u : Fin n, a ≠ b → a ≠ u → b ≠ u →
      ∃ f : Fin n → F,
        (∀ x, x ≠ a → x ≠ b → x ≠ u → f x ≠ 0) ∧
        (∀ x y, x ≠ a → x ≠ b → x ≠ u → y ≠ a → y ≠ b → y ≠ u → x ≠ y →
          (f x / f y) *
            ∏ k ∈ ((((Finset.univ.erase a).erase b).erase u).erase x).erase y,
              ((concat5Cols (B a) (B b) (B u) (B x) (B k)).det /
               (concat5Cols (B a) (B b) (B u) (B y) (B k)).det) = 1) := by
    intro a b u hab hau hbu
    have hcard_abu : (Finset.univ \ ({a, b, u} : Finset (Fin n))).card = (Fintype.card F) ^ ℓ - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem (by simp [hab, hau]), Finset.card_pair hbu]; dsimp [n]; omega
    obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq (n := 2) (by omega : 2 ≤ (Finset.univ \ ({a, b, u} : Finset (Fin n))).card)
    obtain ⟨c0, d0, hcd, rfl⟩ := Finset.card_eq_two.mp hS2card
    have hc0 := Finset.mem_sdiff.mp (hS2sub (Finset.mem_insert_self c0 _))
    have hd0 := Finset.mem_sdiff.mp (hS2sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self d0)))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc0 hd0
    let M : Matrix (Fin (5 * ℓ)) (Fin (5 * ℓ)) F := concat5Cols (B a) (B b) (B u) (B c0) (B d0)
    have hM_det : M.det ≠ 0 :=
      hmds a b u c0 d0 hab hau (Ne.symm hc0.2.1) (Ne.symm hd0.2.1) hbu (Ne.symm hc0.2.2.1) (Ne.symm hd0.2.2.1)
        (Ne.symm hc0.2.2.2) (Ne.symm hd0.2.2.2) hcd
    obtain ⟨M_inv, hM_inv, hM_inv_det⟩ : ∃ M_inv : Matrix (Fin (5 * ℓ)) (Fin (5 * ℓ)) F,
        M_inv * M = 1 ∧ M_inv.det = (M.det)⁻¹ :=
      ⟨M⁻¹, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det),
        by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']⟩
    let B' : Fin n → Matrix (Fin (5 * ℓ)) (Fin ℓ) F := fun k => M_inv * B k
    have hB'a : B' a = Matrix.of fun r c => if r.1 = c.1 then (1 : F) else 0 := by
      ext r c
      have hcol := congr_fun (congr_fun hM_inv r) ⟨c.1, by omega⟩
      have h1 : (M_inv * M) r ⟨c.1, by omega⟩ = B' a r c := by
        simp only [B', Matrix.mul_apply, M, concat5Cols, Matrix.of_apply, c.2, ↓reduceDIte]
      simp [← h1, hcol, Matrix.one_apply, Fin.ext_iff]
    have hB'b : B' b = Matrix.of fun r c => if r.1 = c.1 + ℓ then (1 : F) else 0 := by
      ext r c
      have hcol := congr_fun (congr_fun hM_inv r) ⟨c.1 + ℓ, by omega⟩
      have h1 : (M_inv * M) r ⟨c.1 + ℓ, by omega⟩ = B' b r c := by
        simp only [B', Matrix.mul_apply, M, concat5Cols, Matrix.of_apply]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hsub : (⟨c.1 + ℓ - ℓ, by have := c.2; omega⟩ : Fin ℓ) = c := Fin.ext (by dsimp; omega)
        simp only [show ¬(c.1 + ℓ < ℓ) by omega, show c.1 + ℓ < 2 * ℓ by omega, ↓reduceDIte, hsub]
      simp [← h1, hcol, Matrix.one_apply, Fin.ext_iff]
    have hB'u : B' u = Matrix.of fun r c => if r.1 = c.1 + 2 * ℓ then (1 : F) else 0 := by
      ext r c
      have hcol := congr_fun (congr_fun hM_inv r) ⟨c.1 + 2 * ℓ, by omega⟩
      have h1 : (M_inv * M) r ⟨c.1 + 2 * ℓ, by omega⟩ = B' u r c := by
        simp only [B', Matrix.mul_apply, M, concat5Cols, Matrix.of_apply]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hsub : (⟨c.1 + 2 * ℓ - 2 * ℓ, by have := c.2; omega⟩ : Fin ℓ) = c := Fin.ext (by dsimp; omega)
        simp only [show ¬(c.1 + 2 * ℓ < ℓ) by omega, show ¬(c.1 + 2 * ℓ < 2 * ℓ) by omega,
          show c.1 + 2 * ℓ < 3 * ℓ by omega, ↓reduceDIte, hsub]
      simp [← h1, hcol, Matrix.one_apply, Fin.ext_iff]
    let U : Fin n → Matrix (Fin (3 * ℓ)) (Fin ℓ) F := fun k => Matrix.of fun r c => B' k ⟨r.1, by omega⟩ c
    let L : Fin n → Matrix (Fin (2 * ℓ)) (Fin ℓ) F := fun k => Matrix.of fun r c => B' k ⟨r.1 + 3 * ℓ, by omega⟩ c
    have hB'_split : ∀ k, B' k = Matrix.of fun r c =>
        if h : r.1 < 3 * ℓ then U k ⟨r.1, h⟩ c else L k ⟨r.1 - 3 * ℓ, by omega⟩ c := by
      intro k; ext r c
      by_cases h : r.1 < 3 * ℓ
      · simp [U, h]
      · simp [L, h, show r.1 - 3 * ℓ + 3 * ℓ = r.1 by omega]
    have hdet_rel : ∀ x y : Fin n,
        (concat5Cols (B a) (B b) (B u) (B x) (B y)).det = M.det * (concatCols (L x) (L y)).det := by
      intro x y
      have h1 : (concat5Cols (B' a) (B' b) (B' u) (B' x) (B' y)).det = (concatCols (L x) (L y)).det := by
        have hmat : concat5Cols (B' a) (B' b) (B' u) (B' x) (B' y) =
            concat5Cols (Matrix.of fun r c => if r.1 = c.1 then (1 : F) else 0)
              (Matrix.of fun r c => if r.1 = c.1 + ℓ then (1 : F) else 0)
              (Matrix.of fun r c => if r.1 = c.1 + 2 * ℓ then (1 : F) else 0)
              (Matrix.of fun r c => if h : r.1 < 3 * ℓ then U x ⟨r.1, h⟩ c else L x ⟨r.1 - 3 * ℓ, by omega⟩ c)
              (Matrix.of fun r c => if h : r.1 < 3 * ℓ then U y ⟨r.1, h⟩ c else L y ⟨r.1 - 3 * ℓ, by omega⟩ c) := by
          rw [hB'a, hB'b, hB'u, hB'_split x, hB'_split y]
        rw [hmat]
        exact det_concat5Cols_left_id (U x) (U y) (L x) (L y)
      have h2 : concat5Cols (B' a) (B' b) (B' u) (B' x) (B' y) =
          M_inv * concat5Cols (B a) (B b) (B u) (B x) (B y) :=
        (mul_concat5Cols M_inv (B a) (B b) (B u) (B x) (B y)).symm
      rw [h2, Matrix.det_mul, hM_inv_det] at h1
      calc (concat5Cols (B a) (B b) (B u) (B x) (B y)).det
          = M.det * ((M.det)⁻¹ * (concat5Cols (B a) (B b) (B u) (B x) (B y)).det) := by
            rw [← mul_assoc M.det, mul_inv_cancel₀ hM_det, one_mul]
        _ = M.det * (concatCols (L x) (L y)).det := by rw [h1]
    let ιQm1 := {w : Fin n // w ≠ a ∧ w ≠ b ∧ w ≠ u}
    have hιQm1_card : Fintype.card ιQm1 = (Fintype.card F) ^ ℓ - 1 := by
      rw [← hcard_abu, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun w => ⟨w.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [w.2.1, w.2.2.1, w.2.2.2]⟩⟩
          invFun := fun w => ⟨w.1, by have := (Finset.mem_sdiff.mp w.2).2; simp at this; exact this⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hL_det_ne : ∀ w₁ w₂ : ιQm1, w₁ ≠ w₂ → (concatCols (L w₁.1) (L w₂.1)).det ≠ 0 := by
      intro w₁ w₂ hw
      have hne : w₁.1 ≠ w₂.1 := fun h => hw (Subtype.ext h)
      have h1 := hmds a b u w₁.1 w₂.1 hab hau w₁.2.1.symm w₂.2.1.symm hbu w₁.2.2.1.symm w₂.2.2.1.symm
        w₁.2.2.2.symm w₂.2.2.2.symm hne
      rw [hdet_rel w₁.1 w₂.1] at h1
      exact right_ne_zero_of_mul h1
    have hW_dim : ∀ w : ιQm1, Module.finrank F (colSpace (L w.1)) = ℓ := by
      intro w
      have hex : ∃ w' : ιQm1, w ≠ w' := by
        by_contra hall; push Not at hall
        have hle : Fintype.card ιQm1 ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => by rw [← hall x, ← hall y]
        rw [hιQm1_card] at hle; omega
      obtain ⟨w', hw'⟩ := hex
      exact (colSpace_disj_of_det_concatCols (L w.1) (L w'.1) (hL_det_ne w w' hw')).1
    have hW_disj : ∀ w₁ w₂ : ιQm1, w₁ ≠ w₂ → colSpace (L w₁.1) ⊓ colSpace (L w₂.1) = ⊥ :=
      fun w₁ w₂ hw => (colSpace_disj_of_det_concatCols (L w₁.1) (L w₂.1) (hL_det_ne w₁ w₂ hw)).2
    obtain ⟨WT₁, WT₂, hWT₁_dim, hWT₂_dim, hWT_disj12, hWT₁_disj, hWT₂_disj, _⟩ :=
      deficiency2_completion_unique (F := F) (V := Fin (2 * ℓ) → F) (d := ℓ)
        (by simp) hQ4 hιQm1_card (fun w : ιQm1 => colSpace (L w.1)) hW_dim hW_disj
    let bT1 := Module.finBasisOfFinrankEq F WT₁ hWT₁_dim
    let bT2 := Module.finBasisOfFinrankEq F WT₂ hWT₂_dim
    let LT1 : Matrix (Fin (2 * ℓ)) (Fin ℓ) F := Matrix.of fun r c => (bT1 c).1 r
    let LT2 : Matrix (Fin (2 * ℓ)) (Fin ℓ) F := Matrix.of fun r c => (bT2 c).1 r
    have hLT1_space : colSpace LT1 = WT₁ := colSpace_finBasis WT₁ hWT₁_dim
    have hLT2_space : colSpace LT2 = WT₂ := colSpace_finBasis WT₂ hWT₂_dim
    -- Assemble complete (ℓ - 1)-spread Sp : Fin (|F|^ℓ + 1) → Matrix (Fin (2*ℓ)) (Fin ℓ) F!
    let eQ : Fin ((Fintype.card F) ^ ℓ - 1) ≃ ιQm1 := (Fintype.equivFinOfCardEq hιQm1_card).symm
    let Sp : Fin ((Fintype.card F) ^ ℓ + 1) → Matrix (Fin (2 * ℓ)) (Fin ℓ) F := fun i =>
      if h : i.1 < (Fintype.card F) ^ ℓ - 1 then L (eQ ⟨i.1, h⟩).1
      else if i.1 = (Fintype.card F) ^ ℓ - 1 then LT1 else LT2
    have hSp : ∀ i j, i ≠ j → (concatCols (Sp i) (Sp j)).det ≠ 0 := by
      intro i j hij
      have hdim_Sp : ∀ k : Fin ((Fintype.card F) ^ ℓ + 1), Module.finrank F (colSpace (Sp k)) = ℓ := by
        intro k
        by_cases hk1 : k.1 < (Fintype.card F) ^ ℓ - 1
        · have hSpk : Sp k = L (eQ ⟨k.1, hk1⟩).1 := dif_pos hk1
          rw [hSpk]; exact hW_dim _
        · by_cases hk2 : k.1 = (Fintype.card F) ^ ℓ - 1
          · have hSpk : Sp k = LT1 := by dsimp only [Sp]; rw [dif_neg hk1, if_pos hk2]
            rw [hSpk, hLT1_space]; exact hWT₁_dim
          · have hSpk : Sp k = LT2 := by dsimp only [Sp]; rw [dif_neg hk1, if_neg hk2]
            rw [hSpk, hLT2_space]; exact hWT₂_dim
      apply det_concatCols_of_colSpace_disj (Sp i) (Sp j) (hdim_Sp i) (hdim_Sp j)
      dsimp only [Sp]
      by_cases hi1 : i.1 < (Fintype.card F) ^ ℓ - 1 <;> by_cases hj1 : j.1 < (Fintype.card F) ^ ℓ - 1
      · simp only [hi1, hj1, ↓reduceDIte]
        apply hW_disj; intro h; apply hij; ext
        exact congr_arg (fun z : Fin ((Fintype.card F) ^ ℓ - 1) => z.1) (eQ.injective h)
      · simp only [hi1, hj1, ↓reduceDIte]
        by_cases hj2 : j.1 = (Fintype.card F) ^ ℓ - 1
        · simp only [hj2, ↓reduceIte, hLT1_space, inf_comm]; exact hWT₁_disj _
        · simp only [hj2, ↓reduceIte, hLT2_space, inf_comm]; exact hWT₂_disj _
      · simp only [hi1, hj1, ↓reduceDIte]
        by_cases hi2 : i.1 = (Fintype.card F) ^ ℓ - 1
        · simp only [hi2, ↓reduceIte, hLT1_space]; exact hWT₁_disj _
        · simp only [hi2, ↓reduceIte, hLT2_space]; exact hWT₂_disj _
      · simp only [hi1, hj1, ↓reduceDIte]
        by_cases hi2 : i.1 = (Fintype.card F) ^ ℓ - 1 <;> by_cases hj2 : j.1 = (Fintype.card F) ^ ℓ - 1
        · exfalso; apply hij; ext; omega
        · simp only [hi2, hj2, ↓reduceIte, hLT1_space, hLT2_space]; exact hWT_disj12
        · simp only [hi2, hj2, ↓reduceIte, hLT1_space, hLT2_space, inf_comm]; exact hWT_disj12
        · exfalso; apply hij; ext; have := i.2; have := j.2; omega
    -- Define degree-2 tangent form f x := det(concatCols (L x) LT1) * det(concatCols (L x) LT2)
    refine ⟨fun x => (concatCols (L x) LT1).det * (concatCols (L x) LT2).det, ?_, ?_⟩
    · intro x hxa hxb hxu
      have hxlt := (eQ.symm ⟨x, hxa, hxb, hxu⟩).2
      have hQpos : 1 ≤ (Fintype.card F) ^ ℓ := by omega
      let ix : Fin ((Fintype.card F) ^ ℓ + 1) := ⟨(eQ.symm ⟨x, hxa, hxb, hxu⟩).1, by omega⟩
      let iT1 : Fin ((Fintype.card F) ^ ℓ + 1) := ⟨(Fintype.card F) ^ ℓ - 1, by omega⟩
      let iT2 : Fin ((Fintype.card F) ^ ℓ + 1) := ⟨(Fintype.card F) ^ ℓ, Nat.lt_succ_self _⟩
      have h1 := hSp ix iT1 (by intro h; exact ne_of_lt hxlt (congr_arg Fin.val h))
      have h2 := hSp ix iT2 (by intro h; have h' : (eQ.symm ⟨x, hxa, hxb, hxu⟩).1 = (Fintype.card F) ^ ℓ := congr_arg Fin.val h; omega)
      have h1' : (concatCols (L x) LT1).det ≠ 0 := by simpa [Sp, ix, iT1, hxlt] using h1
      have h2' : (concatCols (L x) LT2).det ≠ 0 := by
        simpa [Sp, ix, iT2, hxlt, show ¬((Fintype.card F) ^ ℓ < (Fintype.card F) ^ ℓ - 1) by omega,
          show (Fintype.card F) ^ ℓ ≠ (Fintype.card F) ^ ℓ - 1 by omega] using h2
      exact mul_ne_zero h1' h2'
    · intro x y hxa hxb hxu hya hyb hyu hxy
      have hxlt := (eQ.symm ⟨x, hxa, hxb, hxu⟩).2
      have hylt := (eQ.symm ⟨y, hya, hyb, hyu⟩).2
      have hQpos : 1 ≤ (Fintype.card F) ^ ℓ := by omega
      let ix : Fin ((Fintype.card F) ^ ℓ + 1) := ⟨(eQ.symm ⟨x, hxa, hxb, hxu⟩).1, by omega⟩
      let iy : Fin ((Fintype.card F) ^ ℓ + 1) := ⟨(eQ.symm ⟨y, hya, hyb, hyu⟩).1, by omega⟩
      let iT1 : Fin ((Fintype.card F) ^ ℓ + 1) := ⟨(Fintype.card F) ^ ℓ - 1, by omega⟩
      let iT2 : Fin ((Fintype.card F) ^ ℓ + 1) := ⟨(Fintype.card F) ^ ℓ, Nat.lt_succ_self _⟩
      have hixy : ix ≠ iy := by
        intro h; apply hxy
        have hv : ix.1 = iy.1 := congr_arg Fin.val h
        dsimp only [ix, iy] at hv
        exact congr_arg Subtype.val (eQ.symm.injective (Fin.ext hv))
      have hprod := coord_free_spread_prod (F := F) (ℓ := ℓ) hℓ Sp hSp hixy
      have heven : (-1 : F) ^ ℓ = 1 := by show (-1 : F) ^ (2 * m₀) = 1; rw [pow_mul]; simp
      rw [heven] at hprod
      have hiT1_mem : iT1 ∈ (Finset.univ.erase ix).erase iy := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => by have hv := congr_arg Fin.val h; dsimp only [iT1, iy] at hv; omega,
               fun h => by have hv := congr_arg Fin.val h; dsimp only [iT1, ix] at hv; omega⟩
      have hiT2_mem : iT2 ∈ ((Finset.univ.erase ix).erase iy).erase iT1 := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => by have hv := congr_arg Fin.val h; dsimp only [iT2, iT1] at hv; omega,
               fun h => by have hv := congr_arg Fin.val h; dsimp only [iT2, iy] at hv; omega,
               fun h => by have hv := congr_arg Fin.val h; dsimp only [iT2, ix] at hv; omega⟩
      rw [← Finset.mul_prod_erase _ _ hiT1_mem, ← Finset.mul_prod_erase _ _ hiT2_mem] at hprod
      rw [← hprod, ← mul_assoc (_ / _)]
      congr 1
      · have hs1 : Sp ix = L x := by dsimp only [Sp, ix]; rw [dif_pos hxlt]; simp [Fin.eta]
        have hs2 : Sp iy = L y := by dsimp only [Sp, iy]; rw [dif_pos hylt]; simp [Fin.eta]
        have hsT1 : Sp iT1 = LT1 := by dsimp only [Sp, iT1]; rw [dif_neg (lt_irrefl _), if_pos rfl]
        have hsT2 : Sp iT2 = LT2 := by
          dsimp only [Sp, iT2]
          have hlt1 : ¬((Fintype.card F) ^ ℓ < (Fintype.card F) ^ ℓ - 1) := Nat.not_lt.mpr (Nat.sub_le _ _)
          have hne1 : (Fintype.card F) ^ ℓ ≠ (Fintype.card F) ^ ℓ - 1 :=
            Nat.ne_of_gt (Nat.sub_lt (by omega) Nat.one_pos)
          rw [dif_neg hlt1, if_neg hne1]
        rw [hs1, hs2, hsT1, hsT2, div_mul_div_comm]
      · let S5 : Finset (Fin n) := ((((Finset.univ.erase a).erase b).erase u).erase x).erase y
        let toIdx : ∀ k : Fin n, k ∈ S5 → Fin ((Fintype.card F) ^ ℓ + 1) := fun k hk =>
          let hk' : k ≠ a ∧ k ≠ b ∧ k ≠ u := by
            simp only [S5, Finset.mem_erase, Finset.mem_univ, and_true] at hk
            exact ⟨hk.2.2.2.2, hk.2.2.2.1, hk.2.2.1⟩
          let qk := eQ.symm ⟨k, hk'⟩
          ⟨qk.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le qk.2 (Nat.sub_le _ _))⟩
        change ∏ k ∈ S5, _ = _
        refine Finset.prod_bij toIdx ?_ ?_ ?_ ?_
        · intro k hk
          simp only [S5, Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
          have hklt := (eQ.symm ⟨k, hk.2.2.2.2, hk.2.2.2.1, hk.2.2.1⟩).2
          refine ⟨by intro h; have hv := congr_arg Fin.val h; dsimp only [toIdx, iT2] at hv; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hklt (Nat.sub_le _ _)) hv,
            by intro h; have hv := congr_arg Fin.val h; dsimp only [toIdx, iT1] at hv; exact Nat.ne_of_lt hklt hv,
            by intro h; apply hk.1; have hv := congr_arg Fin.val h; dsimp only [toIdx, iy] at hv
               exact congr_arg Subtype.val (eQ.symm.injective (Fin.ext hv)),
            by intro h; apply hk.2.1; have hv := congr_arg Fin.val h; dsimp only [toIdx, ix] at hv
               exact congr_arg Subtype.val (eQ.symm.injective (Fin.ext hv))⟩
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [S5, Finset.mem_erase, Finset.mem_univ, and_true] at hk₁ hk₂
          have hv := congr_arg Fin.val heq; dsimp only [toIdx] at hv
          exact congr_arg Subtype.val (eQ.symm.injective (Fin.ext hv))
        · intro m hm
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm
          have hmlt : m.1 < (Fintype.card F) ^ ℓ - 1 := by
            have hne1 : m.1 ≠ (Fintype.card F) ^ ℓ := fun h => hm.1 (Fin.ext h)
            have hne2 : m.1 ≠ (Fintype.card F) ^ ℓ - 1 := fun h => hm.2.1 (Fin.ext h)
            exact Nat.lt_of_le_of_ne (Nat.le_pred_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ m.2) hne1)) hne2
          let w := eQ ⟨m.1, hmlt⟩
          refine ⟨w.1, ?_, ?_⟩
          · simp only [S5, Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨fun h => hm.2.2.1 (by
                ext; dsimp only [iy]
                have h' : (⟨y, hya, hyb, hyu⟩ : ιQm1) = w := Subtype.ext h.symm
                have h'' : eQ.symm ⟨y, hya, hyb, hyu⟩ = ⟨m.1, hmlt⟩ := by rw [h']; exact eQ.symm_apply_apply _
                exact (congr_arg Fin.val h'').symm),
              fun h => hm.2.2.2 (by
                ext; dsimp only [ix]
                have h' : (⟨x, hxa, hxb, hxu⟩ : ιQm1) = w := Subtype.ext h.symm
                have h'' : eQ.symm ⟨x, hxa, hxb, hxu⟩ = ⟨m.1, hmlt⟩ := by rw [h']; exact eQ.symm_apply_apply _
                exact (congr_arg Fin.val h'').symm),
              w.2.2.2, w.2.2.1, w.2.1⟩
          · ext; dsimp only [toIdx]; simp [w]
        · intro k hk
          simp only [S5, Finset.mem_erase, Finset.mem_univ, and_true] at hk
          have hlt := (eQ.symm ⟨k, hk.2.2.2.2, hk.2.2.2.1, hk.2.2.1⟩).2
          have hsx : Sp ix = L x := by dsimp only [Sp, ix]; rw [dif_pos hxlt]; simp [Fin.eta]
          have hsy : Sp iy = L y := by dsimp only [Sp, iy]; rw [dif_pos hylt]; simp [Fin.eta]
          have hsk : Sp (toIdx k (by simp only [S5, Finset.mem_erase, Finset.mem_univ, and_true]; exact hk)) = L k := by
            dsimp only [Sp, toIdx]; rw [dif_pos hlt]; simp [Fin.eta]
          rw [hdet_rel x k, hdet_rel y k, hsx, hsy, hsk]
          exact mul_div_mul_left _ _ hM_det
  let T : Fin n → Fin n → Fin n → Fin n → F := fun a b u x =>
    if h : a ≠ b ∧ a ≠ u ∧ b ≠ u then (Classical.choose (hex_T a b u h.1 h.2.1 h.2.2)) x else 1
  have hT_ne : ∀ a b u x, a ≠ b → a ≠ u → a ≠ x → b ≠ u → b ≠ x → u ≠ x → T a b u x ≠ 0 := by
    intro a b u x hab hau hax hbu hbx hux
    dsimp only [T]; rw [dif_pos ⟨hab, hau, hbu⟩]
    exact (Classical.choose_spec (hex_T a b u hab hau hbu)).1 x hax.symm hbx.symm hux.symm
  have hT_spread : ∀ a b u x y,
      a ≠ b → a ≠ u → a ≠ x → a ≠ y → b ≠ u → b ≠ x → b ≠ y → u ≠ x → u ≠ y → x ≠ y →
      (T a b u x / T a b u y) *
        ∏ k ∈ ((((Finset.univ.erase a).erase b).erase u).erase x).erase y,
          ((concat5Cols (B a) (B b) (B u) (B x) (B k)).det /
           (concat5Cols (B a) (B b) (B u) (B y) (B k)).det) = 1 := by
    intro a b u x y hab hau hax hay hbu hbx hby hux huy hxy
    dsimp only [T]; rw [dif_pos ⟨hab, hau, hbu⟩, dif_pos ⟨hab, hau, hbu⟩]
    exact (Classical.choose_spec (hex_T a b u hab hau hbu)).2 x y hax.symm hbx.symm hux.symm hay.symm hby.symm huy.symm hxy
  let c : Fin n → Fin n → Fin n → Fin n → Fin n → F :=
    fun a b u x y => (concat5Cols (B a) (B b) (B u) (B x) (B y)).det
  have hc_symm : ∀ a b u x y : Fin n, c a b u x y = c a b x u y ∧ c a b u x y = c a b u y x :=
    fun a b u x y => ⟨(det_concat5Cols_swap23 (B a) (B b) (B u) (B x) (B y)).symm,
                      (det_concat5Cols_swap34 (B a) (B b) (B u) (B x) (B y)).symm⟩
  have hc_ne : ∀ a b u x y : Fin n,
      a ≠ b → a ≠ u → a ≠ x → a ≠ y → b ≠ u → b ≠ x → b ≠ y → u ≠ x → u ≠ y → x ≠ y →
      c a b u x y ≠ 0 := hmds
  have hcoc : ∀ a b u x y : Fin n,
      a ≠ b → a ≠ u → a ≠ x → a ≠ y → b ≠ u → b ≠ x → b ≠ y → u ≠ x → u ≠ y → x ≠ y →
      T a b u x * T a b x y * T a b y u = T a b u y * T a b y x * T a b x u :=
    fun a b u x y hab hau hax hay hbu hbx hby hux huy hxy =>
      additive_segre_cocycle_d6 c hc_symm hc_ne T hT_ne
        (fun a b u x y hab hau hax hay hbu hbx hby hux huy hxy => by
          convert hT_spread a b u x y hab hau hax hay hbu hbx hby hux huy hxy)
        hab hau hax hay hbu hbx hby hux huy hxy
  exact ⟨T, hT_ne, hcoc, fun a b c₀ hab hac₀ hbc₀ u x hua hxa hub hxb hux => by
    have h := additive_segre_symmetric_d6 T hT_ne hcoc a b c₀ hab hac₀ hbc₀ u x hua hxa hub hxb hux
    dsimp only at h ⊢; split_ifs at h ⊢ <;> exact h⟩

end CoordFreeAndTangents

/-! ### Part (c): Exterior Bivector Characterization and Pl\"ucker Non-Constancy -/

section SymplecticBivectors

variable {F : Type*} [Field F] [Fintype F]

/-- Standard `2 × 2` symplectic matrix `J₂ = [[0, 1], [-1, 0]]`. -/
def J2 (F : Type*) [Field F] : Matrix (Fin 2) (Fin 2) F :=
  !![0, 1; -1, 0]

omit [Fintype F] in
/-- Key `2 × 2` identity: `J₂ * Aᵀ * (-J₂) = (det A) • A⁻¹` (equivalently `A * J₂ * Aᵀ * (-J₂) = det A • I`). -/
lemma symp_mul_transpose_mul_negJ2 (A : Matrix (Fin 2) (Fin 2) F) :
    J2 F * Aᵀ * (-J2 F) = Matrix.adjugate A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J2, Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

omit [Fintype F] in
/-- For invertible `A ∈ GL_2(F)`, `J₂ * Aᵀ * (-J₂) = (det A) • A⁻¹`. -/
lemma symp_mul_transpose_mul_negJ2_inv {A : Matrix (Fin 2) (Fin 2) F} (hA : A.det ≠ 0) :
    J2 F * Aᵀ * (-J2 F) = A.det • A⁻¹ := by
  rw [symp_mul_transpose_mul_negJ2, Matrix.inv_def, smul_smul,
    Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.mpr hA), one_smul]

omit [Fintype F] in
/-- **Theorem 4(c) (`thm:moore`, Off-Diagonal Symplectic Equation Eq. (18))**:
If `∑_{j ∈ S} A_{j, a} * J₂ * A_{j, b}ᵀ = 0` with `A_{j, b} ∈ GL_2(F)`, then
`∑_{j ∈ S} det(A_{j, b}) • (A_{j, a} * A_{j, b}⁻¹) = 0`. -/
theorem offdiag_symplectic_eq {ι : Type*} (S : Finset ι)
    (Aa Ab : ι → Matrix (Fin 2) (Fin 2) F)
    (hAb : ∀ j ∈ S, (Ab j).det ≠ 0)
    (hsymp : ∑ j ∈ S, Aa j * J2 F * (Ab j)ᵀ = 0) :
    ∑ j ∈ S, (Ab j).det • (Aa j * (Ab j)⁻¹) = 0 := by
  have h1 := congr_arg (· * (-J2 F)) hsymp
  rw [Matrix.zero_mul, Finset.sum_mul] at h1
  rw [← h1]
  apply Finset.sum_congr rfl
  intro j hj
  calc (Ab j).det • (Aa j * (Ab j)⁻¹)
      = Aa j * ((Ab j).det • (Ab j)⁻¹) := by rw [Matrix.mul_smul]
    _ = Aa j * (J2 F * (Ab j)ᵀ * (-J2 F)) := by rw [symp_mul_transpose_mul_negJ2_inv (hAb j hj)]
    _ = Aa j * J2 F * (Ab j)ᵀ * (-J2 F) := by simp [Matrix.mul_assoc]

/-- Sum of all matrices in a complete `2 × 2` spread set over `F` is `0`. -/
theorem complete_spread_sum_zero
    (𝒮 : Finset (Matrix (Fin 2) (Fin 2) F))
    (hcard : 𝒮.card = (Fintype.card F) ^ 2)
    (hspread : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, X ≠ Y → (X - Y).det ≠ 0) :
    ∑ X ∈ 𝒮, X = 0 := by
  -- For every nonzero v ∈ F², X ↦ X.mulVec v is a bijection 𝒮 → F², so (∑ X) v = ∑ w ∈ F², w = 0
  have hmv : ∀ v : Fin 2 → F, (∑ X ∈ 𝒮, X).mulVec v = 0 := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hinj : Set.InjOn (fun X : Matrix (Fin 2) (Fin 2) F => X.mulVec v) ↑𝒮 := by
        intro X hX Y hY heq
        dsimp only at heq
        by_contra hne
        have hdet := hspread X hX Y hY hne
        have h0 : (X - Y).mulVec v = 0 := by rw [Matrix.sub_mulVec, heq, sub_self]
        exact hv (by
          have hinv := congr_arg (X - Y)⁻¹.mulVec h0
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
            Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
          exact hinv)
      have himg : 𝒮.image (fun X => X.mulVec v) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin]
      have hsum_eq : (∑ X ∈ 𝒮, X).mulVec v = ∑ w : Fin 2 → F, w := by
        calc (∑ X ∈ 𝒮, X).mulVec v
            = ∑ X ∈ 𝒮, X.mulVec v := by
              ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.sum_comm]
          _ = ∑ w ∈ 𝒮.image (fun X => X.mulVec v), w := (Finset.sum_image (f := id) hinj).symm
          _ = ∑ w : Fin 2 → F, w := by rw [himg]
      rw [hsum_eq]
      ext i
      simp only [Finset.sum_apply, Pi.zero_apply]
      have hcard_other : ∑ w : Fin 2 → F, w i = (Fintype.card F : F) * ∑ a : F, a := by
        let j : Fin 2 := if i = 0 then 1 else 0
        have hij : i ≠ j := by fin_cases i <;> simp [j]
        let e : F × F ≃ (Fin 2 → F) :=
          { toFun := fun p k => if k = i then p.1 else p.2
            invFun := fun w => (w i, w j)
            left_inv := fun p => by ext <;> simp [hij.symm]
            right_inv := fun w => by ext k; fin_cases i <;> fin_cases k <;> simp [j] }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp [e, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.mul_sum]
      rw [hcard_other]
      have hchar0 : (Fintype.card F : F) = 0 := by
        set p := ringChar F
        obtain ⟨n, hc⟩ := FiniteField.card F p
        rw [hc.2]; push_cast
        rw [CharP.cast_eq_zero F p, zero_pow (PNat.ne_zero n)]
      rw [hchar0, zero_mul]
  ext i j
  have := congr_fun (hmv (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

/-- **Theorem 4(c) (`thm:moore`, Pl\"ucker Non-Constancy at `d = 5, n = Q + 2`)**:
If `{X_j : j ∈ S}` together with `0` and one missing invertible matrix `M` forms a complete
`2 × 2` spread set over `F`, and `∑_{j ∈ S} c_j • X_j = 0`, then `c_j` cannot be a nonzero
constant across `j ∈ S`. -/
theorem d5_plucker_nonconstant
    {ι : Type*} (S : Finset ι)
    (X : ι → Matrix (Fin 2) (Fin 2) F)
    (M : Matrix (Fin 2) (Fin 2) F)
    (hM_ne : M ≠ 0)
    (hX_inj : Set.InjOn X ↑S)
    (h0_not : (0 : Matrix (Fin 2) (Fin 2) F) ∉ S.image X)
    (hM_not : M ∉ insert (0 : Matrix (Fin 2) (Fin 2) F) (S.image X))
    (hcard : (insert M (insert 0 (S.image X))).card = (Fintype.card F) ^ 2)
    (hspread : ∀ A ∈ insert M (insert 0 (S.image X)),
      ∀ B ∈ insert M (insert 0 (S.image X)), A ≠ B → (A - B).det ≠ 0)
    (c : ι → F) (c₀ : F) (hc₀ : c₀ ≠ 0)
    (hconst : ∀ j ∈ S, c j = c₀) :
    ∑ j ∈ S, c j • X j ≠ 0 := by
  have hsum_all := complete_spread_sum_zero (insert M (insert 0 (S.image X))) hcard hspread
  rw [Finset.sum_insert hM_not, Finset.sum_insert h0_not, zero_add, Finset.sum_image hX_inj] at hsum_all
  have hsumX : ∑ j ∈ S, X j = -M := eq_neg_of_add_eq_zero_right hsum_all
  intro hzero
  have h1 : c₀ • ∑ j ∈ S, X j = 0 := by
    rw [Finset.smul_sum]
    rw [← hzero]
    exact Finset.sum_congr rfl (fun j hj => by rw [hconst j hj])
  rw [hsumX, smul_neg, neg_eq_zero] at h1
  have h2 := congr_arg (c₀⁻¹ • ·) h1
  rw [smul_smul, inv_mul_cancel₀ hc₀, one_smul, smul_zero] at h2
  exact hM_ne h2

/-- The `i`-th coordinate `F`-symplectic alternating 2-form `Ω_i(u, v) = u_{i,1} v_{i,2} - u_{i,2} v_{i,1}`
on an `F`-submodule `C ≤ (Fin n → F × F)` (representing the decomposable bivector
`Ω_i = u_i ∧ v_i ∈ ⋀²_F V_q` via `⋀²_F V_q ≃ Alt_F(C × C, F)`). -/
def coordSympForm {F : Type*} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F × F)) (i : Fin n) :
    AlternatingMap F C F (Fin 2) :=
  { toFun := fun v => ((v 0).1 i).1 * ((v 1).1 i).2 - ((v 0).1 i).2 * ((v 1).1 i).1
    map_update_add' := fun m k x y => by
      fin_cases k <;> simp [Function.update_self, Function.update_of_ne] <;> ring
    map_update_smul' := fun m k a x => by
      fin_cases k <;> simp [Function.update_self, Function.update_of_ne] <;> ring
    map_eq_zero_of_eq' := fun v a b h hab => by
      have h01 : v 0 = v 1 := by
        fin_cases a <;> fin_cases b <;> simp at hab h ⊢
        · exact h
        · exact h.symm
      rw [h01]; ring }

/-- The `i`-th coordinate trace-symplectic alternating 2-form
`ω_i(u, v) = Tr_{F/𝔽_p}(u_{i,1} v_{i,2} - u_{i,2} v_{i,1})` on an additive (`𝔽_p`-linear)
code `C ≤ (Fin n → F × F)` (representing `Ω_i ∈ ⋀²_{𝔽_p} V` via `⋀²_{𝔽_p} V ≃ Alt_{𝔽_p}(C × C, 𝔽_p)`). -/
noncomputable def coordTraceSympForm {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {n : ℕ}
    (C : Submodule (ZMod p) (Fin n → F × F)) (i : Fin n) :
    AlternatingMap (ZMod p) C (ZMod p) (Fin 2) :=
  { toFun := fun v =>
      Algebra.trace (ZMod p) F (((v 0).1 i).1 * ((v 1).1 i).2 - ((v 0).1 i).2 * ((v 1).1 i).1)
    map_update_add' := fun m k x y => by
      have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
      fin_cases k
      · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
          Submodule.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul]
        rw [← map_add]; congr 1; ring
      · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne Fin.zero_ne_one,
          Submodule.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add]
        rw [← map_add]; congr 1; ring
    map_update_smul' := fun m k a x => by
      have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
      fin_cases k
      · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
          Submodule.coe_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]
        rw [smul_mul_assoc, smul_mul_assoc, ← smul_sub, map_smul]; rfl
      · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne Fin.zero_ne_one,
          Submodule.coe_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]
        rw [mul_smul_comm, mul_smul_comm, ← smul_sub, map_smul]; rfl
    map_eq_zero_of_eq' := fun v a b h hab => by
      have h01 : v 0 = v 1 := by
        fin_cases a <;> fin_cases b <;> simp at hab h ⊢
        · exact h
        · exact h.symm
      rw [h01, mul_comm ((v 1).1 i).2, sub_self, map_zero] }

private lemma altMap_finset_sum_apply {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N]
    (s : Finset κ) (f : κ → AlternatingMap R M N ι) (v : ι → M) :
    (∑ k ∈ s, f k) v = ∑ k ∈ s, f k v := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, AlternatingMap.add_apply, ih]

/-- **Theorem 4(c) (`thm:moore`, Exterior Bivector Characterization of Trace-Symplectic Self-Orthogonality)**:
For any additive (`𝔽_p`-linear) code `C ≤ (Fin n → F × F)`, trace-symplectic self-orthogonality
`C ⊆ C^⊥` (`∀ u v ∈ C, ∑_i Tr_{F/𝔽_p}(u_{i,1} v_{i,2} - u_{i,2} v_{i,1}) = 0`) is equivalent to
`∑_{i : Fin n} Ω_i = 0` in `AlternatingMap (ZMod p) C (ZMod p) (Fin 2) ≅ ⋀²_{𝔽_p} V`. -/
theorem trace_symplectic_iff_bivector_sum_zero {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {n : ℕ}
    (C : Submodule (ZMod p) (Fin n → F × F)) :
    (∀ u v : C, ∑ i : Fin n, Algebra.trace (ZMod p) F
      ((u.1 i).1 * (v.1 i).2 - (u.1 i).2 * (v.1 i).1) = 0) ↔
    (∑ i : Fin n, coordTraceSympForm C i) = 0 := by
  constructor
  · intro h
    ext v
    rw [altMap_finset_sum_apply]
    exact h (v 0) (v 1)
  · intro h u v
    have h0 := congr_arg (fun f : AlternatingMap (ZMod p) C (ZMod p) (Fin 2) => f ![u, v]) h
    rw [altMap_finset_sum_apply] at h0
    simpa [coordTraceSympForm] using h0

/-- **Theorem 4(c) (`thm:moore`, `𝔽_q`-Linear Untracing Step)**:
When `C ≤ (Fin n → F × F)` is `F`-linear (with `F` a finite field of characteristic `p = ringChar F`),
trace-symplectic self-orthogonality `C ⊆ C^⊥` implies the untraced `F`-symplectic condition
`∀ u v ∈ C, ∑_i (u_{i,1} v_{i,2} - u_{i,2} v_{i,1}) = 0`, which is equivalent to
`∑_{i : Fin n} Ω_i = 0` in `AlternatingMap F C F (Fin 2) ≅ ⋀²_F V_q` with decomposable
`Ω_i = coordSympForm C i`. -/
theorem fq_linear_untrace_symplectic {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod (ringChar F)) F] {n : ℕ}
    (C : Submodule F (Fin n → F × F)) :
    (∀ u v : C, ∑ i : Fin n, Algebra.trace (ZMod (ringChar F)) F
      ((u.1 i).1 * (v.1 i).2 - (u.1 i).2 * (v.1 i).1) = 0) ↔
    (∑ i : Fin n, coordSympForm C i) = 0 := by
  constructor
  · intro htr
    ext w
    rw [altMap_finset_sum_apply]
    simp only [coordSympForm, AlternatingMap.coe_mk, MultilinearMap.coe_mk]
    change (∑ i : Fin n, (((w 0).1 i).1 * ((w 1).1 i).2 - ((w 0).1 i).2 * ((w 1).1 i).1)) = 0
    set s : F := ∑ i : Fin n, (((w 0).1 i).1 * ((w 1).1 i).2 - ((w 0).1 i).2 * ((w 1).1 i).1)
    by_contra hs
    obtain ⟨lam, hlam⟩ := FiniteField.trace_to_zmod_nondegenerate F hs
    have h0 := htr (lam • w 0) (w 1)
    have hlin : ∑ i : Fin n, Algebra.trace (ZMod (ringChar F)) F
        (((lam • w 0).1 i).1 * ((w 1).1 i).2 - ((lam • w 0).1 i).2 * ((w 1).1 i).1) =
        Algebra.trace (ZMod (ringChar F)) F (s * lam) := by
      rw [← map_sum]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Submodule.coe_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hlin] at h0
    exact hlam h0
  · intro h u v
    have h0 := congr_arg (fun f : AlternatingMap F C F (Fin 2) => f ![u, v]) h
    rw [altMap_finset_sum_apply] at h0
    simp only [coordSympForm, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    change ∑ i : Fin n, Algebra.trace (ZMod (ringChar F)) F
      ((u.1 i).1 * (v.1 i).2 - (u.1 i).2 * (v.1 i).1) = 0
    rw [← map_sum]
    have h0' : ∑ i : Fin n, ((u.1 i).1 * (v.1 i).2 - (u.1 i).2 * (v.1 i).1) = 0 := h0
    rw [h0', map_zero]

omit [Fintype F] in
/-- **Theorem 4(c) (`thm:moore`, Pl\"ucker Linear Relation)**:
Given a linear functional `L : E → F` (modeling wedging with `⋀_{i ∈ A} Ω_i` into top degree)
such that `∑_{j : Fin n} Ω_j = 0` and `L (Ω_i) = 0` for `i ∈ A`, we have
`∑_{j ∉ A} L (Ω_j) = 0`. -/
theorem plucker_linear_relation
    {E : Type*} [AddCommGroup E] [Module F E]
    {n : ℕ} (Ω : Fin n → E) (hsum : ∑ j : Fin n, Ω j = 0)
    (A : Finset (Fin n)) (L : E →ₗ[F] F) (hA : ∀ i ∈ A, L (Ω i) = 0) :
    ∑ j ∈ Finset.univ \ A, L (Ω j) = 0 := by
  have h0 : ∑ j : Fin n, L (Ω j) = 0 := by
    rw [← map_sum, hsum, map_zero]
  rw [← Finset.sum_sdiff (Finset.subset_univ A), Finset.sum_eq_zero hA, add_zero] at h0
  exact h0

/-- **Theorem 4(c) (`thm:moore`, End-to-End Pl\"ucker Non-Constancy for `𝔽_q`-Linear `[[Q+2, Q-6, 5]]_q` Codes)**:
Given any `𝔽_q`-linear `[[Q + 2, Q - 6, 5]]_q` stabilizer code (`Q = |F|^2`, represented by
`Q + 2` column blocks `B_k ∈ M_{8 × 2}(F)` with every 4 direct and `∑_k B_k * J₂ * B_kᵀ = 0`),
for every `4` distinct indices `b₀, b₁, b₂, b₃ ∈ Fin (Q + 2)`, the `Q - 2` Pl\"ucker scalars
`c(b₀, b₁, b₂, j) = det(concat4Cols (B b₀) (B b₁) (B b₂) (B j))` (`j ∉ {b₀, b₁, b₂, b₃}`)
are NEVER constant in `j`! -/
theorem fq_linear_d5_plucker_nonconstant
    (B : Fin ((Fintype.card F) ^ 2 + 2) → Matrix (Fin 8) (Fin 2) F)
    (hmds : ∀ a b x y, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y →
      (concat4Cols (ℓ := 2) (B a) (B b) (B x) (B y)).det ≠ 0)
    (hsymp : ∑ k : Fin ((Fintype.card F) ^ 2 + 2), B k * J2 F * (B k)ᵀ = 0)
    (b₀ b₁ b₂ b₃ : Fin ((Fintype.card F) ^ 2 + 2))
    (h01 : b₀ ≠ b₁) (h02 : b₀ ≠ b₂) (h03 : b₀ ≠ b₃)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) :
    ¬∃ c₀ : F, ∀ j : Fin ((Fintype.card F) ^ 2 + 2),
      j ≠ b₀ → j ≠ b₁ → j ≠ b₂ → j ≠ b₃ →
      (concat4Cols (ℓ := 2) (B b₀) (B b₁) (B b₂) (B j)).det = c₀ := by
  let n := (Fintype.card F) ^ 2 + 2
  have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hQ4 : 4 ≤ (Fintype.card F) ^ 2 := by nlinarith
  -- Change basis by M⁻¹ where M = concat4Cols (B b₀) (B b₁) (B b₂) (B b₃)
  let M : Matrix (Fin 8) (Fin 8) F := concat4Cols (ℓ := 2) (B b₀) (B b₁) (B b₂) (B b₃)
  have hM_det : M.det ≠ 0 := hmds b₀ b₁ b₂ b₃ h01 h02 h03 h12 h13 h23
  obtain ⟨M_inv, hM_inv, hM_inv_det⟩ : ∃ M_inv : Matrix (Fin 8) (Fin 8) F,
      M_inv * M = 1 ∧ M_inv.det = (M.det)⁻¹ :=
    ⟨M⁻¹, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det),
      by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']⟩
  let B' : Fin n → Matrix (Fin 8) (Fin 2) F := fun k => M_inv * B k
  let A2 : Fin n → Matrix (Fin 2) (Fin 2) F := fun k => Matrix.of fun r c => B' k ⟨r.1 + 4, by omega⟩ c
  let A3 : Fin n → Matrix (Fin 2) (Fin 2) F := fun k => Matrix.of fun r c => B' k ⟨r.1 + 6, by omega⟩ c
  let L : Fin n → Matrix (Fin 4) (Fin 2) F := fun k => Matrix.of fun r c => B' k ⟨r.1 + 4, by omega⟩ c
  let U : Fin n → Matrix (Fin 4) (Fin 2) F := fun k => Matrix.of fun r c => B' k ⟨r.1, by omega⟩ c
  have hB'0 : B' b₀ = Matrix.of fun r c => if r.1 = c.1 then (1 : F) else 0 := by
    ext r c; have hcol := congr_fun (congr_fun hM_inv r) ⟨c.1, by omega⟩
    have h1 : (M_inv * M) r ⟨c.1, by omega⟩ = B' b₀ r c := by
      simp only [B', Matrix.mul_apply, M, concat4Cols, Matrix.of_apply, c.2, ↓reduceDIte]
    simp [← h1, hcol, Matrix.one_apply, Fin.ext_iff]
  have hB'1 : B' b₁ = Matrix.of fun r c => if r.1 = c.1 + 2 then (1 : F) else 0 := by
    ext r c; have hcol := congr_fun (congr_fun hM_inv r) ⟨c.1 + 2, by omega⟩
    have h1 : (M_inv * M) r ⟨c.1 + 2, by omega⟩ = B' b₁ r c := by
      simp only [B', Matrix.mul_apply, M, concat4Cols, Matrix.of_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hsub : (⟨c.1 + 2 - 2, by omega⟩ : Fin 2) = c := Fin.ext (by dsimp; omega)
      simp only [show ¬(c.1 + 2 < 2) by omega, show c.1 + 2 < 2 * 2 by omega, ↓reduceDIte, hsub]
    simp [← h1, hcol, Matrix.one_apply, Fin.ext_iff]
  have hB'2 : B' b₂ = Matrix.of fun r c => if r.1 = c.1 + 4 then (1 : F) else 0 := by
    ext r c; have hcol := congr_fun (congr_fun hM_inv r) ⟨c.1 + 4, by omega⟩
    have h1 : (M_inv * M) r ⟨c.1 + 4, by omega⟩ = B' b₂ r c := by
      simp only [B', Matrix.mul_apply, M, concat4Cols, Matrix.of_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hsub : (⟨c.1 + 4 - 2 * 2, by omega⟩ : Fin 2) = c := Fin.ext (by dsimp; omega)
      simp only [show ¬(c.1 + 4 < 2) by omega, show ¬(c.1 + 4 < 2 * 2) by omega,
        show c.1 + 4 < 3 * 2 by omega, ↓reduceDIte, hsub]
    simp [← h1, hcol, Matrix.one_apply, Fin.ext_iff]
  have hB'3 : B' b₃ = Matrix.of fun r c => if r.1 = c.1 + 6 then (1 : F) else 0 := by
    ext r c; have hcol := congr_fun (congr_fun hM_inv r) ⟨c.1 + 6, by omega⟩
    have h1 : (M_inv * M) r ⟨c.1 + 6, by omega⟩ = B' b₃ r c := by
      simp only [B', Matrix.mul_apply, M, concat4Cols, Matrix.of_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hsub : (⟨c.1 + 6 - 3 * 2, by omega⟩ : Fin 2) = c := Fin.ext (by dsimp; omega)
      simp only [show ¬(c.1 + 6 < 2) by omega, show ¬(c.1 + 6 < 2 * 2) by omega,
        show ¬(c.1 + 6 < 3 * 2) by omega, ↓reduceDIte, hsub]
    simp [← h1, hcol, Matrix.one_apply, Fin.ext_iff]
  have hB'_split : ∀ k, B' k = Matrix.of fun r c =>
      if h : r.1 < 4 then U k ⟨r.1, h⟩ c else L k ⟨r.1 - 4, by omega⟩ c := by
    intro k; ext r c
    by_cases h : r.1 < 4
    · simp [U, h]
    · simp [L, h, show r.1 - 4 + 4 = r.1 by omega]
  have hdet_rel : ∀ x y : Fin n,
      (concat4Cols (ℓ := 2) (B b₀) (B b₁) (B x) (B y)).det = M.det * (concatCols (ℓ := 2) (L x) (L y)).det := by
    intro x y
    have h1 : (concat4Cols (ℓ := 2) (B' b₀) (B' b₁) (B' x) (B' y)).det = (concatCols (ℓ := 2) (L x) (L y)).det := by
      have hmat : concat4Cols (ℓ := 2) (B' b₀) (B' b₁) (B' x) (B' y) =
          concat4Cols (ℓ := 2) (Matrix.of fun r c => if r.1 = c.1 then (1 : F) else 0)
            (Matrix.of fun r c => if r.1 = c.1 + 2 then (1 : F) else 0)
            (Matrix.of fun r c => if h : r.1 < 4 then U x ⟨r.1, h⟩ c else L x ⟨r.1 - 4, by omega⟩ c)
            (Matrix.of fun r c => if h : r.1 < 4 then U y ⟨r.1, h⟩ c else L y ⟨r.1 - 4, by omega⟩ c) := by
        rw [hB'0, hB'1, hB'_split x, hB'_split y]
      rw [hmat]
      exact det_concat4Cols_left_id (ℓ := 2) (U x) (U y) (L x) (L y)
    have h2 : concat4Cols (ℓ := 2) (B' b₀) (B' b₁) (B' x) (B' y) =
        M_inv * concat4Cols (ℓ := 2) (B b₀) (B b₁) (B x) (B y) :=
      (mul_concat4Cols (ℓ := 2) M_inv (B b₀) (B b₁) (B x) (B y)).symm
    rw [h2, Matrix.det_mul, hM_inv_det] at h1
    calc (concat4Cols (ℓ := 2) (B b₀) (B b₁) (B x) (B y)).det
        = M.det * ((M.det)⁻¹ * (concat4Cols (ℓ := 2) (B b₀) (B b₁) (B x) (B y)).det) := by
          rw [← mul_assoc M.det, mul_inv_cancel₀ hM_det, one_mul]
      _ = M.det * (concatCols (ℓ := 2) (L x) (L y)).det := by rw [h1]
  -- Compute det(concatCols (L b₂) (L j)) = det(A3 j) and det(concatCols (L b₃) (L j)) = det(A2 j)!
  have hdet_b2 : ∀ j : Fin n, (concatCols (ℓ := 2) (L b₂) (L j)).det = (A3 j).det := by
    intro j
    have hLb2 : L b₂ = Matrix.of fun r c => if r.1 = c.1 then (1 : F) else 0 := by
      ext r c; simp only [L, hB'2, Matrix.of_apply]; simp [show r.1 + 4 = c.1 + 4 ↔ r.1 = c.1 by omega]
    let e4 : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
      { toFun := fun i => if h : i.1 < 2 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 2, by omega⟩
        invFun := fun s => match s with | Sum.inl i => ⟨i.1, by omega⟩ | Sum.inr i => ⟨i.1 + 2, by omega⟩
        left_inv := fun i => by by_cases h : i.1 < 2 <;> simp [h] <;> ext <;> dsimp <;> omega
        right_inv := fun s => by rcases s with i | i; simp [i.2]; simp [show ¬(i.1 + 2 < 2) by omega] }
    rw [← Matrix.det_reindex_self e4 (concatCols (ℓ := 2) (L b₂) (L j))]
    have hblk : Matrix.reindex e4 e4 (concatCols (ℓ := 2) (L b₂) (L j)) =
        Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) F) (A2 j) 0 (A3 j) := by
      ext a b; rcases a with i | i <;> rcases b with k | k
      · dsimp [e4, concatCols]; rw [dif_pos k.2, hLb2]; simp [Matrix.one_apply, Fin.ext_iff]
      · simp [e4, concatCols, L, A2, show k.1 + 2 - 2 = k.1 by omega]
      · dsimp [e4, concatCols]; rw [dif_pos k.2, hLb2]; simp [show ¬(i.1 + 2 = k.1) by omega]
      · simp [e4, concatCols, L, A3, show k.1 + 2 - 2 = k.1 by omega, show i.1 + 2 + 4 = i.1 + 6 by omega]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  -- Off-diagonal symplectic block (rows 4..5, cols 6..7) of M_inv * (∑ B_k J2 B_kᵀ) * M_invᵀ = 0:
  let S : Finset (Fin n) := Finset.univ \ ({b₀, b₁, b₂, b₃} : Finset (Fin n))
  have hS_symp : ∑ j ∈ S, A2 j * J2 F * (A3 j)ᵀ = 0 := by
    have hB'symp : ∑ k : Fin n, B' k * J2 F * (B' k)ᵀ = 0 := by
      have h1 : ∑ k : Fin n, B' k * J2 F * (B' k)ᵀ =
          M_inv * (∑ k : Fin n, B k * J2 F * (B k)ᵀ) * M_invᵀ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by simp only [B', Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h1, hsymp, Matrix.mul_zero, Matrix.zero_mul]
    ext r c
    have h0 := congr_fun (congr_fun hB'symp ⟨r.1 + 4, by omega⟩) ⟨c.1 + 6, by omega⟩
    simp only [Matrix.sum_apply, Matrix.zero_apply] at h0 ⊢
    rw [← h0, ← Finset.sum_sdiff (Finset.subset_univ ({b₀, b₁, b₂, b₃} : Finset (Fin n)))]
    have h4zero : ∑ k ∈ ({b₀, b₁, b₂, b₃} : Finset (Fin n)),
        (B' k * J2 F * (B' k)ᵀ) ⟨r.1 + 4, by omega⟩ ⟨c.1 + 6, by omega⟩ = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · simp [hB'0, Matrix.mul_apply, Fin.sum_univ_two, show ¬(r.1 + 4 = 0) by omega, show ¬(r.1 + 4 = 1) by omega]
      · simp [hB'1, Matrix.mul_apply, Fin.sum_univ_two, show ¬(r.1 + 4 = 2) by omega, show ¬(r.1 + 4 = 3) by omega]
      · simp [hB'2, Matrix.mul_apply, Fin.sum_univ_two, show ¬(c.1 + 6 = 4) by omega, show ¬(c.1 + 6 = 5) by omega]
      · simp [hB'3, Matrix.mul_apply, Fin.sum_univ_two]; fin_cases r <;> simp
    rw [h4zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => by simp only [A2, A3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  -- Every j ∈ S has A3 j invertible (since det(A3 j) = det(concatCols (L b₂) (L j)) ≠ 0)
  have hA3_det : ∀ j ∈ S, (A3 j).det ≠ 0 := by
    intro j hj
    have hj' : j ≠ b₀ ∧ j ≠ b₁ ∧ j ≠ b₂ ∧ j ≠ b₃ := by
      have := (Finset.mem_sdiff.mp hj).2; simp at this; exact this
    have h1 := hmds b₀ b₁ b₂ j h01 h02 hj'.1.symm h12 hj'.2.1.symm hj'.2.2.1.symm
    rw [hdet_rel b₂ j, hdet_b2 j] at h1
    exact right_ne_zero_of_mul h1
  -- Apply offdiag_symplectic_eq: ∑_{j ∈ S} det(A3 j) • (A2 j * (A3 j)⁻¹) = 0!
  have hoff := offdiag_symplectic_eq S A2 A3 hA3_det hS_symp
  let X : Fin n → Matrix (Fin 2) (Fin 2) F := fun j => A2 j * (A3 j)⁻¹
  -- Every j ∈ S has det(X j) ≠ 0 and for j₁ ≠ j₂ in S, det(X j₁ - X j₂) ≠ 0!
  have hX_det : ∀ j ∈ S, (X j).det ≠ 0 := by
    intro j hj
    have hj' : j ≠ b₀ ∧ j ≠ b₁ ∧ j ≠ b₂ ∧ j ≠ b₃ := by
      have := (Finset.mem_sdiff.mp hj).2; simp at this; exact this
    have hA2_ne : (A2 j).det ≠ 0 := by
      have h1 := hmds b₀ b₁ b₃ j h01 h03 hj'.1.symm h13 hj'.2.1.symm hj'.2.2.2.symm
      rw [hdet_rel b₃ j] at h1
      have hdet_01 : ∀ (P Q : Matrix (Fin 2) (Fin 2) F),
          (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) F) P 1 Q).det = P.det := by
        intro P Q
        have hswap : Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) F) P 1 Q =
            (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) F) Q 0 P).submatrix (Equiv.sumComm (Fin 2) (Fin 2)) id := by
          ext a b; rcases a with i | i <;> rcases b with k | k <;> simp
        have hsign : Equiv.Perm.sign (Equiv.sumComm (Fin 2) (Fin 2)) = 1 := by decide
        rw [hswap, Matrix.det_permute, hsign]
        simp [Matrix.det_fromBlocks_zero₂₁]
      have hLb3 : (concatCols (ℓ := 2) (L b₃) (L j)).det = (A2 j).det := by
        have hLb3' : L b₃ = Matrix.of fun r c => if r.1 = c.1 + 2 then (1 : F) else 0 := by
          ext r c; simp only [L, hB'3, Matrix.of_apply]; simp [show r.1 + 4 = c.1 + 6 ↔ r.1 = c.1 + 2 by omega]
        let e4 : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
          { toFun := fun i => if h : i.1 < 2 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 2, by omega⟩
            invFun := fun s => match s with | Sum.inl i => ⟨i.1, by omega⟩ | Sum.inr i => ⟨i.1 + 2, by omega⟩
            left_inv := fun i => by by_cases h : i.1 < 2 <;> simp [h] <;> ext <;> dsimp <;> omega
            right_inv := fun s => by rcases s with i | i; simp [i.2]; simp [show ¬(i.1 + 2 < 2) by omega] }
        rw [← Matrix.det_reindex_self e4 (concatCols (ℓ := 2) (L b₃) (L j))]
        have hblk : Matrix.reindex e4 e4 (concatCols (ℓ := 2) (L b₃) (L j)) =
            Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) F) (A2 j) (1 : Matrix (Fin 2) (Fin 2) F) (A3 j) := by
          ext a b; rcases a with i | i <;> rcases b with k | k
          · dsimp [e4, concatCols]; rw [dif_pos k.2, hLb3']; simp [show ¬(i.1 = k.1 + 2) by omega]
          · simp [e4, concatCols, L, A2, show k.1 + 2 - 2 = k.1 by omega]
          · dsimp [e4, concatCols]; rw [dif_pos k.2, hLb3']; simp [Matrix.one_apply, Fin.ext_iff]
          · simp [e4, concatCols, L, A3, show k.1 + 2 - 2 = k.1 by omega, show i.1 + 2 + 4 = i.1 + 6 by omega]
        rw [hblk, hdet_01]
      rw [hLb3] at h1; exact right_ne_zero_of_mul h1
    simp only [X, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero hA2_ne (inv_ne_zero (hA3_det j hj))
  have hX_diff : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → (X j₁ - X j₂).det ≠ 0 := by
    intro j₁ hj₁ j₂ hj₂ hne
    have h1' : j₁ ≠ b₀ ∧ j₁ ≠ b₁ ∧ j₁ ≠ b₂ ∧ j₁ ≠ b₃ := by
      have := (Finset.mem_sdiff.mp hj₁).2; simp at this; exact this
    have h2' : j₂ ≠ b₀ ∧ j₂ ≠ b₁ ∧ j₂ ≠ b₂ ∧ j₂ ≠ b₃ := by
      have := (Finset.mem_sdiff.mp hj₂).2; simp at this; exact this
    have hdet12 : (concatCols (ℓ := 2) (L j₁) (L j₂)).det ≠ 0 := by
      have h1 := hmds b₀ b₁ j₁ j₂ h01 h1'.1.symm h2'.1.symm h1'.2.1.symm h2'.2.1.symm hne
      rw [hdet_rel j₁ j₂] at h1; exact right_ne_zero_of_mul h1
    -- Express concatCols (L j₁) (L j₂) = fromBlocks (A2 j₁) (A2 j₂) (A3 j₁) (A3 j₂)
    let e4 : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
      { toFun := fun i => if h : i.1 < 2 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 2, by omega⟩
        invFun := fun s => match s with | Sum.inl i => ⟨i.1, by omega⟩ | Sum.inr i => ⟨i.1 + 2, by omega⟩
        left_inv := fun i => by by_cases h : i.1 < 2 <;> simp [h] <;> ext <;> dsimp <;> omega
        right_inv := fun s => by rcases s with i | i; simp [i.2]; simp [show ¬(i.1 + 2 < 2) by omega] }
    rw [← Matrix.det_reindex_self e4] at hdet12
    have hblk : Matrix.reindex e4 e4 (concatCols (ℓ := 2) (L j₁) (L j₂)) =
        Matrix.fromBlocks (A2 j₁) (A2 j₂) (A3 j₁) (A3 j₂) := by
      ext a b; rcases a with i | i <;> rcases b with k | k
      · dsimp [e4, concatCols, L, A2]; rw [dif_pos k.2]
      · simp [e4, concatCols, L, A2, show k.1 + 2 - 2 = k.1 by omega]
      · dsimp [e4, concatCols, L, A3]; rw [dif_pos k.2]
      · simp [e4, concatCols, L, A3, show k.1 + 2 - 2 = k.1 by omega, show i.1 + 2 + 4 = i.1 + 6 by omega]
    rw [hblk] at hdet12
    -- Factor out diag(A3 j₁, A3 j₂) on the right:
    have hfac : Matrix.fromBlocks (A2 j₁) (A2 j₂) (A3 j₁) (A3 j₂) *
        Matrix.fromBlocks (A3 j₁)⁻¹ 0 0 (A3 j₂)⁻¹ =
        Matrix.fromBlocks (X j₁) (X j₂) 1 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp [X, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hA3_det j₁ hj₁)),
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hA3_det j₂ hj₂))]
    have hdet_prod : (Matrix.fromBlocks (X j₁) (X j₂) (1 : Matrix (Fin 2) (Fin 2) F) 1).det ≠ 0 := by
      rw [← hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv']
      exact mul_ne_zero hdet12 (mul_ne_zero (inv_ne_zero (hA3_det j₁ hj₁)) (inv_ne_zero (hA3_det j₂ hj₂)))
    have hdet_eq : (Matrix.fromBlocks (X j₁) (X j₂) (1 : Matrix (Fin 2) (Fin 2) F) 1).det = (X j₁ - X j₂).det := by
      have hmul : Matrix.fromBlocks (X j₁) (X j₂) (1 : Matrix (Fin 2) (Fin 2) F) 1 *
          Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) F) 0 (-1) 1 =
          Matrix.fromBlocks (X j₁ - X j₂) (X j₂) 0 1 := by
        rw [Matrix.fromBlocks_multiply]; simp [sub_eq_add_neg]
      have h1 : (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) F) (0 : Matrix (Fin 2) (Fin 2) F)
          (-1 : Matrix (Fin 2) (Fin 2) F) (1 : Matrix (Fin 2) (Fin 2) F)).det = 1 := by
        rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
      calc (Matrix.fromBlocks (X j₁) (X j₂) (1 : Matrix (Fin 2) (Fin 2) F) 1).det
          = (Matrix.fromBlocks (X j₁) (X j₂) (1 : Matrix (Fin 2) (Fin 2) F) 1 *
              Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) F) 0 (-1) 1).det := by
            rw [Matrix.det_mul, h1, mul_one]
        _ = (Matrix.fromBlocks (X j₁ - X j₂) (X j₂) 0 1).det := by rw [hmul]
        _ = (X j₁ - X j₂).det := by rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rwa [hdet_eq] at hdet_prod
  -- Complete the deficiency-1 partial spread {W_∞ = col(I;0), W_0 = col(0;I)} ∪ {W_j = col(X_j;I) : j ∈ S}
  -- in F⁴ via deficiency1_completion_unique to get the unique missing invertible 2 × 2 matrix M_miss!
  let ιQ := {u : Fin n // u ≠ b₀ ∧ u ≠ b₁}
  have hιQ_card : Fintype.card ιQ = (Fintype.card F) ^ 2 := by
    have h1 : (Finset.univ \ ({b₀, b₁} : Finset (Fin n))).card = (Fintype.card F) ^ 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair h01]; omega
    rw [← h1, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun u => ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [u.2.1, u.2.2]⟩⟩
        invFun := fun u => ⟨u.1, by have := (Finset.mem_sdiff.mp u.2).2; simp at this; exact this⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  -- Use colSpace (L u.1) for u : ιQ; we already know pairwise disjointness from hmds + hdet_rel!
  have hL_det_ne : ∀ u v : ιQ, u ≠ v → (concatCols (ℓ := 2) (L u.1) (L v.1)).det ≠ 0 := by
    intro u v huv
    have h1 := hmds b₀ b₁ u.1 v.1 h01 u.2.1.symm v.2.1.symm u.2.2.symm v.2.2.symm (fun h => huv (Subtype.ext h))
    rw [hdet_rel u.1 v.1] at h1; exact right_ne_zero_of_mul h1
  have hW_dim : ∀ u : ιQ, Module.finrank F (colSpace (L u.1)) = 2 := by
    intro u
    have hex : ∃ v : ιQ, u ≠ v := by
      by_contra hall; push Not at hall
      have hle : Fintype.card ιQ ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => by rw [← hall x, ← hall y]
      rw [hιQ_card] at hle; omega
    obtain ⟨v, huv⟩ := hex; exact (colSpace_disj_of_det_concatCols (ℓ := 2) (L u.1) (L v.1) (hL_det_ne u v huv)).1
  have hW_disj : ∀ u v : ιQ, u ≠ v → colSpace (L u.1) ⊓ colSpace (L v.1) = ⊥ :=
    fun u v huv => (colSpace_disj_of_det_concatCols (ℓ := 2) (L u.1) (L v.1) (hL_det_ne u v huv)).2
  obtain ⟨WT, ⟨hWT_dim, hWT_disj⟩, _⟩ :=
    deficiency1_completion_unique (F := F) (V := Fin 4 → F) (d := 2)
      (by simp) hιQ_card (fun u : ιQ => colSpace (L u.1)) hW_dim hW_disj
  let bT := Module.finBasisOfFinrankEq F WT hWT_dim
  let LT : Matrix (Fin 4) (Fin 2) F := Matrix.of fun r c => (bT c).1 r
  let T2 : Matrix (Fin 2) (Fin 2) F := Matrix.of fun r c => LT ⟨r.1, by omega⟩ c
  let T3 : Matrix (Fin 2) (Fin 2) F := Matrix.of fun r c => LT ⟨r.1 + 2, by omega⟩ c
  have hLT_space : colSpace LT = WT := colSpace_finBasis WT hWT_dim
  have hLT_det : ∀ u : ιQ, (concatCols (ℓ := 2) (L u.1) LT).det ≠ 0 := fun u =>
    det_concatCols_of_colSpace_disj (ℓ := 2) (L u.1) LT (hW_dim u) (by rw [hLT_space]; exact hWT_dim)
      (by rw [hLT_space, inf_comm]; exact hWT_disj u)
  -- T3 and T2 are invertible (from disjointness of WT from colSpace(L b₂) and colSpace(L b₃))!
  let e4 : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun i => if h : i.1 < 2 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 2, by omega⟩
      invFun := fun s => match s with | Sum.inl i => ⟨i.1, by omega⟩ | Sum.inr i => ⟨i.1 + 2, by omega⟩
      left_inv := fun i => by by_cases h : i.1 < 2 <;> simp [h] <;> ext <;> dsimp <;> omega
      right_inv := fun s => by rcases s with i | i; simp [i.2]; simp [show ¬(i.1 + 2 < 2) by omega] }
  have hT3_det : T3.det ≠ 0 := by
    have h1 := hLT_det ⟨b₂, h02.symm, h12.symm⟩
    rw [← Matrix.det_reindex_self e4] at h1
    have hLb2 : L b₂ = Matrix.of fun r c => if r.1 = c.1 then (1 : F) else 0 := by
      ext r c; simp only [L, hB'2, Matrix.of_apply]; simp [show r.1 + 4 = c.1 + 4 ↔ r.1 = c.1 by omega]
    have hblk : Matrix.reindex e4 e4 (concatCols (ℓ := 2) (L b₂) LT) =
        Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) F) T2 0 T3 := by
      ext a b; rcases a with i | i <;> rcases b with k | k
      · dsimp [e4, concatCols]; rw [dif_pos k.2, hLb2]; simp [Matrix.one_apply, Fin.ext_iff]
      · simp [e4, concatCols, T2, show k.1 + 2 - 2 = k.1 by omega]
      · dsimp [e4, concatCols]; rw [dif_pos k.2, hLb2]; simp [show ¬(i.1 + 2 = k.1) by omega]
      · simp [e4, concatCols, T3, show k.1 + 2 - 2 = k.1 by omega]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at h1; exact h1
  have hT2_det : T2.det ≠ 0 := by
    have h1 := hLT_det ⟨b₃, h03.symm, h13.symm⟩
    rw [← Matrix.det_reindex_self e4] at h1
    have hLb3 : L b₃ = Matrix.of fun r c => if r.1 = c.1 + 2 then (1 : F) else 0 := by
      ext r c; simp only [L, hB'3, Matrix.of_apply]; simp [show r.1 + 4 = c.1 + 6 ↔ r.1 = c.1 + 2 by omega]
    have hblk : Matrix.reindex e4 e4 (concatCols (ℓ := 2) (L b₃) LT) =
        Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) F) T2 1 T3 := by
      ext a b; rcases a with i | i <;> rcases b with k | k
      · dsimp [e4, concatCols]; rw [dif_pos k.2, hLb3]; simp [show ¬(i.1 = k.1 + 2) by omega]
      · simp [e4, concatCols, T2, show k.1 + 2 - 2 = k.1 by omega]
      · dsimp [e4, concatCols]; rw [dif_pos k.2, hLb3]; simp [Matrix.one_apply, Fin.ext_iff]
      · simp [e4, concatCols, T3, show k.1 + 2 - 2 = k.1 by omega]
    have hdet_01 : (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) F) T2 1 T3).det = T2.det := by
      have hswap : Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) F) T2 1 T3 =
          (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) F) T3 0 T2).submatrix (Equiv.sumComm (Fin 2) (Fin 2)) id := by
        ext a b; rcases a with i | i <;> rcases b with k | k <;> simp
      have hsign : Equiv.Perm.sign (Equiv.sumComm (Fin 2) (Fin 2)) = 1 := by decide
      rw [hswap, Matrix.det_permute, hsign]
      simp [Matrix.det_fromBlocks_zero₂₁]
    rw [hblk, hdet_01] at h1; exact h1
  let M_miss : Matrix (Fin 2) (Fin 2) F := T2 * T3⁻¹
  have hM_miss_det : M_miss.det ≠ 0 := by
    simp only [M_miss, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero hT2_det (inv_ne_zero hT3_det)
  have hM_miss_ne : M_miss ≠ 0 := fun h => hM_miss_det (by rw [h, Matrix.det_zero])
  have hM_miss_diff : ∀ j ∈ S, (X j - M_miss).det ≠ 0 := by
    intro j hj
    have hj' : j ≠ b₀ ∧ j ≠ b₁ ∧ j ≠ b₂ ∧ j ≠ b₃ := by
      have := (Finset.mem_sdiff.mp hj).2; simp at this; exact this
    have h1 := hLT_det ⟨j, hj'.1, hj'.2.1⟩
    rw [← Matrix.det_reindex_self e4] at h1
    have hblk : Matrix.reindex e4 e4 (concatCols (ℓ := 2) (L j) LT) =
        Matrix.fromBlocks (A2 j) T2 (A3 j) T3 := by
      ext a b; rcases a with i | i <;> rcases b with k | k
      · dsimp [e4, concatCols, L, A2]; rw [dif_pos k.2]
      · simp [e4, concatCols, T2, show k.1 + 2 - 2 = k.1 by omega]
      · dsimp [e4, concatCols, L, A3]; rw [dif_pos k.2]
      · simp [e4, concatCols, T3, show k.1 + 2 - 2 = k.1 by omega]
    rw [hblk] at h1
    have hfac : Matrix.fromBlocks (A2 j) T2 (A3 j) T3 *
        Matrix.fromBlocks (A3 j)⁻¹ 0 0 T3⁻¹ =
        Matrix.fromBlocks (X j) M_miss 1 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp [X, M_miss, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hA3_det j hj)),
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hT3_det)]
    have hdet_prod : (Matrix.fromBlocks (X j) M_miss (1 : Matrix (Fin 2) (Fin 2) F) 1).det ≠ 0 := by
      rw [← hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv']
      exact mul_ne_zero h1 (mul_ne_zero (inv_ne_zero (hA3_det j hj)) (inv_ne_zero hT3_det))
    have hdet_eq : (Matrix.fromBlocks (X j) M_miss (1 : Matrix (Fin 2) (Fin 2) F) 1).det = (X j - M_miss).det := by
      have hmul : Matrix.fromBlocks (X j) M_miss (1 : Matrix (Fin 2) (Fin 2) F) 1 *
          Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) F) 0 (-1) 1 =
          Matrix.fromBlocks (X j - M_miss) M_miss 0 1 := by
        rw [Matrix.fromBlocks_multiply]; simp [sub_eq_add_neg]
      have h1' : (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) F) (0 : Matrix (Fin 2) (Fin 2) F)
          (-1 : Matrix (Fin 2) (Fin 2) F) (1 : Matrix (Fin 2) (Fin 2) F)).det = 1 := by
        rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
      calc _ = (Matrix.fromBlocks (X j) M_miss (1 : Matrix (Fin 2) (Fin 2) F) 1 *
                Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) F) 0 (-1) 1).det := by
              rw [Matrix.det_mul, h1', mul_one]
        _ = (Matrix.fromBlocks (X j - M_miss) M_miss 0 1).det := by rw [hmul]
        _ = (X j - M_miss).det := by rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rwa [hdet_eq] at hdet_prod
  -- Now apply d5_plucker_nonconstant!
  rintro ⟨c₀, hc₀⟩
  have hX_inj : Set.InjOn X ↑S := fun j₁ hj₁ j₂ hj₂ heq => by
    by_contra hne
    have := hX_diff j₁ hj₁ j₂ hj₂ hne
    rw [heq, sub_self, Matrix.det_zero] at this; exact this rfl
  have h0_not : (0 : Matrix (Fin 2) (Fin 2) F) ∉ S.image X := by
    intro h; rcases Finset.mem_image.mp h with ⟨j, hj, hXj⟩
    exact hX_det j hj (by rw [hXj, Matrix.det_zero])
  have hM_not : M_miss ∉ insert (0 : Matrix (Fin 2) (Fin 2) F) (S.image X) := by
    intro h; rcases Finset.mem_insert.mp h with h0 | hmem
    · exact hM_miss_ne h0
    · rcases Finset.mem_image.mp hmem with ⟨j, hj, hXj⟩
      exact hM_miss_diff j hj (by rw [hXj, sub_self, Matrix.det_zero])
  have hScard : S.card = (Fintype.card F) ^ 2 - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]; omega
  have hcard : (insert M_miss (insert (0 : Matrix (Fin 2) (Fin 2) F) (S.image X))).card = (Fintype.card F) ^ 2 := by
    rw [Finset.card_insert_of_notMem hM_not, Finset.card_insert_of_notMem h0_not,
      Finset.card_image_of_injOn hX_inj, hScard]; omega
  have hspread : ∀ A ∈ insert M_miss (insert (0 : Matrix (Fin 2) (Fin 2) F) (S.image X)),
      ∀ B ∈ insert M_miss (insert (0 : Matrix (Fin 2) (Fin 2) F) (S.image X)), A ≠ B → (A - B).det ≠ 0 := by
    intro A hA B hB hAB
    have hneg_det : ∀ P : Matrix (Fin 2) (Fin 2) F, P.det ≠ 0 → (-P).det ≠ 0 := fun P hP => by
      rw [Matrix.det_neg, Fintype.card_fin]; simpa using hP
    rcases Finset.mem_insert.mp hA with rfl | hA' <;> rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact absurd rfl hAB
    · rcases Finset.mem_insert.mp hB' with rfl | hB''
      · simpa using hM_miss_det
      · rcases Finset.mem_image.mp hB'' with ⟨j, hj, rfl⟩
        rw [show M_miss - X j = -(X j - M_miss) by abel]; exact hneg_det _ (hM_miss_diff j hj)
    · rcases Finset.mem_insert.mp hA' with rfl | hA''
      · rw [zero_sub]; exact hneg_det _ hM_miss_det
      · rcases Finset.mem_image.mp hA'' with ⟨j, hj, rfl⟩; exact hM_miss_diff j hj
    · rcases Finset.mem_insert.mp hA' with rfl | hA'' <;> rcases Finset.mem_insert.mp hB' with rfl | hB''
      · exact absurd rfl hAB
      · rcases Finset.mem_image.mp hB'' with ⟨j, hj, rfl⟩; rw [zero_sub]; exact hneg_det _ (hX_det j hj)
      · rcases Finset.mem_image.mp hA'' with ⟨j, hj, rfl⟩; simpa using hX_det j hj
      · rcases Finset.mem_image.mp hA'' with ⟨j₁, hj₁, rfl⟩; rcases Finset.mem_image.mp hB'' with ⟨j₂, hj₂, rfl⟩
        exact hX_diff j₁ hj₁ j₂ hj₂ (fun h => hAB (by rw [h]))
  have hconst_A3 : ∀ j ∈ S, (A3 j).det = c₀ / M.det := by
    intro j hj
    have hj' : j ≠ b₀ ∧ j ≠ b₁ ∧ j ≠ b₂ ∧ j ≠ b₃ := by
      have := (Finset.mem_sdiff.mp hj).2; simp at this; exact this
    have h1 := hc₀ j hj'.1 hj'.2.1 hj'.2.2.1 hj'.2.2.2
    rw [hdet_rel b₂ j, hdet_b2 j] at h1
    field_simp [hM_det]; rw [mul_comm]; exact h1
  have hc₀_ne : c₀ / M.det ≠ 0 := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    rw [← hconst_A3 j hj]; exact hA3_det j hj
  exact d5_plucker_nonconstant S X M_miss hM_miss_ne hX_inj h0_not hM_not hcard hspread
    (fun j => (A3 j).det) (c₀ / M.det) hc₀_ne hconst_A3 hoff

end SymplecticBivectors

end InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds
