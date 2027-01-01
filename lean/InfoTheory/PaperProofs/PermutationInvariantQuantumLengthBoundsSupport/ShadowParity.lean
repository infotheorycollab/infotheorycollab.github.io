module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.ShadowAndFarkas
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Rev

/-!
# Parity of spherical tensors under time reversal (Theorem 3, Part 1)

The spin-`L` sector `V_L` of Section II is spanned by completely symmetric polynomials of
degree `L` in `(J_x, J_y, J_z)`. This module proves `τ(X) = (-1)^L X` for every such `X`,
and assembles all conclusions of Theorem 3, Part 1.
-/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset
open scoped Matrix ComplexOrder

/-- The collective spin operators `J_x, J_y, J_z`. -/
def spinOp (n : ℕ) : Fin 3 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ![dickeJx n, dickeJy n, dickeJz n]

/-- The completely symmetric monomial `∑_σ J_{α(σ1)} ⋯ J_{α(σL)}`. -/
def symMonomial (n : ℕ) {L : ℕ} (α : Fin L → Fin 3) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ∑ σ : Equiv.Perm (Fin L), (List.ofFn fun i => spinOp n (α (σ i))).prod

/-- Span of the completely symmetric monomials of degree `L` in `(J_x, J_y, J_z)`. It contains
the spin-`L` sector `V_L`, which consists of the traceless ones. -/
def symTensorSpan (n L : ℕ) : Submodule ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
  Submodule.span ℂ (Set.range fun α : Fin L → Fin 3 => symMonomial n α)

lemma tauMap_spinOp (n : ℕ) (c : Fin 3) : tauMap n (spinOp n c) = -spinOp n c := by
  fin_cases c
  · exact tauMap_dickeJx n
  · exact tauMap_dickeJy n
  · exact tauMap_dickeJz n

lemma tauMap_one (n : ℕ) : tauMap n 1 = 1 := by
  rw [tauMap, Matrix.transpose_one, mul_one, dickeUY_unitary_right]

/-- `τ` reverses a word in the spin operators and negates each letter. -/
lemma tauMap_word (n : ℕ) (l : List (Fin 3)) :
    tauMap n (l.map (spinOp n)).prod =
      ((-1 : ℂ) ^ l.length) • (l.reverse.map (spinOp n)).prod := by
  induction l with
  | nil => simp [tauMap_one]
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, tauMap_mul, ih, tauMap_spinOp, List.reverse_cons,
      List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      List.length_cons, pow_succ, Matrix.smul_mul, mul_neg, smul_neg, mul_neg, mul_one, neg_smul]

lemma tauMap_symMonomial (n : ℕ) {L : ℕ} (α : Fin L → Fin 3) :
    tauMap n (symMonomial n α) = ((-1 : ℂ) ^ L) • symMonomial n α := by
  have hword (σ : Equiv.Perm (Fin L)) : (List.ofFn fun i => spinOp n (α (σ i))) =
      (List.ofFn fun i => α (σ i)).map (spinOp n) := by
    rw [List.map_ofFn]; rfl
  have hrev (σ : Equiv.Perm (Fin L)) : (List.ofFn fun i => α (σ i)).reverse =
      List.ofFn fun i => α ((σ * (Fin.revPerm : Equiv.Perm (Fin L))) i) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_reverse, List.length_ofFn] at h1
      rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
      change α (σ _) = α (σ (Fin.rev ⟨i, h1⟩))
      refine congrArg (fun j => α (σ j)) (Fin.ext ?_)
      simp only [List.length_ofFn, Fin.val_rev]
      omega
  rw [symMonomial, tauMap_sum, Finset.smul_sum]
  have hterm (σ : Equiv.Perm (Fin L)) :
      tauMap n (List.ofFn fun i => spinOp n (α (σ i))).prod =
        ((-1 : ℂ) ^ L) • (List.ofFn fun i => spinOp n (α ((σ * (Fin.revPerm : Equiv.Perm (Fin L))) i))).prod := by
    rw [hword, tauMap_word, hrev, List.length_ofFn, hword]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin L))) _ _ fun σ => rfl

/-- **Parity of the spin-`L` sector:** `τ(X) = (-1)^L X` for every completely symmetric
polynomial `X` of degree `L` in the spin operators. -/
theorem tauMap_symTensor {n L : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hX : X ∈ symTensorSpan n L) : tauMap n X = ((-1 : ℂ) ^ L) • X := by
  refine Submodule.span_induction (p := fun X _ => tauMap n X = ((-1 : ℂ) ^ L) • X)
    ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨α, rfl⟩
    exact tauMap_symMonomial n α
  · have h := tauMap_smul n 0 (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    simpa using h
  · intro X Y _ _ h1 h2
    rw [tauMap_add, h1, h2, smul_add]
  · intro c X _ h
    rw [tauMap_smul, h, smul_comm]

/-- **Theorem 3, Part 1 (`SU(2)` shadow positivity), all printed conclusions.**
Let `P` be an orthogonal projector on `Sym^n(ℂ²)` with spin-`L` enumerators `A`, and let the
spherical tensors `T^{(L)}_M` be completely symmetric polynomials of degree `L` in the spin
operators. Then `τ(T^{(L)}_M) = (-1)^L T^{(L)}_M`, `τ(P)` is positive semidefinite, and
`S_L = (1/K) ∑_M Tr(P T_Mᴴ τ(P) T_M) = K ∑_{L'} (-1)^{L'} C_{L,L'} A_{L'} ≥ 0`. -/
theorem thm_shadow_part1 {n : ℕ} (S : SphericalTensorSystem n)
    (hV : ∀ (L : Fin (n + 1)) (M : Fin (2 * L.val + 1)), S.T L M ∈ symTensorSpan n L.val)
    (K : ℝ) (hK : 0 < K)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hherm : Pᴴ = P) (hidem : P * P = P)
    (A : Row n)
    (hA : ∀ L : Fin (n + 1),
      A L = (1 / K ^ 2) * ∑ M : Fin (2 * L.val + 1), ‖(P * S.T L M).trace‖ ^ 2) :
    (∀ (L : Fin (n + 1)) (M : Fin (2 * L.val + 1)),
      tauMap n (S.T L M) = ((-1 : ℂ) ^ L.val) • S.T L M) ∧
    (tauMap n P).PosSemidef ∧
    ∀ L : Fin (n + 1),
      (1 / (K : ℂ)) * ∑ M : Fin (2 * L.val + 1),
          (P * (S.T L M)ᴴ * tauMap n P * S.T L M).trace = ((shadowEnum n K A L : ℝ) : ℂ) ∧
      0 ≤ shadowEnum n K A L := by
  have htau : ∀ (L : Fin (n + 1)) (M : Fin (2 * L.val + 1)),
      tauMap n (S.T L M) = ((-1 : ℂ) ^ L.val) • S.T L M := fun L M => tauMap_symTensor (hV L M)
  have hP : P = Pᴴ * P := by rw [hherm, hidem]
  have hA' : ∀ L' : Fin (n + 1),
      A L' = (1 / K ^ 2) * ∑ M' : Fin (2 * L'.val + 1),
        (star (((S.T L' M')ᴴ * (Pᴴ * P)).trace) * (((S.T L' M')ᴴ * (Pᴴ * P)).trace)).re := by
    intro L'
    rw [hA L', ← hP]
    congr 1
    refine Finset.sum_congr rfl fun M' _ => ?_
    have h1 : (P * S.T L' M').trace = star (((S.T L' M')ᴴ * P).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hherm]
    rw [h1, norm_star, ← Complex.normSq_eq_norm_sq, ← starRingEnd_apply,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  refine ⟨htau, ?_, fun L => ⟨?_, thm_shadow_part1_positivity S htau K hK P A hA' L⟩⟩
  · obtain ⟨N, hN⟩ := tauMap_psd P
    rw [hP, hN]
    exact Matrix.posSemidef_conjTranspose_mul_self N
  · have h := thm_shadow_part1_trace S htau K hK P A hA' L
    rw [← hP] at h
    have hsum : (∑ M : Fin (2 * L.val + 1), (P * (S.T L M)ᴴ * tauMap n P * S.T L M).trace) =
        (P * spinMap S L (tauMap n P)).trace := by
      rw [spinMap, Matrix.mul_sum, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun M _ => by simp only [Matrix.mul_assoc]
    have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    rw [hsum, h]
    push_cast
    field_simp

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
