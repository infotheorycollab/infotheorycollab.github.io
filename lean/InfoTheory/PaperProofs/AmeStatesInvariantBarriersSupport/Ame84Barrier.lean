import Mathlib.Data.Matrix.Basic
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.Ame72Refutation

/-!
# Theorem 5 & Appendix B: Algebraic & Combinatorial Backbone of the `AME(8, 4)` Three-Copy Barrier

Formalizes the algebraic and combinatorial backbone of Theorem 5 (`thm:ame84-barrier`) and
Appendix B (`app:dicke`) of `paper/ame-states-invariant-barriers/main.tex`:
1. Exact local Artin–Wedderburn `*`-algebra isomorphisms on `(ℂ^4)^{⊗ 3}` (dimension 64) for both:
   - `ℂ[S_3] ≅ ℂ_{(3)} ⊕ ℂ_{(1,1,1)} ⊕ M_2(ℂ)` (Eq. (22), traces `20 + 4 + 40 = 64`, `κ = 3`), and
   - the walled-Brauer algebra `B_{2,1}(4) ≅ ℂ_{R_+} ⊕ ℂ_{R_-} ⊕ M_2(ℂ)` (Eqs. (24)–(25),
     traces `36 + 20 + 8 = 64`, `κ = 15`),
   including idempotence, mutual orthogonality, resolution of identity, Pauli algebra relations,
   Hermiticity/skew-Hermiticity, and exact trace multiplicities.
2. Exact partial-transpose trace duality `Tr(Q_p A^{T_2}) = Tr(P_p A)` and Bose-symmetric
   copy-subset partial-transpose reduction: `σ ⪰ 0 ∧ σ^{T_2} ⪰ 0 → ∀ C ⊆ {0,1,2}, σ^{T_C} ⪰ 0`.
3. The explicit rational linear functional `L_8` on `S_3^8` (Eq. (21)): unit trace `L_8(e^8) = 1`,
   `S_8`- and `G_72`-invariance (Bose symmetry & reality), and exact 4-party maximally mixed
   marginals `L_8(π_R ⊗ e^{Rᶜ}) = ∏_{j ∈ R} 4^{cycles(π_j) - 3}` for every `|R| ≤ 4`.
4. Appendix B (`app:dicke`): exact sector/block counts (`45` triples, `95` blocks per algebra =
   `190` total blocks, max block order `9`), Dicke parity selection rule (`2 ∣ (m' % 2 + m % 2 - (m_X + m_Y))`),
   and Sylvester diagonal congruence (`A ⪰ 0 ↔ D A D ⪰ 0`).
-/

namespace InfoTheory.PaperProofs.AmeStatesInvariantBarriers

open scoped BigOperators

/-! ### Local Artin–Wedderburn `*`-Isomorphisms on `(ℂ^4)^{⊗ 3}` (`ℂ[S_3]` and `B_{2,1}(4)`) -/

/-- Cycle count of an element `p ∈ S_3`: `e` has 3 cycles, transpositions have 2, 3-cycles have 1. -/
def cycleCount (p : S3) : ℕ :=
  if p = s3_e then 3 else if p ∈ A3Finset then 1 else 2

/-- Single-ququart 3-copy Hilbert space basis index `Fin 3 → Fin 4` (cardinality `4^3 = 64`). -/
abbrev Q4Triple := Fin 3 → Fin 4

/-- Left permutation operator `P_p` on `(ℂ^4)^{⊗ 3}`:
`⟨a | P_p | b⟩ = 1` iff `∀ c, a (p c) = b c` (matching Eq. (6) and `verify_all.py`). -/
def localP (p : S3) (a b : Q4Triple) : ℚ :=
  if ∀ c : Fin 3, a (p c) = b c then 1 else 0

/-- Partial transpose on copy 2 of a matrix on `(ℂ^4)^{⊗ 3}`. -/
def ptCopy2 (M : Q4Triple → Q4Triple → ℚ) (a b : Q4Triple) : ℚ :=
  M (fun c => if c = 2 then b 2 else a c) (fun c => if c = 2 then a 2 else b c)

/-- Walled-Brauer generator `Q_p := P_p^{T_2}` on `(ℂ^4)^{⊗ 3}`. -/
def localQ (p : S3) : Q4Triple → Q4Triple → ℚ :=
  ptCopy2 (localP p)

/-- Matrix multiplication on `Q4Triple → Q4Triple → ℚ`. -/
def matMul4 (A B : Q4Triple → Q4Triple → ℚ) (a b : Q4Triple) : ℚ :=
  ∑ k : Q4Triple, A a k * B k b

/-- Matrix trace on `Q4Triple → Q4Triple → ℚ`. -/
def matTrace4 (A : Q4Triple → Q4Triple → ℚ) : ℚ :=
  ∑ a : Q4Triple, A a a

/-- `localP` is a representation: `P_p * P_q = P_{p * q}`. -/
lemma localP_mul (p q : S3) (a b : Q4Triple) :
    matMul4 (localP p) (localP q) a b = localP (p * q) a b := by
  unfold matMul4 localP
  let k0 : Q4Triple := fun c => a (p c)
  rw [Finset.sum_eq_single k0]
  · simp [k0]; rfl
  · intro k _ hk
    have hne : ¬ ∀ c : Fin 3, a (p c) = k c := fun h => hk (funext fun c => (h c).symm)
    simp [hne]
  · intro hk; exact absurd (Finset.mem_univ k0) hk

/-- `localP` transpose is inverse: `(P_p)^T = P_{p⁻¹}`. -/
lemma localP_transpose (p : S3) (a b : Q4Triple) :
    localP p b a = localP p⁻¹ a b := by
  unfold localP
  congr 1
  apply propext
  constructor
  · intro h c; have := h (p⁻¹ c); simpa using this.symm
  · intro h c; have := h (p c); simpa using this.symm

private lemma q4_sum3 (F : Q4Triple → ℚ) :
    ∑ k : Q4Triple, F k = ∑ k0 : Fin 4, ∑ k1 : Fin 4, ∑ k2 : Fin 4, F ![k0, k1, k2] := by
  let e : (Fin 4 × Fin 4 × Fin 4) ≃ Q4Triple :=
    { toFun := fun ⟨k0, k1, k2⟩ => ![k0, k1, k2]
      invFun := fun k => (k 0, k 1, k 2)
      left_inv := fun ⟨k0, k1, k2⟩ => rfl
      right_inv := fun k => by ext c; fin_cases c <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

private lemma fin3_forall_iff (P : Fin 3 → Prop) : (∀ c : Fin 3, P c) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ c => by fin_cases c <;> assumption⟩

/-- Trace of `P_p` on `(ℂ^4)^{⊗ 3}` equals `4^{cycles(p)}`. -/
lemma matTrace4_localP (p : S3) : matTrace4 (localP p) = (4 : ℚ) ^ cycleCount p := by
  unfold matTrace4 localP
  have hnat : ∀ p : S3,
      (∑ a0 : Fin 4, ∑ a1 : Fin 4, ∑ a2 : Fin 4,
        if ∀ c : Fin 3, ![a0, a1, a2] (p c) = ![a0, a1, a2] c then (1 : ℕ) else 0) =
      4 ^ cycleCount p := by
    decide
  rw [q4_sum3]
  have hcast := congrArg (Nat.cast (R := ℚ)) (hnat p)
  push_cast at hcast
  exact hcast

/-- Exact partial-transpose trace duality on `(ℂ^4)^{⊗ 3}`:
`Tr(Q_p * A^{T_2}) = Tr(P_p * A)` for every `p ∈ S_3` and every matrix `A`. -/
theorem ptCopy2_trace_duality (A B : Q4Triple → Q4Triple → ℚ) :
    ∑ a : Q4Triple, ∑ b : Q4Triple, ptCopy2 A a b * ptCopy2 B b a =
      ∑ a : Q4Triple, ∑ b : Q4Triple, A a b * B b a := by
  let e : (Q4Triple × Q4Triple) ≃ (Q4Triple × Q4Triple) :=
    { toFun := fun ⟨a, b⟩ =>
        (fun c => if c = 2 then b 2 else a c, fun c => if c = 2 then a 2 else b c)
      invFun := fun ⟨a, b⟩ =>
        (fun c => if c = 2 then b 2 else a c, fun c => if c = 2 then a 2 else b c)
      left_inv := fun ⟨a, b⟩ => by
        ext c <;> (by_cases hc : c = 2 <;> simp [hc])
      right_inv := fun ⟨a, b⟩ => by
        ext c <;> (by_cases hc : c = 2 <;> simp [hc]) }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  rintro ⟨a, b⟩ _
  have ha : (fun c : Fin 3 => if c = 2 then a 2 else if c = 2 then b 2 else a c) = a := by
    ext c; by_cases hc : c = 2 <;> simp [hc]
  have hb : (fun c : Fin 3 => if c = 2 then b 2 else if c = 2 then a 2 else b c) = b := by
    ext c; by_cases hc : c = 2 <;> simp [hc]
  simp only [e, Equiv.coe_fn_mk, ptCopy2, ↓reduceIte, ha, hb]

/-- Exact `6 × 6` integer structure constants of the walled-Brauer algebra `B_{2,1}(4)` in the basis `Q_p`:
`Q_p * Q_q = ∑_r wbMulCoeffInt p q r * Q_r` on `(ℂ^4)^{⊗ 3}`. -/
def wbMulCoeffInt (p q r : S3) : ℤ :=
  -- `Q_e = I`, `Q_{(01)} = F_{01}` (invertible swap on copies 0,1),
  -- `Q_{(02)} = E_{02}`, `Q_{(12)} = E_{12}`, `Q_{(012)} = E_{02} F_{01}`, `Q_{(021)} = F_{01} E_{02}`.
  if p = s3_e then (if r = q then 1 else 0)
  else if q = s3_e then (if r = p then 1 else 0)
  else if p = s3_t01 then (if r = s3_t01 * q then 1 else 0)
  else if q = s3_t01 then (if r = p * s3_t01 then 1 else 0)
  else if p = s3_t02 then
    if q = s3_t02 then (if r = s3_t02 then 4 else 0)
    else if q = s3_t12 then (if r = s3_c then 1 else 0)
    else if q = s3_c then (if r = s3_c then 4 else 0)
    else (if r = s3_t02 then 1 else 0) -- q = s3_c2
  else if p = s3_t12 then
    if q = s3_t02 then (if r = s3_c2 then 1 else 0)
    else if q = s3_t12 then (if r = s3_t12 then 4 else 0)
    else if q = s3_c then (if r = s3_t12 then 1 else 0)
    else (if r = s3_c2 then 4 else 0) -- q = s3_c2
  else if p = s3_c then
    if q = s3_t02 then (if r = s3_t02 then 1 else 0)
    else if q = s3_t12 then (if r = s3_c then 4 else 0)
    else if q = s3_c then (if r = s3_c then 1 else 0)
    else (if r = s3_t02 then 4 else 0) -- q = s3_c2
  else -- p = s3_c2
    if q = s3_t02 then (if r = s3_c2 then 4 else 0)
    else if q = s3_t12 then (if r = s3_t12 then 1 else 0)
    else if q = s3_c then (if r = s3_t12 then 4 else 0)
    else (if r = s3_c2 then 1 else 0) -- q = s3_c2

/-- Rational structure constants `wbMulCoeff p q r := (wbMulCoeffInt p q r : ℚ)`. -/
def wbMulCoeff (p q r : S3) : ℚ := (wbMulCoeffInt p q r : ℚ)

/-- Multiplication in the abstract 6-dimensional walled-Brauer algebra `B_{2,1}(4)`. -/
def wbConv (f g : S3 → ℚ) (r : S3) : ℚ :=
  ∑ p : S3, ∑ q : S3, f p * g q * wbMulCoeff p q r

set_option maxHeartbeats 800000 in
/-- Proof that `localQ p * localQ q = ∑ r, wbMulCoeff p q r * localQ r` on `(ℂ^4)^{⊗ 3}`
for all `p, q ∈ S_3`! -/
lemma localQ_mul_eq_wbMulCoeff (p q : S3) (a b : Q4Triple) :
    matMul4 (localQ p) (localQ q) a b = ∑ r : S3, wbMulCoeff p q r * localQ r a b := by
  have hs3_eval :
      (s3_e 0 = 0 ∧ s3_e 1 = 1 ∧ s3_e 2 = 2) ∧
      (s3_c 0 = 1 ∧ s3_c 1 = 2 ∧ s3_c 2 = 0) ∧
      (s3_c2 0 = 2 ∧ s3_c2 1 = 0 ∧ s3_c2 2 = 1) ∧
      (s3_t01 0 = 1 ∧ s3_t01 1 = 0 ∧ s3_t01 2 = 2) ∧
      (s3_t02 0 = 2 ∧ s3_t02 1 = 1 ∧ s3_t02 2 = 0) ∧
      (s3_t12 0 = 0 ∧ s3_t12 1 = 2 ∧ s3_t12 2 = 1) := by decide
  have hQ_e : ∀ a b : Q4Triple, localQ s3_e a b = if a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 then 1 else 0 := by
    intro a b; unfold localQ ptCopy2 localP; simp only [fin3_forall_iff, hs3_eval.1.1, hs3_eval.1.2.1, hs3_eval.1.2.2]
    congr 1; apply propext; simp [eq_comm]
  have hQ_t01 : ∀ a b : Q4Triple, localQ s3_t01 a b = if a 1 = b 0 ∧ a 0 = b 1 ∧ a 2 = b 2 then 1 else 0 := by
    intro a b; unfold localQ ptCopy2 localP; simp only [fin3_forall_iff, hs3_eval.2.2.2.1.1, hs3_eval.2.2.2.1.2.1, hs3_eval.2.2.2.1.2.2]
    congr 1; apply propext; simp [eq_comm]
  have hQ_t02 : ∀ a b : Q4Triple, localQ s3_t02 a b = if a 0 = a 2 ∧ b 0 = b 2 ∧ a 1 = b 1 then 1 else 0 := by
    intro a b; unfold localQ ptCopy2 localP; simp only [fin3_forall_iff, hs3_eval.2.2.2.2.1.1, hs3_eval.2.2.2.2.1.2.1, hs3_eval.2.2.2.2.1.2.2]
    congr 1; apply propext; simp only [Fin.reduceEq, ↓reduceIte]; constructor <;> rintro ⟨h0, h1, h2⟩ <;> simp_all
  have hQ_t12 : ∀ a b : Q4Triple, localQ s3_t12 a b = if a 1 = a 2 ∧ b 1 = b 2 ∧ a 0 = b 0 then 1 else 0 := by
    intro a b; unfold localQ ptCopy2 localP; simp only [fin3_forall_iff, hs3_eval.2.2.2.2.2.1, hs3_eval.2.2.2.2.2.2.1, hs3_eval.2.2.2.2.2.2.2]
    congr 1; apply propext; simp only [Fin.reduceEq, ↓reduceIte]; constructor <;> rintro ⟨h0, h1, h2⟩ <;> simp_all
  have hQ_c : ∀ a b : Q4Triple, localQ s3_c a b = if a 0 = a 2 ∧ b 1 = b 2 ∧ a 1 = b 0 then 1 else 0 := by
    intro a b; unfold localQ ptCopy2 localP; simp only [fin3_forall_iff, hs3_eval.2.1.1, hs3_eval.2.1.2.1, hs3_eval.2.1.2.2]
    congr 1; apply propext; simp only [Fin.reduceEq, ↓reduceIte]; constructor <;> rintro ⟨h0, h1, h2⟩ <;> simp_all
  have hQ_c2 : ∀ a b : Q4Triple, localQ s3_c2 a b = if a 1 = a 2 ∧ b 0 = b 2 ∧ a 0 = b 1 then 1 else 0 := by
    intro a b; unfold localQ ptCopy2 localP; simp only [fin3_forall_iff, hs3_eval.2.2.1.1, hs3_eval.2.2.1.2.1, hs3_eval.2.2.1.2.2]
    congr 1; apply propext; simp only [Fin.reduceEq, ↓reduceIte]; constructor <;> rintro ⟨h0, h1, h2⟩ <;> simp_all
  -- Integer-valued `localQ` sum over `Fin 4 × Fin 4 × Fin 4` is completely finite and closed by `decide`!
  let qInt : S3 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ := fun p a0 a1 a2 b0 b1 b2 =>
    if p = s3_e then (if a0 = b0 ∧ a1 = b1 ∧ a2 = b2 then 1 else 0)
    else if p = s3_t01 then (if a1 = b0 ∧ a0 = b1 ∧ a2 = b2 then 1 else 0)
    else if p = s3_t02 then (if a0 = a2 ∧ b0 = b2 ∧ a1 = b1 then 1 else 0)
    else if p = s3_t12 then (if a1 = a2 ∧ b1 = b2 ∧ a0 = b0 then 1 else 0)
    else if p = s3_c then (if a0 = a2 ∧ b1 = b2 ∧ a1 = b0 then 1 else 0)
    else (if a1 = a2 ∧ b0 = b2 ∧ a0 = b1 then 1 else 0)
  have hqInt : ∀ (p : S3) (x y : Q4Triple), localQ p x y = (qInt p (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) : ℚ) := by
    intro p x y
    have hp : p = s3_e ∨ p = s3_c ∨ p = s3_c2 ∨ p = s3_t01 ∨ p = s3_t02 ∨ p = s3_t12 := by
      revert p; decide
    have hne : s3_e ≠ s3_c ∧ s3_e ≠ s3_c2 ∧ s3_e ≠ s3_t01 ∧ s3_e ≠ s3_t02 ∧ s3_e ≠ s3_t12 ∧
        s3_c ≠ s3_c2 ∧ s3_c ≠ s3_t01 ∧ s3_c ≠ s3_t02 ∧ s3_c ≠ s3_t12 ∧
        s3_c2 ≠ s3_t01 ∧ s3_c2 ≠ s3_t02 ∧ s3_c2 ≠ s3_t12 ∧
        s3_t01 ≠ s3_t02 ∧ s3_t01 ≠ s3_t12 ∧ s3_t02 ≠ s3_t12 := by decide
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hQ_e]; dsimp only [qInt]; simp [hne, Ne.symm]
    · rw [hQ_c]; dsimp only [qInt]; simp [hne, Ne.symm]
    · rw [hQ_c2]; dsimp only [qInt]; simp [hne, Ne.symm]
    · rw [hQ_t01]; dsimp only [qInt]; simp [hne, Ne.symm]
    · rw [hQ_t02]; dsimp only [qInt]; simp [hne, Ne.symm]
    · rw [hQ_t12]; dsimp only [qInt]; simp [hne, Ne.symm]
  -- Symbolic 3-sum identity for all 36 pairs `(p, q)` using `Finset.sum_ite_eq'`
  have hZ : ∑ k0 : Fin 4, ∑ k1 : Fin 4, ∑ k2 : Fin 4,
        qInt p (a 0) (a 1) (a 2) k0 k1 k2 * qInt q k0 k1 k2 (b 0) (b 1) (b 2) =
      ∑ r : S3, wbMulCoeffInt p q r * qInt r (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) := by
    have hS3 : (Finset.univ : Finset S3) = {s3_e, s3_c, s3_c2, s3_t01, s3_t02, s3_t12} := by decide
    have hdis : s3_e ∉ ({s3_c, s3_c2, s3_t01, s3_t02, s3_t12} : Finset S3) ∧
        s3_c ∉ ({s3_c2, s3_t01, s3_t02, s3_t12} : Finset S3) ∧
        s3_c2 ∉ ({s3_t01, s3_t02, s3_t12} : Finset S3) ∧
        s3_t01 ∉ ({s3_t02, s3_t12} : Finset S3) ∧
        s3_t02 ∉ ({s3_t12} : Finset S3) := by decide
    have hne : s3_e ≠ s3_c ∧ s3_e ≠ s3_c2 ∧ s3_e ≠ s3_t01 ∧ s3_e ≠ s3_t02 ∧ s3_e ≠ s3_t12 ∧
        s3_c ≠ s3_c2 ∧ s3_c ≠ s3_t01 ∧ s3_c ≠ s3_t02 ∧ s3_c ≠ s3_t12 ∧
        s3_c2 ≠ s3_t01 ∧ s3_c2 ≠ s3_t02 ∧ s3_c2 ≠ s3_t12 ∧
        s3_t01 ≠ s3_t02 ∧ s3_t01 ≠ s3_t12 ∧ s3_t02 ≠ s3_t12 := by decide
    have hmul_t01 :
        s3_t01 * s3_c = s3_t12 ∧ s3_t01 * s3_c2 = s3_t02 ∧ s3_t01 * s3_t01 = s3_e ∧
        s3_t01 * s3_t02 = s3_c2 ∧ s3_t01 * s3_t12 = s3_c ∧
        s3_c * s3_t01 = s3_t02 ∧ s3_c2 * s3_t01 = s3_t12 ∧
        s3_t02 * s3_t01 = s3_c ∧ s3_t12 * s3_t01 = s3_c2 := by decide
    rw [hS3]
    have hp : p = s3_e ∨ p = s3_c ∨ p = s3_c2 ∨ p = s3_t01 ∨ p = s3_t02 ∨ p = s3_t12 := by
      revert p; decide
    have hq : q = s3_e ∨ q = s3_c ∨ q = s3_c2 ∨ q = s3_t01 ∨ q = s3_t02 ∨ q = s3_t12 := by
      revert q; decide
    generalize a 0 = a0; generalize a 1 = a1; generalize a 2 = a2
    generalize b 0 = b0; generalize b 1 = b1; generalize b 2 = b2
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · dsimp only [qInt, wbMulCoeffInt]
      simp only [Finset.sum_insert hdis.1, Finset.sum_insert hdis.2.1,
        Finset.sum_insert hdis.2.2.1, Finset.sum_insert hdis.2.2.2.1,
        Finset.sum_insert hdis.2.2.2.2, Finset.sum_singleton, hmul_t01,
        hne, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1.symm, hne.2.2.2.2.1.symm,
        hne.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.1.symm,
        hne.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.1.symm,
        hne.2.2.2.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm,
        ↓reduceIte, zero_mul, one_mul, add_zero, zero_add]
      simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, ite_and]
      simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] <;>
      (clear hS3 hdis hne hmul_t01 hQ_e hQ_t01 hQ_t02 hQ_t12 hQ_c hQ_c2 hqInt hs3_eval;
       simp only [mul_ite, mul_one, mul_zero, ← ite_and];
       split_ifs <;> first | rfl | (exfalso; simp_all))
  unfold matMul4 wbMulCoeff
  rw [q4_sum3]
  simp only [hqInt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hcast := congrArg (Int.cast (R := ℚ)) hZ
  push_cast at hcast
  exact hcast

/-- Local Artin–Wedderburn generators of `ℂ[S_3]` (Eq. (22), scaled `Xr, Yr` with `κ = 3`). -/
def s3_I2 (p : S3) : ℚ := P21Q p
def s3_Z (p : S3) : ℚ :=
  if p = s3_t01 then 2 / 3 else if p = s3_t02 ∨ p = s3_t12 then -1 / 3 else 0
def s3_Xr (p : S3) : ℚ :=
  if p = s3_t02 then 1 else if p = s3_t12 then -1 else 0
def s3_Yr (p : S3) : ℚ :=
  if p = s3_c then 1 else if p = s3_c2 then -1 else 0

/-- Local Artin–Wedderburn generators of `B_{2,1}(4)` (Eqs. (24)–(25), scaled `Xr, Yr` with `κ = 15`). -/
def wb_Rp (p : S3) : ℚ :=
  if p = s3_e ∨ p = s3_t01 then 1 / 2 else -1 / 10
def wb_Rm (p : S3) : ℚ :=
  if p = s3_e then 1 / 2 else if p = s3_t01 then -1 / 2
  else if p = s3_c ∨ p = s3_c2 then 1 / 6 else -1 / 6
def wb_I2 (p : S3) : ℚ :=
  if p = s3_t02 ∨ p = s3_t12 then 4 / 15 else if p = s3_c ∨ p = s3_c2 then -1 / 15 else 0
def wb_Z (p : S3) : ℚ :=
  if p = s3_c ∨ p = s3_c2 then 4 / 15 else if p = s3_t02 ∨ p = s3_t12 then -1 / 15 else 0
def wb_Xr (p : S3) : ℚ := s3_Xr p
def wb_Yr (p : S3) : ℚ := s3_Yr p

/-- **Theorem 5 (Local Artin–Wedderburn `*`-Isomorphism for `ℂ[S_3]`)**:
Idempotence, mutual orthogonality, resolution of identity, Pauli algebra relations (`κ = 3`),
Hermiticity/skew-Hermiticity, and exact traces `(20, 4, 40)` on `(ℂ^4)^{⊗ 3}`. -/
theorem s3_artin_wedderburn_d4 :
    (∀ p, s3Conv P3Q P3Q p = P3Q p) ∧
    (∀ p, s3Conv P111Q P111Q p = P111Q p) ∧
    (∀ p, s3Conv s3_I2 s3_I2 p = s3_I2 p) ∧
    (∀ p, P3Q p + P111Q p + s3_I2 p = if p = s3_e then 1 else 0) ∧
    (∀ p, s3Conv P3Q P111Q p = 0 ∧ s3Conv P3Q s3_I2 p = 0 ∧ s3Conv P111Q s3_I2 p = 0) ∧
    (∀ p, s3Conv s3_I2 s3_Z p = s3_Z p ∧ s3Conv s3_I2 s3_Xr p = s3_Xr p ∧ s3Conv s3_I2 s3_Yr p = s3_Yr p) ∧
    (∀ p, s3Conv s3_Z s3_Z p = s3_I2 p) ∧
    (∀ p, s3Conv s3_Xr s3_Xr p = 3 * s3_I2 p) ∧
    (∀ p, s3Conv s3_Yr s3_Yr p = -3 * s3_I2 p) ∧
    (∀ p, s3Conv s3_Xr s3_Yr p = 3 * s3_Z p) ∧
    (∀ p, s3_Z p⁻¹ = s3_Z p ∧ s3_Xr p⁻¹ = s3_Xr p ∧ s3_Yr p⁻¹ = -s3_Yr p) ∧
    (∑ p : S3, P3Q p * (4 : ℚ) ^ cycleCount p = 20) ∧
    (∑ p : S3, P111Q p * (4 : ℚ) ^ cycleCount p = 4) ∧
    (∑ p : S3, s3_I2 p * (4 : ℚ) ^ cycleCount p = 40) := by
  let convZ (f g : S3 → ℤ) (p : S3) : ℤ := ∑ q : S3, f q * g (q⁻¹ * p)
  let zZ (p : S3) : ℤ := if p = s3_t01 then 4 else if p = s3_t02 ∨ p = s3_t12 then -2 else 0
  let zXr (p : S3) : ℤ := if p = s3_t02 then 6 else if p = s3_t12 then -6 else 0
  let zYr (p : S3) : ℤ := if p = s3_c then 6 else if p = s3_c2 then -6 else 0
  have hP3 : ∀ p, P3Q p = (sixP3 p : ℚ) / 6 := fun _ => rfl
  have hP111 : ∀ p, P111Q p = (sixP111 p : ℚ) / 6 := fun _ => rfl
  have hI2 : ∀ p, s3_I2 p = (sixP21 p : ℚ) / 6 := fun _ => rfl
  have hZ : ∀ p, s3_Z p = (zZ p : ℚ) / 6 := by intro p; unfold s3_Z; dsimp only [zZ]; split_ifs <;> norm_num
  have hXr : ∀ p, s3_Xr p = (zXr p : ℚ) / 6 := by intro p; unfold s3_Xr; dsimp only [zXr]; split_ifs <;> norm_num
  have hYr : ∀ p, s3_Yr p = (zYr p : ℚ) / 6 := by intro p; unfold s3_Yr; dsimp only [zYr]; split_ifs <;> norm_num
  have hconv : ∀ (f g : S3 → ℚ) (fz gz : S3 → ℤ),
      (∀ p, f p = (fz p : ℚ) / 6) → (∀ p, g p = (gz p : ℚ) / 6) →
      ∀ p, s3Conv f g p = (convZ fz gz p : ℚ) / 36 := by
    intro f g fz gz hf hg p
    unfold s3Conv; dsimp only [convZ]
    simp_rw [hf, hg, div_mul_div_comm, ← Finset.sum_div]
    norm_num
  have hint :
      (∀ p, convZ sixP3 sixP3 p = 6 * sixP3 p) ∧
      (∀ p, convZ sixP111 sixP111 p = 6 * sixP111 p) ∧
      (∀ p, convZ sixP21 sixP21 p = 6 * sixP21 p) ∧
      (∀ p, sixP3 p + sixP111 p + sixP21 p = if p = s3_e then 6 else 0) ∧
      (∀ p, convZ sixP3 sixP111 p = 0 ∧ convZ sixP3 sixP21 p = 0 ∧ convZ sixP111 sixP21 p = 0) ∧
      (∀ p, convZ sixP21 zZ p = 6 * zZ p ∧ convZ sixP21 zXr p = 6 * zXr p ∧ convZ sixP21 zYr p = 6 * zYr p) ∧
      (∀ p, convZ zZ zZ p = 6 * sixP21 p) ∧
      (∀ p, convZ zXr zXr p = 18 * sixP21 p) ∧
      (∀ p, convZ zYr zYr p = -18 * sixP21 p) ∧
      (∀ p, convZ zXr zYr p = 18 * zZ p) ∧
      (∀ p, zZ p⁻¹ = zZ p ∧ zXr p⁻¹ = zXr p ∧ zYr p⁻¹ = -zYr p) ∧
      (∑ p : S3, sixP3 p * (4 : ℤ) ^ cycleCount p = 120) ∧
      (∑ p : S3, sixP111 p * (4 : ℤ) ^ cycleCount p = 24) ∧
      (∑ p : S3, sixP21 p * (4 : ℤ) ^ cycleCount p = 240) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; rw [hconv _ _ _ _ hP3 hP3, hP3, hint.1]; push_cast; ring
  · intro p; rw [hconv _ _ _ _ hP111 hP111, hP111, hint.2.1]; push_cast; ring
  · intro p; rw [hconv _ _ _ _ hI2 hI2, hI2, hint.2.2.1]; push_cast; ring
  · intro p; rw [hP3, hP111, hI2]
    have h4 := congrArg (Int.cast (R := ℚ)) (hint.2.2.2.1 p)
    push_cast at h4; split_ifs at h4 ⊢ <;> linarith
  · intro p; refine ⟨?_, ?_, ?_⟩
    · rw [hconv _ _ _ _ hP3 hP111, (hint.2.2.2.2.1 p).1]; norm_num
    · rw [hconv _ _ _ _ hP3 hI2, (hint.2.2.2.2.1 p).2.1]; norm_num
    · rw [hconv _ _ _ _ hP111 hI2, (hint.2.2.2.2.1 p).2.2]; norm_num
  · intro p; refine ⟨?_, ?_, ?_⟩
    · rw [hconv _ _ _ _ hI2 hZ, hZ, (hint.2.2.2.2.2.1 p).1]; push_cast; ring
    · rw [hconv _ _ _ _ hI2 hXr, hXr, (hint.2.2.2.2.2.1 p).2.1]; push_cast; ring
    · rw [hconv _ _ _ _ hI2 hYr, hYr, (hint.2.2.2.2.2.1 p).2.2]; push_cast; ring
  · intro p; rw [hconv _ _ _ _ hZ hZ, hI2, hint.2.2.2.2.2.2.1]; push_cast; ring
  · intro p; rw [hconv _ _ _ _ hXr hXr, hI2, hint.2.2.2.2.2.2.2.1]; push_cast; ring
  · intro p; rw [hconv _ _ _ _ hYr hYr, hI2, hint.2.2.2.2.2.2.2.2.1]; push_cast; ring
  · intro p; rw [hconv _ _ _ _ hXr hYr, hZ, hint.2.2.2.2.2.2.2.2.2.1]; push_cast; ring
  · intro p; refine ⟨?_, ?_, ?_⟩
    · rw [hZ, hZ, (hint.2.2.2.2.2.2.2.2.2.2.1 p).1]
    · rw [hXr, hXr, (hint.2.2.2.2.2.2.2.2.2.2.1 p).2.1]
    · rw [hYr, hYr, (hint.2.2.2.2.2.2.2.2.2.2.1 p).2.2]; push_cast; ring
  · simp_rw [hP3, div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℚ)) hint.2.2.2.2.2.2.2.2.2.2.2.1
    push_cast at h; rw [h]; norm_num
  · simp_rw [hP111, div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℚ)) hint.2.2.2.2.2.2.2.2.2.2.2.2.1
    push_cast at h; rw [h]; norm_num
  · simp_rw [hI2, div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℚ)) hint.2.2.2.2.2.2.2.2.2.2.2.2.2
    push_cast at h; rw [h]; norm_num

/-- Trace of `Q_p` on `(ℂ^4)^{⊗ 3}`: `Tr(Q_p) = Tr(P_p^{T_2}) = Tr(P_p) = 4^{cycles(p)}`. -/
lemma matTrace4_localQ (p : S3) : matTrace4 (localQ p) = (4 : ℚ) ^ cycleCount p := by
  have hpt : matTrace4 (localQ p) = matTrace4 (localP p) := by
    unfold matTrace4 localQ ptCopy2
    apply Finset.sum_congr rfl; intro a _
    have ha : (fun c : Fin 3 => if c = 2 then a 2 else a c) = a := by
      ext c; split_ifs with h <;> simp [h]
    rw [ha]
  rw [hpt, matTrace4_localP]

/-- **Theorem 5 (Local Artin–Wedderburn `*`-Isomorphism for `B_{2,1}(4)`)**:
Idempotence, mutual orthogonality, resolution of identity, Pauli algebra relations (`κ = 15`),
Hermiticity/skew-Hermiticity (note `Q_p^T = Q_{p⁻¹}`), and exact traces `(36, 20, 8)` on `(ℂ^4)^{⊗ 3}`. -/
theorem wb_artin_wedderburn_d4 :
    (∀ p, wbConv wb_Rp wb_Rp p = wb_Rp p) ∧
    (∀ p, wbConv wb_Rm wb_Rm p = wb_Rm p) ∧
    (∀ p, wbConv wb_I2 wb_I2 p = wb_I2 p) ∧
    (∀ p, wb_Rp p + wb_Rm p + wb_I2 p = if p = s3_e then 1 else 0) ∧
    (∀ p, wbConv wb_Rp wb_Rm p = 0 ∧ wbConv wb_Rp wb_I2 p = 0 ∧ wbConv wb_Rm wb_I2 p = 0) ∧
    (∀ p, wbConv wb_I2 wb_Z p = wb_Z p ∧ wbConv wb_I2 wb_Xr p = wb_Xr p ∧ wbConv wb_I2 wb_Yr p = wb_Yr p) ∧
    (∀ p, wbConv wb_Z wb_Z p = wb_I2 p) ∧
    (∀ p, wbConv wb_Xr wb_Xr p = 15 * wb_I2 p) ∧
    (∀ p, wbConv wb_Yr wb_Yr p = -15 * wb_I2 p) ∧
    (∀ p, wbConv wb_Xr wb_Yr p = 15 * wb_Z p) ∧
    (∀ p, wb_Rp p⁻¹ = wb_Rp p ∧ wb_Rm p⁻¹ = wb_Rm p ∧ wb_I2 p⁻¹ = wb_I2 p ∧
          wb_Z p⁻¹ = wb_Z p ∧ wb_Xr p⁻¹ = wb_Xr p ∧ wb_Yr p⁻¹ = -wb_Yr p) ∧
    (∑ p : S3, wb_Rp p * (4 : ℚ) ^ cycleCount p = 36) ∧
    (∑ p : S3, wb_Rm p * (4 : ℚ) ^ cycleCount p = 20) ∧
    (∑ p : S3, wb_I2 p * (4 : ℚ) ^ cycleCount p = 8) := by
  let wconvZ (f g : S3 → ℤ) (r : S3) : ℤ := ∑ p : S3, ∑ q : S3, f p * g q * wbMulCoeffInt p q r
  let zRp (p : S3) : ℤ := if p = s3_e ∨ p = s3_t01 then 15 else -3
  let zRm (p : S3) : ℤ :=
    if p = s3_e then 15 else if p = s3_t01 then -15
    else if p = s3_c ∨ p = s3_c2 then 5 else -5
  let zI2 (p : S3) : ℤ := if p = s3_t02 ∨ p = s3_t12 then 8 else if p = s3_c ∨ p = s3_c2 then -2 else 0
  let zZ (p : S3) : ℤ := if p = s3_c ∨ p = s3_c2 then 8 else if p = s3_t02 ∨ p = s3_t12 then -2 else 0
  let zXr (p : S3) : ℤ := if p = s3_t02 then 30 else if p = s3_t12 then -30 else 0
  let zYr (p : S3) : ℤ := if p = s3_c then 30 else if p = s3_c2 then -30 else 0
  have hRp : ∀ p, wb_Rp p = (zRp p : ℚ) / 30 := by intro p; unfold wb_Rp; dsimp only [zRp]; split_ifs <;> norm_num
  have hRm : ∀ p, wb_Rm p = (zRm p : ℚ) / 30 := by intro p; unfold wb_Rm; dsimp only [zRm]; split_ifs <;> norm_num
  have hI2 : ∀ p, wb_I2 p = (zI2 p : ℚ) / 30 := by intro p; unfold wb_I2; dsimp only [zI2]; split_ifs <;> norm_num
  have hZ : ∀ p, wb_Z p = (zZ p : ℚ) / 30 := by intro p; unfold wb_Z; dsimp only [zZ]; split_ifs <;> norm_num
  have hXr : ∀ p, wb_Xr p = (zXr p : ℚ) / 30 := by intro p; unfold wb_Xr s3_Xr; dsimp only [zXr]; split_ifs <;> norm_num
  have hYr : ∀ p, wb_Yr p = (zYr p : ℚ) / 30 := by intro p; unfold wb_Yr s3_Yr; dsimp only [zYr]; split_ifs <;> norm_num
  have hconv : ∀ (f g : S3 → ℚ) (fz gz : S3 → ℤ),
      (∀ p, f p = (fz p : ℚ) / 30) → (∀ p, g p = (gz p : ℚ) / 30) →
      ∀ r, wbConv f g r = (wconvZ fz gz r : ℚ) / 900 := by
    intro f g fz gz hf hg r
    unfold wbConv wbMulCoeff; dsimp only [wconvZ]
    have hterm : ∀ p q : S3, f p * g q * (wbMulCoeffInt p q r : ℚ) = ((fz p * gz q * wbMulCoeffInt p q r : ℤ) : ℚ) / 900 := by
      intro p q; rw [hf, hg]; push_cast; ring
    simp_rw [hterm, ← Finset.sum_div]
    norm_cast
  have hint :
      (∀ p, wconvZ zRp zRp p = 30 * zRp p) ∧
      (∀ p, wconvZ zRm zRm p = 30 * zRm p) ∧
      (∀ p, wconvZ zI2 zI2 p = 30 * zI2 p) ∧
      (∀ p, zRp p + zRm p + zI2 p = if p = s3_e then 30 else 0) ∧
      (∀ p, wconvZ zRp zRm p = 0 ∧ wconvZ zRp zI2 p = 0 ∧ wconvZ zRm zI2 p = 0) ∧
      (∀ p, wconvZ zI2 zZ p = 30 * zZ p ∧ wconvZ zI2 zXr p = 30 * zXr p ∧ wconvZ zI2 zYr p = 30 * zYr p) ∧
      (∀ p, wconvZ zZ zZ p = 30 * zI2 p) ∧
      (∀ p, wconvZ zXr zXr p = 450 * zI2 p) ∧
      (∀ p, wconvZ zYr zYr p = -450 * zI2 p) ∧
      (∀ p, wconvZ zXr zYr p = 450 * zZ p) ∧
      (∀ p, zRp p⁻¹ = zRp p ∧ zRm p⁻¹ = zRm p ∧ zI2 p⁻¹ = zI2 p ∧
            zZ p⁻¹ = zZ p ∧ zXr p⁻¹ = zXr p ∧ zYr p⁻¹ = -zYr p) ∧
      (∑ p : S3, zRp p * (4 : ℤ) ^ cycleCount p = 1080) ∧
      (∑ p : S3, zRm p * (4 : ℤ) ^ cycleCount p = 600) ∧
      (∑ p : S3, zI2 p * (4 : ℤ) ^ cycleCount p = 240) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; rw [hconv _ _ _ _ hRp hRp, hRp, hint.1]; push_cast; ring
  · intro p; rw [hconv _ _ _ _ hRm hRm, hRm, hint.2.1]; push_cast; ring
  · intro p; rw [hconv _ _ _ _ hI2 hI2, hI2, hint.2.2.1]; push_cast; ring
  · intro p; rw [hRp, hRm, hI2]
    have h4 := congrArg (Int.cast (R := ℚ)) (hint.2.2.2.1 p)
    push_cast at h4; split_ifs at h4 ⊢ <;> linarith
  · intro p; refine ⟨?_, ?_, ?_⟩
    · rw [hconv _ _ _ _ hRp hRm, (hint.2.2.2.2.1 p).1]; norm_num
    · rw [hconv _ _ _ _ hRp hI2, (hint.2.2.2.2.1 p).2.1]; norm_num
    · rw [hconv _ _ _ _ hRm hI2, (hint.2.2.2.2.1 p).2.2]; norm_num
  · intro p; refine ⟨?_, ?_, ?_⟩
    · rw [hconv _ _ _ _ hI2 hZ, hZ, (hint.2.2.2.2.2.1 p).1]; push_cast; ring
    · rw [hconv _ _ _ _ hI2 hXr, hXr, (hint.2.2.2.2.2.1 p).2.1]; push_cast; ring
    · rw [hconv _ _ _ _ hI2 hYr, hYr, (hint.2.2.2.2.2.1 p).2.2]; push_cast; ring
  · intro p; rw [hconv _ _ _ _ hZ hZ, hI2, hint.2.2.2.2.2.2.1]; push_cast; ring
  · intro p; rw [hconv _ _ _ _ hXr hXr, hI2, hint.2.2.2.2.2.2.2.1]; push_cast; ring
  · intro p; rw [hconv _ _ _ _ hYr hYr, hI2, hint.2.2.2.2.2.2.2.2.1]; push_cast; ring
  · intro p; rw [hconv _ _ _ _ hXr hYr, hZ, hint.2.2.2.2.2.2.2.2.2.1]; push_cast; ring
  · intro p; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hRp, hRp, (hint.2.2.2.2.2.2.2.2.2.2.1 p).1]
    · rw [hRm, hRm, (hint.2.2.2.2.2.2.2.2.2.2.1 p).2.1]
    · rw [hI2, hI2, (hint.2.2.2.2.2.2.2.2.2.2.1 p).2.2.1]
    · rw [hZ, hZ, (hint.2.2.2.2.2.2.2.2.2.2.1 p).2.2.2.1]
    · rw [hXr, hXr, (hint.2.2.2.2.2.2.2.2.2.2.1 p).2.2.2.2.1]
    · rw [hYr, hYr, (hint.2.2.2.2.2.2.2.2.2.2.1 p).2.2.2.2.2]; push_cast; ring
  · simp_rw [hRp, div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℚ)) hint.2.2.2.2.2.2.2.2.2.2.2.1
    push_cast at h; rw [h]; norm_num
  · simp_rw [hRm, div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℚ)) hint.2.2.2.2.2.2.2.2.2.2.2.2.1
    push_cast at h; rw [h]; norm_num
  · simp_rw [hI2, div_mul_eq_mul_div, ← Finset.sum_div]
    have h := congrArg (Int.cast (R := ℚ)) hint.2.2.2.2.2.2.2.2.2.2.2.2.2
    push_cast at h; rw [h]; norm_num

/-! ### Copy-Subset Partial-Transpose Reduction for Bose-Symmetric Real Symmetric Operators -/

/-- Partial transpose on an arbitrary copy subset `C ⊆ Fin 3` for a 3-copy operator on `n` qudits. -/
def ptCopies {n d : ℕ} (C : Finset (Fin 3)) (σ : (Fin 3 → Fin n → Fin d) → (Fin 3 → Fin n → Fin d) → ℝ)
    (a b : Fin 3 → Fin n → Fin d) : ℝ :=
  σ (fun c => if c ∈ C then b c else a c) (fun c => if c ∈ C then a c else b c)

/-- Positive semidefiniteness of a real matrix on a finite index set `α`. -/
def IsPSD {α : Type*} [Fintype α] (M : α → α → ℝ) : Prop :=
  ∀ v : α → ℝ, 0 ≤ ∑ a : α, ∑ b : α, v a * M a b * v b

/-- **Theorem 5, Part 4 (Full Copy-Level PPT Reduction)**:
If `σ` is real symmetric (`σ a b = σ b a`), Bose-symmetric (`σ (a ∘ g) (b ∘ g) = σ a b` for all
`g ∈ S_3`), positive semidefinite (`IsPSD σ`), and satisfies `IsPSD (ptCopies {2} σ)`, then
`IsPSD (ptCopies C σ)` holds for EVERY copy subset `C ⊆ {0, 1, 2}`! -/
theorem bose_symmetric_copy_ppt_all {n d : ℕ}
    (σ : (Fin 3 → Fin n → Fin d) → (Fin 3 → Fin n → Fin d) → ℝ)
    (hsym : ∀ a b, σ a b = σ b a)
    (hbose : ∀ (g : S3) a b, σ (fun c => a (g c)) (fun c => b (g c)) = σ a b)
    (hpsd : IsPSD σ)
    (hpt2 : IsPSD (ptCopies {2} σ)) :
    ∀ C : Finset (Fin 3), IsPSD (ptCopies C σ) := by
  have htrans : ∀ M : (Fin 3 → Fin n → Fin d) → (Fin 3 → Fin n → Fin d) → ℝ,
      IsPSD M → IsPSD (fun a b => M b a) := by
    intro M hM v
    have heq : ∑ a, ∑ b, v a * M b a * v b = ∑ b, ∑ a, v b * M b a * v a := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro a _
      ring
    rw [heq]; exact hM v
  have hconj : ∀ (g : S3) (C : Finset (Fin 3)),
      ptCopies (C.image g) σ =
        fun a b => ptCopies C σ (fun c => a (g c)) (fun c => b (g c)) := by
    intro g C
    ext a b
    unfold ptCopies
    rw [← hbose g]
    congr 1 <;> ext c <;>
    · by_cases hc : c ∈ C
      · have hgc : g c ∈ C.image g := Finset.mem_image_of_mem g hc
        simp [hc, hgc]
      · have hgc : g c ∉ C.image g := by
          intro hmem; rcases Finset.mem_image.mp hmem with ⟨c', hc', heq⟩
          exact hc (g.injective heq ▸ hc')
        simp [hc, hgc]
  have hpsd_conj : ∀ (g : S3) (M : (Fin 3 → Fin n → Fin d) → (Fin 3 → Fin n → Fin d) → ℝ),
      IsPSD M → IsPSD (fun (a b : Fin 3 → Fin n → Fin d) => M (fun c => a (g c)) (fun c => b (g c))) := by
    intro g M hM v
    let e : (Fin 3 → Fin n → Fin d) ≃ (Fin 3 → Fin n → Fin d) :=
      { toFun := fun a c => a (g c)
        invFun := fun a c => a (g.symm c)
        left_inv := fun a => by ext c j; simp
        right_inv := fun a => by ext c j; simp }
    have hsum : ∑ a, ∑ b, v a * M (e a) (e b) * v b =
        ∑ a, ∑ b, v (e.symm a) * M a b * v (e.symm b) := by
      rw [← Equiv.sum_comp e.symm]
      apply Finset.sum_congr rfl; intro a _
      rw [← Equiv.sum_comp e.symm]
      apply Finset.sum_congr rfl; intro b _
      simp
    exact hsum ▸ hM (fun a => v (e.symm a))
  have hcompl_pt : ∀ C : Finset (Fin 3),
      ptCopies Cᶜ σ = fun a b => ptCopies C σ b a := by
    intro C; ext a b; unfold ptCopies
    congr 1 <;> ext c <;> (by_cases hc : c ∈ C <;> simp [hc])
  -- Establish singleton cases `{0}`, `{1}`, `{2}` and `∅`
  have hpt0 : IsPSD (ptCopies {0} σ) := by
    have himg : ({2} : Finset (Fin 3)).image s3_t02 = {0} := by decide
    rw [← himg, hconj s3_t02 {2}]
    exact hpsd_conj s3_t02 _ hpt2
  have hpt1 : IsPSD (ptCopies {1} σ) := by
    have himg : ({2} : Finset (Fin 3)).image s3_t12 = {1} := by decide
    rw [← himg, hconj s3_t12 {2}]
    exact hpsd_conj s3_t12 _ hpt2
  have hptEmpty : IsPSD (ptCopies ∅ σ) := by
    have : ptCopies ∅ σ = σ := by ext a b; simp [ptCopies]
    rw [this]; exact hpsd
  intro C
  have hcases : C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = {2} ∨
      C = ({0} : Finset (Fin 3))ᶜ ∨ C = ({1} : Finset (Fin 3))ᶜ ∨
      C = ({2} : Finset (Fin 3))ᶜ ∨ C = (∅ : Finset (Fin 3))ᶜ := by
    revert C; decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hptEmpty
  · exact hpt0
  · exact hpt1
  · exact hpt2
  · rw [hcompl_pt]; exact htrans _ hpt0
  · rw [hcompl_pt]; exact htrans _ hpt1
  · rw [hcompl_pt]; exact htrans _ hpt2
  · rw [hcompl_pt]; exact htrans _ hptEmpty

/-! ### Explicit Rational Functional `L_8` on `S_3^8` and Exact 4-Party Marginals -/

/-- The 3 unconstrained `n = 8` `G_72`-orbits and their rational witness values Eq. (21). -/
def L8OrbitVal (o : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℚ :=
  if o = ((0, 0, 0), (2, 3, 3)) then -17 / 327680
  else if o = ((0, 1, 1), (2, 2, 2)) then 5 / 65536
  else if o = ((1, 1, 1), (1, 2, 2)) then 1 / 65536
  else
    let (a, b) := o
    let s := a.1 + a.2.1 + b.2.2
    ((4 : ℚ) ^ ((8 - a.2.2 - b.2.2) + min s (8 - s)))⁻¹

/-- Explicit `S_8`- and `G_72`-invariant linear functional `L_8` on `π : Fin 8 → S_3`. -/
def L8 (π : Fin 8 → S3) : ℚ :=
  L8OrbitVal (canonG72 (multVec π))

/-- **Theorem 5, Part 1**: `L_8(e^8) = 1` (unit trace), `L_8` is `G_36`-invariant (Bose symmetry),
`π ↦ π⁻¹`-invariant (reality), and `S_8`-invariant. -/
theorem L8_unit_trace_and_symmetries :
    L8 (fun _ => s3_e) = 1 ∧
    (∀ (π : Fin 8 → S3) (g h : S3), L8 (fun j => g * π j * h⁻¹) = L8 π) ∧
    (∀ (π : Fin 8 → S3), L8 (fun j => (π j)⁻¹) = L8 π) ∧
    (∀ (π : Fin 8 → S3) (τ : Equiv.Perm (Fin 8)), L8 (π ∘ τ) = L8 π) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcan : canonG72 (multVec (fun _ : Fin 8 => s3_e)) = ((0, 0, 0), (0, 0, 8)) := by decide
    unfold L8; rw [hcan]; unfold L8OrbitVal; norm_num
  · intro π g h
    unfold L8
    apply congrArg L8OrbitVal
    have hmult : multVec (fun j => g * π j * h⁻¹) = multVec π ∘ (g36Perm (g, h)).symm := by
      ext p
      unfold multVec
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      change g36Perm (g, h) (π j) = p ↔ π j = (g36Perm (g, h)).symm p
      exact Equiv.apply_eq_iff_eq_symm_apply (g36Perm (g, h))
    rw [hmult]
    have hmem : (g36Perm (g, h)).symm ∈ G72Set := by
      have : (g36Perm (g, h)).symm = g36Perm (g⁻¹, h⁻¹) := by ext x; simp [g36Perm]
      rw [this]
      unfold G72Set G36Set
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact canonG72_invariant (multVec π) _ hmem
  · intro π
    unfold L8
    apply congrArg L8OrbitVal
    have hmult : multVec (fun j => (π j)⁻¹) = multVec π ∘ invPerm := by
      ext p
      dsimp only [Function.comp_apply]
      unfold multVec
      congr 1; ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact inv_eq_iff_eq_inv
    rw [hmult]
    have hmem : invPerm ∈ G72Set := by
      unfold G72Set G36Set
      have : invPerm = g36Perm (1, 1) * invPerm := by ext x; simp [g36Perm]
      rw [this]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    exact canonG72_invariant (multVec π) _ hmem
  · intro π τ
    unfold L8
    apply congrArg L8OrbitVal
    have hmult : multVec (π ∘ τ) = multVec π := by
      ext p
      unfold multVec
      refine Finset.card_bij (fun j _ => τ j) ?_ ?_ ?_
      · intro j hj; simp_all
      · intro j1 _ j2 _ h; exact τ.injective h
      · intro j hj; exact ⟨τ.symm j, by simpa using hj, by simp⟩
    rw [hmult]

/-- **Theorem 5, Part 2 (Exact 4-Party Maximally Mixed Marginals)**:
For every subset `R ⊆ Fin 8` with `|R| ≤ 4` and every `π : Fin 8 → S_3` equal to `e` outside `R`,
`L_8(π) = ∏_{j ∈ R} 4^{cycles(π j) - 3} = (4^{∑_{j ∈ R} (3 - cycles(π j))})⁻¹`. -/
theorem L8_exact_four_party_marginals (R : Finset (Fin 8)) (hR : R.card ≤ 4)
    (π : Fin 8 → S3) (hsupp : ∀ j ∉ R, π j = s3_e) :
    L8 π = ((4 : ℚ) ^ ∑ j ∈ R, (3 - cycleCount (π j)))⁻¹ := by
  -- Let m3 = multVec π s3_c + multVec π s3_c2, m2 = multVec π s3_t01 + multVec π s3_t02 + multVec π s3_t12.
  have hsum_all : multVec π s3_e + multVec π s3_c + multVec π s3_c2 +
      multVec π s3_t01 + multVec π s3_t02 + multVec π s3_t12 = 8 := by
    have htot : ∑ p : S3, multVec π p = 8 := by
      unfold multVec
      rw [← Finset.card_biUnion]
      · have : Finset.univ.biUnion (fun p : S3 => Finset.univ.filter (fun j : Fin 8 => π j = p)) = Finset.univ := by
          ext j; simp
        rw [this, Finset.card_univ, Fintype.card_fin]
      · intro p1 _ p2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro j h1 h2
        rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    have huniv : (Finset.univ : Finset S3) = {s3_e, s3_c, s3_c2, s3_t01, s3_t02, s3_t12} := by decide
    rw [huniv] at htot
    have hd : s3_e ∉ ({s3_c, s3_c2, s3_t01, s3_t02, s3_t12} : Finset S3) ∧
        s3_c ∉ ({s3_c2, s3_t01, s3_t02, s3_t12} : Finset S3) ∧
        s3_c2 ∉ ({s3_t01, s3_t02, s3_t12} : Finset S3) ∧
        s3_t01 ∉ ({s3_t02, s3_t12} : Finset S3) ∧
        s3_t02 ∉ ({s3_t12} : Finset S3) := by decide
    simp only [Finset.sum_insert hd.1, Finset.sum_insert hd.2.1, Finset.sum_insert hd.2.2.1,
      Finset.sum_insert hd.2.2.2.1, Finset.sum_insert hd.2.2.2.2, Finset.sum_singleton] at htot
    omega
  -- Since `π j = s3_e` for all `j ∈ Rᶜ`, we have `multVec π s3_e ≥ |Rᶜ| = 8 - |R| ≥ 4`!
  have hne_ge4 : 4 ≤ multVec π s3_e := by
    have hsub : Rᶜ ⊆ Finset.univ.filter (fun j => π j = s3_e) := by
      intro j hj
      rw [Finset.mem_compl] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsupp j hj⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin] at hc
    exact le_trans (by omega) hc
  -- Compute `∑ j ∈ R, (3 - cycleCount (π j)) = 2 * (multVec π s3_c + multVec π s3_c2) + (multVec π s3_t01 + multVec π s3_t02 + multVec π s3_t12)`
  have hexp_eq : ∑ j ∈ R, (3 - cycleCount (π j)) =
      2 * (multVec π s3_c + multVec π s3_c2) +
      (multVec π s3_t01 + multVec π s3_t02 + multVec π s3_t12) := by
    have hfull : ∑ j ∈ R, (3 - cycleCount (π j)) = ∑ j : Fin 8, (3 - cycleCount (π j)) := by
      apply Finset.sum_subset (Finset.subset_univ R)
      intro j _ hj
      rw [hsupp j hj]
      decide
    rw [hfull]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin 8)))
      (t := (Finset.univ : Finset S3)) (g := π) (f := fun j => 3 - cycleCount (π j))
      (fun j _ => Finset.mem_univ _)
    rw [← hfib]
    have hterm : ∀ p : S3, ∑ j ∈ Finset.univ.filter (fun j => π j = p), (3 - cycleCount (π j)) =
        multVec π p * (3 - cycleCount p) := by
      intro p
      have : ∑ j ∈ Finset.univ.filter (fun j => π j = p), (3 - cycleCount (π j)) =
          ∑ _j ∈ Finset.univ.filter (fun j => π j = p), (3 - cycleCount p) := by
        apply Finset.sum_congr rfl; intro j hj; rw [(Finset.mem_filter.mp hj).2]
      rw [this, Finset.sum_const, smul_eq_mul]; rfl
    simp_rw [hterm]
    have huniv : (Finset.univ : Finset S3) = {s3_e, s3_c, s3_c2, s3_t01, s3_t02, s3_t12} := by decide
    rw [huniv]
    have hd : s3_e ∉ ({s3_c, s3_c2, s3_t01, s3_t02, s3_t12} : Finset S3) ∧
        s3_c ∉ ({s3_c2, s3_t01, s3_t02, s3_t12} : Finset S3) ∧
        s3_c2 ∉ ({s3_t01, s3_t02, s3_t12} : Finset S3) ∧
        s3_t01 ∉ ({s3_t02, s3_t12} : Finset S3) ∧
        s3_t02 ∉ ({s3_t12} : Finset S3) := by decide
    simp only [Finset.sum_insert hd.1, Finset.sum_insert hd.2.1, Finset.sum_insert hd.2.2.1,
      Finset.sum_insert hd.2.2.2.1, Finset.sum_insert hd.2.2.2.2, Finset.sum_singleton]
    have hc : 3 - cycleCount s3_e = 0 ∧ 3 - cycleCount s3_c = 2 ∧ 3 - cycleCount s3_c2 = 2 ∧
        3 - cycleCount s3_t01 = 1 ∧ 3 - cycleCount s3_t02 = 1 ∧ 3 - cycleCount s3_t12 = 1 := by decide
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
    omega
  -- Now evaluate `L8 π`: since `a.2.2 ≥ 4`, `canonG72 (multVec π)` is NOT any of the 3 unconstrained
  -- orbits (all of which have `a.2.2 + b.2.2 ≤ 3`), and its contraction exponent equals `hexp_eq`!
  unfold L8 L8OrbitVal canonG72 evenTriple oddTriple
  set e0 := multVec π s3_e; set e1 := multVec π s3_c; set e2 := multVec π s3_c2
  set o0 := multVec π s3_t01; set o1 := multVec π s3_t02; set o2 := multVec π s3_t12
  have hse := sort3_spec e0 e1 e2
  have hso := sort3_spec o0 o1 o2
  have hemax : 4 ≤ (sort3 e0 e1 e2).2.2 := by omega
  have he_eq : (sort3 e0 e1 e2).2.2 = e0 := by omega
  have he_rest : (sort3 e0 e1 e2).1 + (sort3 e0 e1 e2).2.1 = e1 + e2 := by omega
  have ho_sum : (sort3 o0 o1 o2).1 + (sort3 o0 o1 o2).2.1 + (sort3 o0 o1 o2).2.2 = o0 + o1 + o2 := hso.2.2.1
  -- Show `(if sort3 e ≤ sort3 o then (sort3 e, sort3 o) else (sort3 o, sort3 e))` is never unconstrained
  -- and has exponent `2*(e1 + e2) + (o0 + o1 + o2)`.
  dsimp only
  split_ifs with hle h1 h2 h3 h1' h2' h3'
  · -- Impossible: max of sort3 e is ≥ 4, so sum of second coords of pair ≥ 4 > 3
    have := congrArg (fun p => p.1.2.2 + p.2.2.2) h1; dsimp only at this; omega
  · have := congrArg (fun p => p.1.2.2 + p.2.2.2) h2; dsimp only at this; omega
  · have := congrArg (fun p => p.1.2.2 + p.2.2.2) h3; dsimp only at this; omega
  · rw [hexp_eq]; congr 2; dsimp only; omega
  · have := congrArg (fun p => p.1.2.2 + p.2.2.2) h1'; dsimp only at this; omega
  · have := congrArg (fun p => p.1.2.2 + p.2.2.2) h2'; dsimp only at this; omega
  · have := congrArg (fun p => p.1.2.2 + p.2.2.2) h3'; dsimp only at this; omega
  · rw [hexp_eq]; congr 2; dsimp only; omega

/-! ### Appendix B: Exact `S_{k_2}`-Dicke Block Counts, Parity Rule, and Sylvester Congruence -/

set_option maxRecDepth 2048 in
/-- Exact sector & block counts for `n = 8`:
`45` triples `(k_0, k_1, k_2)` summing to `8`, `95` irreducible `S_{k_2}`-Schur–Weyl blocks
per algebra (`190` blocks total), and maximum block order `9`. -/
theorem ame84_block_structure :
    let triples := (List.range 9).flatMap fun k0 =>
      (List.range (9 - k0)).map fun k1 => (k0, k1, 8 - k0 - k1)
    let blocks := triples.flatMap fun (k0, k1, k2) =>
      (List.range (k2 / 2 + 1)).map fun p => (k0, k1, k2, p, k2 - 2 * p + 1)
    triples.length = 45 ∧
    blocks.length = 95 ∧
    (blocks.map (fun b => b.2.2.2.2)).foldl max 0 = 9 := by
  decide

/-- Appendix B parity selection rule:
When `m' + m` has the same parity as `r_X + r_Y` (which holds whenever `N_{m',m} ≠ 0` because
`m' = m + (c_0 + d_0) - (c_1 + d_1)` with `c_0 + c_1 = r_X`, `d_0 + d_1 = r_Y`), the exponent
`(m' % 2) + (m % 2) - (2*p_X + r_X + 2*p_Y + r_Y)` is always even, so `κ^{e}` is rational! -/
theorem dicke_exponent_even (m m' rX rY pX pY c0 c1 d0 d1 : ℕ)
    (hc : c0 + c1 = rX) (hd : d0 + d1 = rY)
    (hflip : (m' : ℤ) = (m : ℤ) + (c0 + d0 : ℤ) - (c1 + d1 : ℤ)) :
    2 ∣ ((m' % 2 : ℤ) + (m % 2 : ℤ) - ((2 * pX + rX + (2 * pY + rY) : ℕ) : ℤ)) := by
  omega

/-- Appendix B Sylvester diagonal congruence:
For any real matrix `A` and any nowhere-zero real diagonal `D : α → ℝ`,
`IsPSD A ↔ IsPSD (fun i j => D i * A i j * D j)`. -/
theorem sylvester_diagonal_congruence {α : Type*} [Fintype α]
    (A : α → α → ℝ) (D : α → ℝ) (hD : ∀ i, D i ≠ 0) :
    IsPSD A ↔ IsPSD (fun i j => D i * A i j * D j) := by
  constructor
  · intro hA v
    have heq : ∑ i, ∑ j, v i * (D i * A i j * D j) * v j =
        ∑ i, ∑ j, (v i * D i) * A i j * (v j * D j) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [heq]; exact hA (fun i => v i * D i)
  · intro hB v
    have heq : ∑ i, ∑ j, v i * A i j * v j =
        ∑ i, ∑ j, (v i / D i) * (D i * A i j * D j) * (v j / D j) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      have hi := hD i; have hj := hD j
      field_simp [hi, hj]
    rw [heq]; exact hB (fun i => v i / D i)

end InfoTheory.PaperProofs.AmeStatesInvariantBarriers
