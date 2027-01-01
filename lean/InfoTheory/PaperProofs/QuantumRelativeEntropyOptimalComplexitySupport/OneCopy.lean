import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Boundary
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Sandwich
import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.MatrixOps
import Mathlib.Tactic.LinearCombination

/-! Theorem 5(c) and the lower bounds of Theorems 5 and 6(a). The entries of a partial expectation are trace pairings
with the corresponding blocks. These pairings determine the full operator
even though the hypothesis only concerns density matrices. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder
open InfoTheory InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
variable {d : ℕ}

abbrev Joint (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

def block (Q : Joint d) (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun k l => Q (i,k) (j,l)

def partialExpectation (Q : Joint d) (ρ : DensityMatrix d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => (block Q i j * ρ.mat).trace

/-- Polarization requires all density matrices, not just the diagonal states. -/
lemma trace_ext_states {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ ρ : DensityMatrix d, ρ.mat * ρ.mat = ρ.mat → (A * ρ.mat).trace = (B * ρ.mat).trace) : A = B := by
  let T := A - B
  have hz (ρ : DensityMatrix d) (hp : ρ.mat * ρ.mat = ρ.mat) : (T * ρ.mat).trace = 0 := by
    rw [show T = A - B from rfl, sub_mul, Matrix.trace_sub, h ρ hp, sub_self]
  have quad (x : Fin d → ℂ) : star x ⬝ᵥ (T *ᵥ x) = 0 := by
    by_cases hc : vecNormSq x = 0
    · rw [vecNormSq_eq_zero_iff.mp hc]; simp
    have hn : (vecNormSq x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hp := (vecOuter_posSemidef x).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr (vecNormSq_nonneg x)))
    let ρ : DensityMatrix d := ⟨_, hp, by
      rw [Matrix.trace_smul, vecOuter_trace, vecInner_self, smul_eq_mul,
        Complex.ofReal_inv, inv_mul_cancel₀ hn]⟩
    have he : (T * ρ.mat).trace = 0 := by
      have hid : vecOuter x x * vecOuter x x = (vecNormSq x : ℂ) • vecOuter x x := by
        rw [← vecInner_self]
        ext i j
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, vecInner,
          vecOuter, Matrix.of_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      apply hz
      dsimp only [ρ]
      rw [Matrix.smul_mul, Matrix.mul_smul, hid, Complex.ofReal_inv, inv_smul_smul₀ hn]

    dsimp only [ρ] at he
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_inv,
      vecOuter_mul_trace] at he
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero hn)
  have skew (x y : Fin d → ℂ) :
      star x ⬝ᵥ (T *ᵥ y) + star y ⬝ᵥ (T *ᵥ x) = 0 := by
    have he := quad (x + y)
    rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      quad x, quad y, zero_add, add_zero] at he
    exact he
  have zero (x y : Fin d → ℂ) : star x ⬝ᵥ (T *ᵥ y) = 0 := by
    have he := skew x (Complex.I • y)
    rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, Complex.star_def, Complex.conj_I, neg_mul, ← sub_eq_add_neg,
      ← mul_sub] at he
    have he' := (mul_eq_zero.mp he).resolve_left Complex.I_ne_zero
    have hh := skew x y
    linear_combination (hh + he') / 2
  apply sub_eq_zero.mp
  ext i j
  simpa [T, Pi.star_single, Matrix.mulVec_single_one, single_dotProduct] using
    zero (Pi.single i 1) (Pi.single j 1)

lemma block_affine {Q : Joint d} {a b : ℝ}
    (h : ∀ ρ : DensityMatrix d, ρ.mat * ρ.mat = ρ.mat → partialExpectation Q ρ = (a : ℂ) • 1 + (b : ℂ) • ρ.mat) (i j : Fin d) :
    block Q i j = ((a : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) i j) • 1 +
      Matrix.single j i (b : ℂ) := by
  apply trace_ext_states
  intro ρ hp
  have he := congrArg (fun M => M i j) (h ρ hp)
  simpa [partialExpectation, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_single_mul, ρ.trace_one] using he

lemma block_transpose {Q : Joint d} {b : ℝ}
    (h : ∀ ρ, partialExpectation Q ρ = (b : ℂ) • ρ.matᵀ) (i j : Fin d) :
    block Q i j = Matrix.single i j (b : ℂ) := by
  apply trace_ext_states
  intro ρ _
  have he := congrArg (fun M => M i j) (h ρ)
  simpa [partialExpectation, Matrix.trace_single_mul] using he

theorem one_copy_affine (hd : 2 ≤ d) {Q : Joint d} (hQ : Q.PosSemidef) {a b : ℝ}
    (h : ∀ ρ : DensityMatrix d, ρ.mat * ρ.mat = ρ.mat → partialExpectation Q ρ = (a : ℂ) • 1 + (b : ℂ) • ρ.mat) :
    b ≤ a := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have he (u v k l : Fin d) :
      Q (u,k) (v,l) = (a : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) u v *
        (1 : Matrix (Fin d) (Fin d) ℂ) k l + Matrix.single v u (b : ℂ) k l := by
    change block Q u v k l = _
    rw [block_affine h]; rfl
  have hn := hQ.dotProduct_mulVec_nonneg
    (Pi.single (i,j) (1 : ℂ) - Pi.single (j,i) (1 : ℂ))
  simp only [star_sub, Pi.star_single, star_one, Matrix.mulVec_sub,
    sub_dotProduct, single_dotProduct, Pi.sub_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, one_mul, he] at hn
  have hr := (Complex.le_def.mp hn).1
  simp [hij, Ne.symm hij] at hr
  linarith


theorem one_copy_transpose (hd : 2 ≤ d) {Q : Joint d} (hQ : (1 - Q).PosSemidef) {b : ℝ}
    (h : ∀ ρ, partialExpectation Q ρ = (b : ℂ) • ρ.matᵀ) :
    b ≤ 1 / (d : ℝ) := by
  let v : Fin d × Fin d → ℂ := fun k => if k.1 = k.2 then 1 else 0
  have hdiag (i : Fin d) : (Q *ᵥ v) (i,i) = (d : ℂ) * b := by
    have he (k l : Fin d) : Q (i,i) (k,l) = Matrix.single i k (b : ℂ) i l := by
      change block Q i k i l = _
      rw [block_transpose h]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, he, Matrix.single_apply, v]
  have hn := hQ.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct, Fintype.sum_prod_type] at hn
  have hs (i : Fin d) :
      ∑ j : Fin d, star v (i,j) * (v - Q *ᵥ v) (i,j) = 1 - (d : ℂ) * b := by
    rw [Finset.sum_eq_single i]
    · simp only [Pi.star_apply, Pi.sub_apply, hdiag]; simp [v]
    · intro j _ hji; simp [v, Ne.symm hji]
    · simp
  simp_rw [hs] at hn
  have hr := (Complex.le_def.mp hn).1
  simp at hr
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpos : 0 ≤ 1 - (d : ℝ) * b := nonneg_of_mul_nonneg_right (by rw [mul_sub,mul_one]; exact sub_nonneg.mpr hr) hd'
  exact (le_div_iff₀ hd').mpr (by linarith)


/-- Direct compression against one copy cannot equal the desired
operator on all inputs. On rank-one inputs the square root is the
input itself. We never assume Q is idempotent. -/
theorem one_copy_no_direct (hd : 2 ≤ d) {Q : Joint d} (hQ : Q.PosSemidef) :
    (¬ ∀ ρ, partialExpectation Q ρ = CFC.sqrt ρ.mat) ∧
    (¬ ∀ ρ, partialExpectation Q ρ = (2 : ℂ) • ρ.mat - 1) := by
  constructor
  · intro h
    have he := one_copy_affine (a := 0) (b := 1) hd hQ (by
      intro ρ hp
      rw [h, CFC.sqrt_unique hp ρ.posSemidef.nonneg]
      simp)
    norm_num at he
  · intro h
    have he := one_copy_affine (a := -1) (b := 2) hd hQ (by
      intro ρ _
      rw [h]
      simp [sub_eq_add_neg,add_comm])
    norm_num at he

/-! Theorem 6(a), copy side. Use the joint tensor input in interleaved
order. Every POVM has positive effects for real intervals, bounded above
by the identity, whose sum on disjoint intervals is at most the identity.
These three properties alone suffice, regardless of the outcome set. -/
open Real Finset
variable {n : ℕ}

def binaryMass (i j : Fin d) (p : ℝ) (k : Fin d) :=
  (if k=i then p else 0) + (if k=j then 1-p else 0)

def binaryState (i j : Fin d) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : DensityMatrix d where
  mat := diagR (binaryMass i j p)
  posSemidef := by
    rw [diagR,Matrix.posSemidef_diagonal_iff]
    intro k
    rw [Complex.zero_le_real]
    unfold binaryMass
    split <;> split <;> linarith [hp.1,hp.2]
  trace_one := by
    rw [diagR, Matrix.trace_diagonal, ← Complex.ofReal_sum]
    simp [binaryMass,sum_add_distrib]

lemma binary_rank (i j : Fin d) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (binaryState i j p hp).mat.rank ≤ 2 := by
  change (Matrix.diagonal (fun k => (binaryMass i j p k:ℂ))).rank ≤ 2
  classical
  rw [Matrix.rank_diagonal]
  let f := fun k : {k : Fin d // (binaryMass i j p k : ℂ) ≠ 0} => decide (k.val=i)
  have hs (k : {k : Fin d // (binaryMass i j p k : ℂ) ≠ 0}) : k.val=i ∨ k.val=j := by
    by_contra! h
    exact k.property (by simp [binaryMass,h.1,h.2])
  have hi : Function.Injective f := by
    intro a b hab
    simp [f] at hab
    have ha := hs a
    have hb := hs b
    exact Subtype.ext (by grind)
  exact (Fintype.card_le_of_injective f hi).trans_eq (by simp)

lemma binary_dominance (i j : Fin d) {κ p : ℝ} (hk : 0 < κ)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (h : 1 ≤ κ*p) :
    (binaryState i j 1 ⟨zero_le_one,le_rfl⟩).mat ≤ (κ:ℂ) • (binaryState i j p hp).mat := by
  change diagR _ ≤ (κ:ℂ) • diagR _
  rw [Matrix.le_iff,diagR,diagR,← Matrix.diagonal_smul,Matrix.diagonal_sub,
    Matrix.posSemidef_diagonal_iff]
  intro k
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.zero_le_real]
  have h₀ := mul_nonneg hk.le (sub_nonneg.mpr hp.2)
  unfold binaryMass
  split <;> split <;> linarith

lemma diag_log_entry (A : DensityMatrix d) {v : Fin d → ℝ} (hv : A.mat = diagR v)
    (i : Fin d) : stateLog A i i = (log (v i):ℂ) := by
  have hs : diagR v * basis A = basis A * diagR (eig A) := by
    rw [← hv,basis_diag A,Matrix.mul_assoc,basis_left,Matrix.mul_one]
  have hrow (k : Fin d) :
      (basis A * diagR (fun j => log (eig A j))) i k = (log (v i):ℂ) * basis A i k := by
    have h := congr_fun (congr_fun hs i) k
    simp only [diagR,Matrix.diagonal_mul,Matrix.mul_diagonal] at h ⊢
    by_cases hz : basis A i k = 0
    · simp [hz]
    have hv' : v i = eig A k := Complex.ofReal_injective (mul_right_cancel₀ hz (h.trans (mul_comm _ _)))
    rw [hv',mul_comm]
  unfold stateLog
  rw [Matrix.mul_apply]
  simp only [hrow,mul_assoc,← mul_sum,← Matrix.mul_apply,basis_right,Matrix.one_apply_eq,mul_one]

lemma binary_entropyD {i j : Fin d} (hij : i ≠ j) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    entropyD (binaryState i j 1 ⟨zero_le_one,le_rfl⟩) (binaryState i j p hp) = -log p := by
  let A := binaryState i j 1 ⟨zero_le_one,le_rfl⟩
  let B := binaryState i j p hp
  change (A.mat * (stateLog A - stateLog B)).trace.re = _
  have ha : A.mat = diagR (binaryMass i j 1) := rfl
  have hb : B.mat = diagR (binaryMass i j p) := rfl
  rw [ha,diagR,Matrix.trace]
  simp only [Matrix.diag,Matrix.diagonal_mul,Matrix.sub_apply]
  rw [sum_eq_single i]
  · rw [diag_log_entry A ha,diag_log_entry B hb]
    simp [binaryMass,hij]
  · intro k _ hk
    simp [binaryMass,hk]
  · simp

abbrev Sample (d n : ℕ) := Fin n → Fin d × Fin d
abbrev Collective (d n : ℕ) := Matrix (Sample d n) (Sample d n) ℂ
def copies (n : ℕ) (A B : DensityMatrix d) : Collective d n :=
  Matrix.of fun x y => ∏ k, (A.mat (x k).1 (y k).1 * B.mat (x k).2 (y k).2)
def letter (i j : Fin d) (b : Bool) := (i,if b then i else j)
def word (i j : Fin d) (b : Fin n → Bool) : Sample d n := letter i j ∘ b

lemma single_step {i j : Fin d} (hij : i ≠ j) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (x y : Fin d × Fin d) :
    (binaryState i j 1 ⟨zero_le_one,le_rfl⟩).mat x.1 y.1 * (binaryState i j p hp).mat x.2 y.2 =
      ∑ b : Bool, if x=letter i j b ∧ y=letter i j b then ((entry p b ^2:ℝ):ℂ) else 0 := by
  simp only [binaryState,diagR,Matrix.diagonal_apply,binaryMass,Fintype.sum_bool,letter,entry,
    ↓reduceIte,sq_sqrt hp.1,Prod.ext_iff]
  grind [Complex.ofReal_zero,Complex.ofReal_one]

lemma copies_expansion {i j : Fin d} (hij : i ≠ j) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    copies n (binaryState i j 1 ⟨zero_le_one,le_rfl⟩) (binaryState i j p hp) =
    ∑ b : Fin n → Bool, Matrix.single (word i j b) (word i j b) ((amp p b ^2:ℝ):ℂ) := by
  ext x y
  simp only [copies,Matrix.of_apply,single_step hij hp,Matrix.sum_apply,Matrix.single_apply]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro b _
  simp only [Fintype.prod_ite_zero,forall_and,word,← funext_iff,Function.comp_def,amp,
    Complex.ofReal_pow,Complex.ofReal_prod,prod_pow]
  grind

def diagonalTest (E : Collective d n) (i j : Fin d) (b : Fin n → Bool) :=
  (E (word i j b) (word i j b)).re

lemma copies_trace {i j : Fin d} (hij : i ≠ j) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (E : Collective d n) :
    (E * copies n (binaryState i j 1 ⟨zero_le_one,le_rfl⟩) (binaryState i j p hp)).trace.re =
      testProb p (diagonalTest E i j) := by
  rw [copies_expansion hij hp,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]
  apply sum_congr rfl
  intro b _
  rw [Matrix.trace_mul_single]
  change (E (word i j b) (word i j b) * ((amp p b ^ 2 : ℝ) : ℂ)).re = _
  simp only [diagonalTest,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

lemma diagonal_mono {E F : Collective d n} (h : E ≤ F) (x : Sample d n) :
    (E x x).re ≤ (F x x).re := by
  have he : 0 ≤ (F-E) x x := (Matrix.le_iff.mp h).diag_nonneg
  simpa using (Complex.nonneg_iff.mp he).1

lemma test_pair (E F : Collective d n) (i j : Fin d) (h : E + F ≤ 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    testProb p (diagonalTest E i j) + testProb p (diagonalTest F i j) ≤ 1 := by
  unfold testProb
  rw [← sum_add_distrib]
  apply le_trans _ (amp_total n hp).le
  apply sum_le_sum
  intro b _
  rw [← add_mul]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa [diagonalTest] using diagonal_mono h (word i j b)

/-- Theorem 6(a), sample bound for every collective interval measurement.
The effect family may have any additional structure such as countable
additivity. We only need positivity, an upper bound and disjointness. -/
theorem collective_bound {r : ℕ} (hr : 2 ≤ r) (hd : r ≤ d) {κ ε : ℝ} (hk : 1 < κ) (he : 0 < ε)
    (hu : ε ≤ 1/4) (hl : ε ≤ log κ/4)
    (E : Set ℝ → Collective d n) (he₀ : ∀ I, 0 ≤ E I) (he₁ : ∀ I, E I ≤ 1)
    (hdis : ∀ I J, Disjoint I J → E I + E J ≤ 1)
    (success : ∀ A B : DensityMatrix d, B.mat.rank ≤ r → A.mat ≤ (κ:ℂ) • B.mat →
      2/3 ≤ (E (Set.Icc (entropyD A B-ε) (entropyD A B+ε)) * copies n A B).trace.re) :
    2 * (κ-1) / (153*ε^2) ≤ (n:ℝ) := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let p := 1/κ
  let q := (1+14*ε/5)/κ
  obtain ⟨hp,hpq,hq,hkp,hkq,hgap⟩ := binary_witness hk he hu hl
  have hd' : Disjoint (goodOutputs p ε) (goodOutputs q ε) := by
    apply Set.disjoint_left.mpr
    intro x ha hb
    change 2*ε < -log p - -log q at hgap
    linarith only [ha.1,hb.2,hgap]
  have hs (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hdx : 1 ≤ κ*x) :
      2/3 ≤ testProb x (diagonalTest (E (goodOutputs x ε)) i j) := by
    have h := success _ _ ((binary_rank i j hx).trans hr)
      (binary_dominance i j (zero_lt_one.trans hk) hx hdx)
    rw [binary_entropyD hij hx,copies_trace hij hx] at h
    exact h
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,(hpq.trans hq).le⟩
  have hq' : q ∈ Set.Icc (0:ℝ) 1 := ⟨(hp.trans hpq).le,hq.le⟩
  refine copy_converse hk he hu hl (diagonalTest (E (goodOutputs p ε)) i j) ?_ (hs p hp' hkp) ?_
  · intro b
    constructor
    · simpa [diagonalTest] using diagonal_mono (he₀ (goodOutputs p ε)) (word i j b)
    · simpa [diagonalTest] using diagonal_mono (he₁ (goodOutputs p ε)) (word i j b)
  · change testProb q _ ≤ _
    linarith only [test_pair _ _ i j (hdis _ _ hd') hq',hs q hq' hkq]

/-! A real two-register specialization of the purified query experiment.
The oracle register has one extra qubit. In the false branch of that
qubit the system labels i,j are interchanged. This fixed relabeling
makes the hard valid completion a direct sum of identical rotations.
Real and imaginary amplitudes may be stored in separate workspace
coordinates, since all the specialized oracles are real. The intervening
gates need only preserve the norm and distances. -/

abbrev Prep (d : ℕ) := Matrix (Fin d × Bool) (Fin d × Bool) ℝ

def rotate (d : ℕ) (p : ℝ) : Prep d :=
  Matrix.of fun x y => if x.1 = y.1 then
    if x.2 = y.2 then √p else if x.2 then -√(1-p) else √(1-p)
    else 0

def label (i j k : Fin d) (b : Bool) := (if b then k else Equiv.swap i j k,b)

def prepares (i j : Fin d) (U : Prep d) (A : DensityMatrix d) : Prop :=
  U * Uᵀ = 1 ∧ ∀ k l, A.mat k l =
    ((∑ b : Bool, U (label i j k b) (i,true) * U (label i j l b) (i,true) : ℝ) : ℂ)

lemma orthogonal_rotate {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    rotate d p * (rotate d p)ᵀ = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases he : i=j
  · subst j
    rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single i]
    · cases a <;> cases b <;>
        simp [rotate,Matrix.one_apply,Fintype.sum_bool,
          ← sq,sq_sqrt hp.1,sq_sqrt (sub_nonneg.mpr hp.2)]
        <;> ring
    · intro j _ hj;simp [rotate,Ne.symm hj]
    · simp
  · rw [Matrix.mul_apply,Matrix.one_apply,ite_eq_right (by simp [he])]
    apply sum_eq_zero
    rintro ⟨k,t⟩ _
    by_cases hk : i=k
    · subst k;simp [rotate,Ne.symm he]
    · simp [rotate,hk]

lemma rotate_prepares (i j : Fin d) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    prepares i j (rotate d p) (binaryState i j p hp) := by
  refine ⟨orthogonal_rotate hp,?_⟩
  intro k l
  have sw (x : Fin d) : Equiv.swap i j x = i ↔ x=j := by
    constructor
    · intro h
      exact (Equiv.swap i j).injective (h.trans (Equiv.swap_apply_right i j).symm)
    · rintro rfl;exact Equiv.swap_apply_right _ _
  simp only [binaryState,diagR,Matrix.diagonal_apply,rotate,label,Matrix.of_apply,
    Fintype.sum_bool,Bool.false_eq_true,↓reduceIte,sw]
  by_cases h : k=l
  · subst l
    simp only [binaryMass,ite_true]
    split_ifs <;> simp only [← sq,sq_sqrt hp.1,sq_sqrt (sub_nonneg.mpr hp.2)] <;> ring
  · simp only [ite_eq_right h]
    split_ifs <;> simp_all

variable {W : Type} [Fintype W]

/-- None skips a query. A pair of bits selects the reference or target
and the forward or inverse call, coherently on each workspace sector. -/
def query (flags : W → Option (Bool × Bool)) (U V : Prep d) (x : StateVec (W × Fin d)) :
    StateVec (W × Fin d) :=
  fun ((w,k),b) => match flags w with
  | none => x ((w,k),b)
  | some (ref,dir) =>
    let M := if ref then V else U
    let R := if dir then M else Mᵀ
    (R *ᵥ (fun (j,t) => x ((w,j),t))) (k,b)

def directions (flags : W → Option (Bool × Bool)) (z : W × Fin d) : Option Bool :=
  match flags z.1 with
  | some (true,dir) => some dir
  | _ => none

lemma rotate_apply (dir : Bool) (k : Fin d) (b : Bool) (p : ℝ) (x : Fin d × Bool → ℝ) :
    ((if dir then rotate d p else (rotate d p)ᵀ) *ᵥ x) (k,b) =
      let a := √p
      let c := if dir then √(1-p) else -√(1-p)
      if b then a*x (k,true)-c*x (k,false) else c*x (k,true)+a*x (k,false) := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,sum_eq_single k]
  · cases b <;> cases dir <;> simp [rotate,Fintype.sum_bool] <;> ring
  · intro j _ hj
    cases dir <;> simp [rotate,hj,Ne.symm hj]
  · simp

lemma query_rotate (flags : W → Option (Bool × Bool)) (p : ℝ) (x : StateVec (W × Fin d)) :
    query flags (rotate d 1) (rotate d p) x = call (directions flags) p x := by
  funext ⟨⟨w,k⟩,b⟩
  cases e : flags w with
  | none => simp [query,call,directions,e]
  | some z =>
    obtain ⟨r,t⟩ := z
    cases r <;> simp only [query,e,Bool.false_eq_true,↓reduceIte,rotate_apply,call,directions]
    <;> cases b <;> cases t <;> simp

structure Procedure (d : ℕ) (W : Type) [Fintype W] where
  init : StateVec (W × Fin d)
  unit : energy init = 1
  flags : ℕ → W → Option (Bool × Bool)
  gates : ℕ → FreeGate (W × Fin d)
  readout : Set ℝ → StateVec (W × Fin d)
  valid : ∀ I i, readout I i ∈ Set.Icc (0:ℝ) 1
  disjoint : ∀ I J, Disjoint I J → ∀ i, readout I i + readout J i ≤ 1

def Procedure.evolve (C : Procedure d W) (U V : Prep d) : ℕ → StateVec (W × Fin d)
  | 0 => C.init
  | m+1 => (C.gates m).map (query (C.flags m) U V (C.evolve U V m))

def Procedure.prob (C : Procedure d W) (U V : Prep d) (n : ℕ) (I : Set ℝ) :=
  ∑ i, C.readout I i * (C.evolve U V n i)^2

def Procedure.restrict (C : Procedure d W) (I : Set ℝ) : Circuit (W × Fin d) :=
  ⟨C.init,C.unit,fun m => directions (C.flags m), C.gates,C.readout I,C.valid I⟩

lemma Procedure.reduce (C : Procedure d W) (I : Set ℝ) (p : ℝ) (n : ℕ) :
    C.evolve (rotate d 1) (rotate d p) n = (C.restrict I).run p n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Procedure.evolve,Circuit.run,query_rotate,ih]
    rfl

lemma Procedure.failure (C : Procedure d W) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    {I J : Set ℝ} (hd : Disjoint I J) (n : ℕ) :
    (C.restrict I).accept p n + (C.restrict J).accept p n ≤ 1 := by
  unfold Circuit.accept
  rw [← C.reduce,← C.reduce,← sum_add_distrib]
  have ht := (C.restrict I).unit_run hp n
  rw [← C.reduce] at ht
  apply le_trans _ ht.le
  apply sum_le_sum
  intro i _
  rw [← add_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (C.disjoint I J hd i)

theorem purified_bound {r : ℕ} (hr : 2 ≤ r) (hd : r ≤ d) {κ ε : ℝ} (hk : 1 < κ) (he : 0 < ε)
    (hu : ε ≤ 1/4) (hl : ε ≤ log κ/4)
    (C : Procedure d W) (i j : Fin d) (hij : i ≠ j)
    (success : ∀ (A B : DensityMatrix d) (U V : Prep d), prepares i j U A → prepares i j V B →
      B.mat.rank ≤ r → A.mat ≤ (κ:ℂ) • B.mat →
        2/3 ≤ C.prob U V n (Set.Icc (entropyD A B-ε) (entropyD A B+ε))) :
    √(2/17) / 3 * (√(κ-1) / ε) ≤ (n:ℝ) := by
  let p := 1/κ
  let q := (1+14*ε/5)/κ
  obtain ⟨hp,hpq,hq,hkp,hkq,hgap⟩ := binary_witness hk he hu hl
  have hd' : Disjoint (goodOutputs p ε) (goodOutputs q ε) := by
    apply Set.disjoint_left.mpr
    intro x ha hb
    change 2*ε < -log p - -log q at hgap
    linarith only [ha.1,hb.2,hgap]
  have hs (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hdx : 1 ≤ κ*x) :
      2/3 ≤ (C.restrict (goodOutputs x ε)).accept x n := by
    have h := success _ _ _ _ (rotate_prepares i j (p:=1) ⟨zero_le_one,le_rfl⟩)
      (rotate_prepares i j hx) ((binary_rank i j hx).trans hr)
      (binary_dominance i j (zero_lt_one.trans hk) hx hdx)
    rw [binary_entropyD hij hx,Procedure.prob,C.reduce (goodOutputs x ε)] at h
    exact h
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,(hpq.trans hq).le⟩
  have hq' : q ∈ Set.Icc (0:ℝ) 1 := ⟨(hp.trans hpq).le,hq.le⟩
  refine query_converse hk he hu hl (C.restrict (goodOutputs p ε)) (hs p hp' hkp) ?_
  change (C.restrict (goodOutputs p ε)).accept q n ≤ _
  linarith only [C.failure hq' hd' n,hs q hq' hkq]

/-! Realification of a complex coherent procedure on the real
preparations above. Gates can be arbitrary complex unitary matrices.
The final coordinate readout includes measuring registers followed by
randomized classical processing. -/

abbrev Wire (W : Type) (d : ℕ) := (W × Fin d) × Bool
abbrev Wave (W : Type) (d : ℕ) := Wire W d → ℂ

def splitWave (x : Wave W d) : StateVec ((W × Bool) × Fin d) :=
  fun (((w,c),i),b) => if c then (x ((w,i),b)).re else (x ((w,i),b)).im

def mergeWave (x : StateVec ((W × Bool) × Fin d)) : Wave W d :=
  fun ((w,i),b) => ⟨x (((w,true),i),b),x (((w,false),i),b)⟩

lemma merge_split (x : Wave W d) : mergeWave (splitWave x) = x := by
  funext ⟨⟨w,i⟩,b⟩;rfl

lemma split_merge (x : StateVec ((W × Bool) × Fin d)) : splitWave (mergeWave x) = x := by
  funext ⟨⟨⟨w,c⟩,i⟩,b⟩
  cases c <;> rfl

def liftRead (r : StateVec (W × Fin d)) : StateVec ((W × Bool) × Fin d) :=
  fun (((w,_),i),b) => r ((w,i),b)

lemma split_read (x : Wave W d) (r : StateVec (W × Fin d)) :
    ∑ i, liftRead r i * splitWave x i ^ 2 = ∑ i, r i * Complex.normSq (x i) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,liftRead,splitWave,
    Bool.false_eq_true,↓reduceIte,Complex.normSq_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro i _
  ring

lemma split_norm (x : Wave W d) :
    (energy (splitWave x):ℂ) = star x ⬝ᵥ x := by
  have h := split_read x (fun _ => 1)
  simp only [liftRead,one_mul] at h
  rw [energy,h]
  simp only [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,dotProduct,Pi.star_apply,
    Complex.star_def]

variable [DecidableEq W]

lemma unitary_energy (U : Matrix (Wire W d) (Wire W d) ℂ) (hu : Uᴴ * U = 1)
    (x : Wave W d) : energy (splitWave (U *ᵥ x)) = energy (splitWave x) := by
  apply Complex.ofReal_injective
  rw [split_norm,split_norm,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,hu,Matrix.one_mulVec]

def unitaryGate (U : Matrix (Wire W d) (Wire W d) ℂ) (hu : Uᴴ * U = 1) :
    FreeGate ((W × Bool) × Fin d) where
  map x := splitWave (U *ᵥ mergeWave x)
  norm x := by rw [unitary_energy U hu,split_merge]
  iso x y := by
    have hs (u v : Wave W d) : splitWave u - splitWave v = splitWave (u-v) := by
      funext ⟨⟨⟨w,c⟩,i⟩,b⟩
      cases c <;> rfl
    rw [chord,chord,hs,← Matrix.mulVec_sub,unitary_energy U hu,← hs,split_merge,split_merge]

def complexQuery (flags : W → Option (Bool × Bool)) (U V : Prep d) (x : Wave W d) : Wave W d :=
  fun ((w,k),b) => match flags w with
  | none => x ((w,k),b)
  | some (ref,dir) =>
    let M := if ref then V else U
    let R := if dir then M else Mᵀ
    (R.map Complex.ofReal *ᵥ (fun (j,t) => x ((w,j),t))) (k,b)

lemma split_query (flags : W → Option (Bool × Bool)) (U V : Prep d) (x : Wave W d) :
    query (fun z : W × Bool => flags z.1) U V (splitWave x) =
      splitWave (complexQuery flags U V x) := by
  funext ⟨⟨⟨w,c⟩,k⟩,b⟩
  cases e : flags w with
  | none => simp [query,complexQuery,splitWave,e]
  | some z =>
    obtain ⟨r,t⟩ := z
    cases c <;> simp [query,complexQuery,splitWave,e,Matrix.mulVec,dotProduct,
      Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im]

structure ComplexProcedure (d : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  init : Wave W d
  unit : ∑ i, Complex.normSq (init i) = 1
  flags : ℕ → W → Option (Bool × Bool)
  gates : ℕ → Matrix (Wire W d) (Wire W d) ℂ
  unitary : ∀ m, (gates m)ᴴ * gates m = 1
  readout : Set ℝ → StateVec (W × Fin d)
  valid : ∀ I i, readout I i ∈ Set.Icc (0:ℝ) 1
  disjoint : ∀ I J, Disjoint I J → ∀ i, readout I i + readout J i ≤ 1

def ComplexProcedure.evolve (C : ComplexProcedure d W) (U V : Prep d) : ℕ → Wave W d
  | 0 => C.init
  | m+1 => C.gates m *ᵥ complexQuery (C.flags m) U V (C.evolve U V m)

def ComplexProcedure.realForm (C : ComplexProcedure d W) : Procedure d (W × Bool) where
  init := splitWave C.init
  unit := by
    have h := split_read C.init (fun _ => 1)
    simp only [liftRead,one_mul,C.unit] at h
    exact h
  flags m z := C.flags m z.1
  gates m := unitaryGate _ (C.unitary m)
  readout I := liftRead (C.readout I)
  valid I i := C.valid I ((i.1.1.1,i.1.2),i.2)
  disjoint I J h i := C.disjoint I J h ((i.1.1.1,i.1.2),i.2)

lemma ComplexProcedure.coupling (C : ComplexProcedure d W) (U V : Prep d) (m : ℕ) :
    C.realForm.evolve U V m = splitWave (C.evolve U V m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Procedure.evolve,ComplexProcedure.evolve,ih]
    change splitWave (_ *ᵥ mergeWave (query (fun z : W × Bool => C.flags m z.1) U V _)) = _
    rw [split_query,merge_split]

/-- Theorem 6(a), query bound for coherent complex circuits. It is
enough to succeed for every real preparation with one auxiliary qubit,
even when the intervening gates and workspace are fully complex. -/
theorem coherent_bound {r : ℕ} (hr : 2 ≤ r) (hd : r ≤ d) {κ ε : ℝ} (hk : 1 < κ) (he : 0 < ε)
    (hu : ε ≤ 1/4) (hl : ε ≤ log κ/4)
    (C : ComplexProcedure d W) (i j : Fin d) (hij : i ≠ j)
    (success : ∀ (A B : DensityMatrix d) (U V : Prep d), prepares i j U A → prepares i j V B →
      B.mat.rank ≤ r → A.mat ≤ (κ:ℂ) • B.mat →
        2/3 ≤ ∑ k, C.readout (Set.Icc (entropyD A B-ε) (entropyD A B+ε)) k *
          Complex.normSq (C.evolve U V n k)) :
    √(2/17) / 3 * (√(κ-1) / ε) ≤ (n:ℝ) := by
  apply purified_bound hr hd hk he hu hl C.realForm i j hij
  intro A B U V ha hb hr' h
  rw [Procedure.prob,C.coupling]
  exact (success A B U V ha hb hr' h).trans_eq (split_read _ _).symm

/-! Finite adaptive measurements. A history records one instrument
outcome after each query. Multiple Kraus operators for one outcome
may be kept as separate records with identical future controls. A
stopped path uses inactive flags. Each branch carries its unnormalized
amplitudes, so the sum of squared norms is the Born probability. -/

variable {B : Type} [Fintype B] [DecidableEq B]
abbrev Hist (B : Type) (m : ℕ) := Fin m → B
abbrev Ops (W : Type) (d : ℕ) := Matrix (Wire W d) (Wire W d) ℂ
def sector {H : Type} (x : Wave (H × W) d) (h : H) : Wave W d :=
  fun ((w,i),b) => x (((h,w),i),b)

lemma split_sectors {H : Type} [Fintype H] (x : Wave (H × W) d) :
    energy (splitWave x) = ∑ h, energy (splitWave (sector x h)) := by
  apply Complex.ofReal_injective
  simp only [split_norm,Complex.ofReal_sum,dotProduct,Pi.star_apply,Fintype.sum_prod_type,sector]

lemma instrument_energy (K : B → Ops W d) (hk : ∑ b, (K b)ᴴ * K b = 1)
    (x : Wave W d) :
    ∑ b, energy (splitWave ((K b) *ᵥ x)) = energy (splitWave x) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,split_norm,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,← dotProduct_sum,← Matrix.sum_mulVec,hk,Matrix.one_mulVec]

structure Adaptive (d : ℕ) (W B : Type) [Fintype W] [DecidableEq W] [Fintype B] where
  init : Wave (Hist B 0 × W) d
  unit : ∑ i, Complex.normSq (init i) = 1
  flags : ∀ m, Hist B m × W → Option (Bool × Bool)
  op : ∀ m, Hist B m → B → Ops W d
  complete : ∀ m h, ∑ b, (op m h b)ᴴ * op m h b = 1
  readout : ∀ m, Set ℝ → StateVec ((Hist B m × W) × Fin d)
  valid : ∀ m I i, readout m I i ∈ Set.Icc (0:ℝ) 1
  disjoint : ∀ m I J, Disjoint I J → ∀ i, readout m I i + readout m J i ≤ 1

def Adaptive.branch (C : Adaptive d W B) (m : ℕ) (x : Wave (Hist B m × W) d) :
    Wave (Hist B (m+1) × W) d :=
  fun (((g,w),i),b) =>
    let h : Hist B m := fun j => g j.succ
    (C.op m h (g 0) *ᵥ sector x h) ((w,i),b)

lemma Adaptive.isometry (C : Adaptive d W B) (m : ℕ) (x : Wave (Hist B m × W) d) :
    energy (splitWave (C.branch m x)) = energy (splitWave x) := by
  rw [split_sectors,split_sectors x,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => B))
    (fun h => energy (splitWave (sector (C.branch m x) h))), Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun h _ => ?_
  have he (b : B) :
      sector (C.branch m x) (Fin.cons b h) = C.op m h b *ᵥ sector x h := by
    funext ⟨⟨w,i⟩,t⟩
    simp [sector,Adaptive.branch]
  simp only [Fin.consEquiv_apply,he]
  exact instrument_energy _ (C.complete m h) _

lemma Adaptive.branch_chord (C : Adaptive d W B) (m : ℕ) (x y : Wave (Hist B m × W) d) :
    chord (splitWave (C.branch m x)) (splitWave (C.branch m y)) =
      chord (splitWave x) (splitWave y) := by
  have h : C.branch m x - C.branch m y = C.branch m (x-y) := by
    funext ⟨⟨⟨g,w⟩,i⟩,b⟩
    have hs (g : Hist B m) : sector (x-y) g = sector x g - sector y g := rfl
    simp only [Pi.sub_apply,Adaptive.branch,hs,Matrix.mulVec_sub]
  have ht {H : Type} (u v : Wave H d) : splitWave u - splitWave v = splitWave (u-v) := by
    funext ⟨⟨⟨w,c⟩,i⟩,b⟩
    cases c <;> rfl
  rw [chord,chord,ht,ht,h,C.isometry]

def Adaptive.run (C : Adaptive d W B) (U V : Prep d) : (m : ℕ) → Wave (Hist B m × W) d
  | 0 => C.init
  | m+1 => C.branch m (complexQuery (C.flags m) U V (C.run U V m))

def Adaptive.state (C : Adaptive d W B) (p : ℝ) (m : ℕ) :=
  splitWave (C.run (rotate d 1) (rotate d p) m)

lemma Adaptive.unit_state (C : Adaptive d W B) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    energy (C.state p m) = 1 := by
  induction m with
  | zero =>
    have h := split_read C.init (fun _ => 1)
    simp only [liftRead,one_mul,C.unit] at h
    exact h
  | succ m ih =>
    rw [Adaptive.state,Adaptive.run,C.isometry,← split_query,query_rotate,call_unit _ hp]
    exact ih

lemma Adaptive.hybrid (C : Adaptive d W B) {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    chord (C.state p m) (C.state q m) ≤ m * √(distanceSq p q) := by
  induction m with
  | zero => simp [Adaptive.state,Adaptive.run,chord,energy]
  | succ m ih =>
    rw [Adaptive.state,Adaptive.state,Adaptive.run,Adaptive.run,C.branch_chord,
      ← split_query,← split_query,query_rotate,query_rotate,Nat.cast_succ,add_mul,one_mul]
    let dir : ((Hist B m × W) × Bool) × Fin d → Option Bool :=
      directions (fun z => C.flags m z.1)
    apply (chord_triangle _ (call dir p (C.state q m)) _).trans
    change chord (call dir p (C.state p m)) (call dir p (C.state q m)) +
      chord _ (call dir q (C.state q m)) ≤ _
    rw [call_iso _ hp]
    exact add_le_add ih (call_change _ _ _ (C.unit_state hq m))

def Adaptive.prob (C : Adaptive d W B) (U V : Prep d) (m : ℕ) (I : Set ℝ) :=
  ∑ i, C.readout m I i * Complex.normSq (C.run U V m i)

lemma Adaptive.separation (C : Adaptive d W B) {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (m : ℕ) {I J : Set ℝ} (hd : Disjoint I J)
    (h₀ : 2/3 ≤ C.prob (rotate d 1) (rotate d p) m I)
    (h₁ : 2/3 ≤ C.prob (rotate d 1) (rotate d q) m J) :
    1/3 ≤ m * √(distanceSq p q) := by
  let f := liftRead (C.readout m I)
  let g := liftRead (C.readout m J)
  have hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1 := fun i => C.valid m I ((i.1.1.1,i.1.2),i.2)
  have hg : ∀ i, f i + g i ≤ 1 := fun i => C.disjoint m I J hd ((i.1.1.1,i.1.2),i.2)
  have hb : (∑ i, f i * C.state q m i ^ 2) + (∑ i, g i * C.state q m i ^ 2) ≤ 1 := by
    rw [← sum_add_distrib]
    apply le_trans _ (C.unit_state hq m).le
    exact sum_le_sum fun i _ => by rw [← add_mul];exact mul_le_of_le_one_left (sq_nonneg _) (hg i)
  have ht := decision_bound (C.state p m) (C.state q m) f
    (C.unit_state hp m) (C.unit_state hq m) hf
  have hl := (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt ht))
  have hu := hl.trans (C.hybrid hp hq m)
  have ha : 2/3 ≤ ∑ i, f i * C.state p m i ^ 2 := h₀.trans_eq (split_read _ _).symm
  have hc : 2/3 ≤ ∑ i, g i * C.state q m i ^ 2 := h₁.trans_eq (split_read _ _).symm
  linarith only [hu,hb,ha,hc]

lemma adaptive_test {r : ℕ} (hr : 2 ≤ r) {κ ε : ℝ} (hk : 1 < κ)
    {p q : ℝ} (hp' : p ∈ Set.Icc (0:ℝ) 1) (hq' : q ∈ Set.Icc (0:ℝ) 1)
    (hkp : 1 ≤ κ*p) (hkq : 1 ≤ κ*q) (hgap : 2*ε < -log p - -log q)
    (C : Adaptive d W B) (i j : Fin d) (hij : i ≠ j)
    (success : ∀ (A B : DensityMatrix d) (U V : Prep d), prepares i j U A → prepares i j V B →
      B.mat.rank ≤ r → A.mat ≤ (κ:ℂ) • B.mat →
        2/3 ≤ C.prob U V n (Set.Icc (entropyD A B-ε) (entropyD A B+ε))) :
    1/3 ≤ n * √(distanceSq p q) := by
  have hd' : Disjoint (goodOutputs p ε) (goodOutputs q ε) := by
    apply Set.disjoint_left.mpr
    intro x ha hb
    change 2*ε < -log p - -log q at hgap
    linarith only [ha.1,hb.2,hgap]
  have hs (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hdx : 1 ≤ κ*x) :
      2/3 ≤ C.prob (rotate d 1) (rotate d x) n (goodOutputs x ε) := by
    have h := success _ _ _ _ (rotate_prepares i j (p:=1) ⟨zero_le_one,le_rfl⟩)
      (rotate_prepares i j hx) ((binary_rank i j hx).trans hr)
      (binary_dominance i j (zero_lt_one.trans hk) hx hdx)
    rw [binary_entropyD hij hx] at h
    exact h
  exact C.separation hp' hq' n hd' (hs p hp' hkp) (hs q hq' hkq)

theorem full_range_query {r : ℕ} (hr : 2 ≤ r) (_hd : r ≤ d) {κ ε : ℝ} (hk : 2 ≤ κ) (he : 0 < ε)
    (hu : ε < 1) (hl : ε < log κ/2)
    (C : Adaptive d W B) (i j : Fin d) (hij : i ≠ j)
    (success : ∀ (A B : DensityMatrix d) (U V : Prep d), prepares i j U A → prepares i j V B →
      B.mat.rank ≤ r → A.mat ≤ (κ:ℂ) • B.mat →
        2/3 ≤ C.prob U V n (Set.Icc (entropyD A B-ε) (entropyD A B+ε))) :
    √κ / (3 * √44 * ε) ≤ (n:ℝ) := by
  obtain ⟨p,q,hp,hq,hkp,hkq,hgap,hclose⟩ := full_range_binary hk he hu hl
  have hb := adaptive_test (n:=n) hr (by linarith : 1 < κ) hp hq hkp hkq hgap C i j hij success
  have hg := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) hb 2
  have hn : 0 ≤ distanceSq p q := by unfold distanceSq;positivity
  rw [mul_pow,sq_sqrt hn] at hg
  have hm := hg.trans (mul_le_mul_of_nonneg_left hclose (sq_nonneg _))
  have hk' : 0 < κ := by linarith
  rw [← mul_div_assoc,le_div_iff₀ hk'] at hm
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [div_pow,mul_pow,mul_pow,sq_sqrt hk'.le,sq_sqrt (by norm_num : (0:ℝ) ≤ 44),
    div_le_iff₀ (by positivity)]
  linarith only [hm]

theorem adaptive_bound {r : ℕ} (hr : 2 ≤ r) (hd : r ≤ d) {κ ε : ℝ} (hk : 1 < κ) (he : 0 < ε)
    (hu : ε ≤ 1/4) (hl : ε ≤ log κ/4)
    (C : Adaptive d W B) (i j : Fin d) (hij : i ≠ j)
    (success : ∀ (A B : DensityMatrix d) (U V : Prep d), prepares i j U A → prepares i j V B →
      B.mat.rank ≤ r → A.mat ≤ (κ:ℂ) • B.mat →
        2/3 ≤ C.prob U V n (Set.Icc (entropyD A B-ε) (entropyD A B+ε))) :
    √(2/17) / 3 * (√(κ-1) / ε) ≤ (n:ℝ) := by
  let p := 1/κ
  let q := (1+14*ε/5)/κ
  obtain ⟨hp,hpq,hq,hkp,hkq,hgap⟩ := binary_witness hk he hu hl
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,(hpq.trans hq).le⟩
  have hq' : q ∈ Set.Icc (0:ℝ) 1 := ⟨(hp.trans hpq).le,hq.le⟩
  have hb := adaptive_test (n:=n) hr hk hp' hq' hkp hkq hgap C i j hij success
  unfold p q at hb
  have hc := boundary_close hk he hu hl
  have hg := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) hb 2
  have hn : 0 ≤ distanceSq (1/κ) ((1+14*ε/5)/κ) := by unfold distanceSq; positivity
  rw [mul_pow,sq_sqrt hn] at hg
  have hm := hg.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hk)] at hm
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [mul_pow,div_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2/17),
    sq_sqrt (sub_nonneg.mpr hk.le),← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hm,hk]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
