module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Qutrit
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
/-! Tensor powers and isometric compression of a negative exclusive block. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix
open scoped Matrix MatrixOrder ComplexOrder

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ]

def tensor (k : ℕ) (A : Matrix ι κ ℂ) : Matrix (Fin k → ι) (Fin k → κ) ℂ :=
  of fun i j => ∏ l, A (i l) (j l)

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype ν] in
theorem tensor_mul (k : ℕ) (A : Matrix ι κ ℂ) (B : Matrix κ ν ℂ) :
    tensor k (A*B) = tensor k A * tensor k B := by
  ext i j
  simp only [tensor, of_apply, Matrix.mul_apply, Finset.prod_mul_distrib,
    Fintype.prod_sum (κ := fun _ : Fin k => κ)]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem tensor_star (k : ℕ) (A : Matrix ι κ ℂ) : tensor k Aᴴ = (tensor k A)ᴴ := by
  ext i j
  simp [tensor]

omit [Fintype ι] in
theorem tensor_one (k : ℕ) : tensor k (1 : Op ι) = 1 := by
  ext i j
  simp only [tensor, of_apply, Matrix.one_apply, Fintype.prod_boole, funext_iff]
  split <;> simp_all

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem tensor_smul (k : ℕ) (a : ℂ) (A : Matrix ι κ ℂ) :
    tensor k (a • A) = a^k • tensor k A := by
  ext i j
  simp [tensor, Finset.prod_mul_distrib]

omit [DecidableEq ι] in
theorem tensor_trace (k : ℕ) (A : Op ι) : (tensor k A).trace = A.trace^k := by
  have h := Fintype.prod_sum (κ := fun _ : Fin k => ι) (fun _ i => A i i)
  simpa [tensor, trace] using h.symm

theorem tensor_psd (k : ℕ) {A : Op ι} (ha : A.PosSemidef) : (tensor k A).PosSemidef := by
  let D := CFC.sqrt A
  have hd : D * D = A := CFC.sqrt_mul_sqrt_self A ha.nonneg
  have hsa : Dᴴ = D := (CFC.sqrt_nonneg A).isSelfAdjoint
  have h := posSemidef_conjTranspose_mul_self (tensor k D)
  rwa [← tensor_star, hsa, ← tensor_mul, hd] at h

omit [Fintype κ] in
theorem iso_effect {E : Matrix ι κ ℂ} (he : Eᴴ * E = 1) {T : Op ι} (ht : Effect T) :
    Effect (Eᴴ * T * E) := by
  refine ⟨ht.1.conjTranspose_mul_mul_same E, ?_⟩
  have h := ht.2.conjTranspose_mul_mul_same E
  rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, he] at h

theorem lift_effect {E : Matrix ι κ ℂ} (he : Eᴴ * E = 1) {T : Op κ} (ht : Effect T) :
    Effect (E * T * Eᴴ) := by
  have hp : Effect (E*Eᴴ) := by
    apply projection_effect
    · rw [conjTranspose_mul, conjTranspose_conjTranspose]
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc E Eᴴ E, he, Matrix.mul_one]
  refine ⟨ht.1.mul_mul_conjTranspose_same E, ?_⟩
  have h := hp.2.add (ht.2.mul_mul_conjTranspose_same E)
  rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← add_sub_assoc, sub_add_cancel] at h

/-- E is the inclusion of the common support. R lives on that support, while
S may have an additional orthogonal flag block of arbitrary dimension. -/
theorem compress_optimum {E : Matrix ι κ ℂ} (he : Eᴴ * E = 1)
    {D B : Op κ} {Y : Op ι} (hy : Y.PosSemidef) (hyE : Y * E = E * B)
    {a : ℝ} (ho : Optimum (D-B) a) :
    Optimum (E*D*Eᴴ - Y) a := by
  have hC : Eᴴ * Y = B * Eᴴ := by
    have hb : B = Eᴴ * Y * E := by rw [Matrix.mul_assoc, hyE, ← Matrix.mul_assoc, he, Matrix.one_mul]
    have hsa : Bᴴ = B := by rw [hb]; exact (hy.conjTranspose_mul_mul_same E).isHermitian
    simpa only [conjTranspose_mul, show Yᴴ = Y from hy.isHermitian, hsa] using
      congrArg conjTranspose hyE
  have hpos : (Y - E * B * Eᴴ).PosSemidef := by
    have h := hy.conjTranspose_mul_mul_same (1-E*Eᴴ)
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc E Eᴴ Y, hC, ← Matrix.mul_assoc E B Eᴴ,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← Matrix.mul_assoc Y E Eᴴ, hyE,
      ← Matrix.mul_assoc (E*B*Eᴴ) E Eᴴ, Matrix.mul_assoc (E*B) Eᴴ E, he,
      Matrix.mul_one, sub_self, sub_zero] at h
    exact h
  constructor
  · intro T ht
    have hu := ho.1 _ (iso_effect he ht)
    have hh := positivePairing ht.1 hpos
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at hh
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
    have heq (A : Op κ) : (T * (E * A * Eᴴ)).trace = (Eᴴ * T * E * A).trace := by
      rw [← Matrix.mul_assoc, trace_mul_cycle, Matrix.mul_assoc (Eᴴ*T) E A]
    rw [heq] at hh
    rw [heq]
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at hu
    linarith
  · obtain ⟨T,ht,hv⟩ := ho.2
    refine ⟨_, lift_effect he ht, ?_⟩
    rw [Matrix.mul_assoc (E*T) Eᴴ, Matrix.mul_assoc E T, trace_mul_comm E,
      Matrix.mul_assoc T, Matrix.mul_assoc Eᴴ, Matrix.sub_mul, Matrix.mul_assoc (E*D),
      he, Matrix.mul_one, hyE, ← Matrix.mul_sub, ← Matrix.mul_assoc Eᴴ E, he, Matrix.one_mul]
    exact hv

open Lean in
run_cmd do
  for n in #[``tensor_psd, ``tensor_trace, ``compress_optimum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Exact testing on k qutrits with arbitrary collective effects. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix
open scoped Matrix MatrixOrder ComplexOrder

def words (k : ℕ) (p q : ℝ) (i : Fin k → Fin 2) : ℝ :=
  ∏ l, ![p,q] (i l)

def zeroSet (k : ℕ) : (Fin k → Fin 2) ≃ Finset (Fin k) where
  toFun i := Finset.univ.filter (fun l => i l = 0)
  invFun s l := if l ∈ s then 0 else 1
  left_inv i := by
    funext l
    simp
    generalize i l = a
    fin_cases a <;> simp
  right_inv s := by ext l; simp

theorem word_eq (k : ℕ) (p q : ℝ) (i : Fin k → Fin 2) :
    words k p q i = copies k p q (zeroSet k i) := by
  have h (j : Fin 2) : ![p,q] j = if j = 0 then p else q := by fin_cases j <;> simp
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun l => i l = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  simp only [words, h, Finset.prod_ite, Finset.prod_const, copies, zeroSet, Equiv.coe_fn_mk]
  rw [show k - (Finset.univ.filter fun l => i l = 0).card =
    (Finset.univ.filter fun l => ¬ i l = 0).card from Nat.sub_eq_of_eq_add (hc.symm.trans (Nat.add_comm _ _))]

theorem words_sum (k : ℕ) {p q : ℝ} (hpq : p+q = 1) : ∑ i, words k p q i = 1 := by
  simp_rw [word_eq]
  rw [Equiv.sum_comp (zeroSet k), copies_sum, hpq, one_pow]

theorem words_resolvent (k : ℕ) (p q w z c : ℝ) :
    resolvent (words k p q) (words k w z) c = resolvent (copies k p q) (copies k w z) c := by
  unfold resolvent
  simp_rw [word_eq]
  exact Equiv.sum_comp (zeroSet k) (fun s => copies k w z s / (copies k p q s + c))

theorem words_pos (k : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (i : Fin k → Fin 2) :
    0 < words k p q i := by rw [word_eq]; exact copies_pos k hp hq _

theorem tensor_law (k : ℕ) (p q : ℝ) :
    tensor k (lawDiag ![p,q]) = lawDiag (words k p q) := by
  ext i j
  simp only [tensor, of_apply, lawDiag, diagonal_apply, Fintype.prod_ite_zero, words,
    Complex.ofReal_prod, funext_iff]
  split <;> simp_all

theorem tensor_ket (k : ℕ) {w z : ℝ} (hw : ∀ i, 0 < ![w,z] i) :
    tensor k (ket (amplitude ![w,z])) = ket (amplitude (words k w z)) := by
  have h (i : Fin k → Fin 2) :
      amplitude (words k w z) i = ∏ l, amplitude ![w,z] (i l) := by
    unfold amplitude words
    rw [Real.sqrt_prod _ (fun l _ => (hw (i l)).le), Complex.ofReal_prod]
  ext i j
  simp [tensor, ket, vecMulVec, h, Finset.prod_mul_distrib]

def emb : Matrix (Fin 2 ⊕ Unit) (Fin 2) ℂ := fromRows 1 0

theorem emb_iso : embᴴ * emb = 1 := by
  simp [emb, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

theorem emb_R (p q : ℝ) : qR p q = emb * lawDiag ![p,q] * embᴴ := by
  simp [qR, joinOp, emb, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul]
  ext i j
  cases i <;> cases j <;> simp

theorem emb_S (s w z : ℝ) : qS s w z * emb = emb * ((s : ℂ) • ket (amplitude ![w,z])) := by
  simp [qS, joinOp, emb, fromBlocks_mul_fromRows, fromRows_mul]
  ext i j
  cases i <;> simp

variable {g s p q w z : ℝ}

def difference (k : ℕ) (s p q w z t : ℝ) :=
  tensor k (qR p q) - (t : ℂ) • tensor k (qS s w z)

theorem Family.reduce (h : Family g s p q w z) (k : ℕ) {t a : ℝ} (ht : 0 ≤ t)
    (ho : Optimum (perturb (words k p q) (words k w z) (t*s^k)) a) :
    Optimum (difference k s p q w z t) a := by
  have he : (tensor k emb)ᴴ * tensor k emb = 1 := by
    rw [← tensor_star, ← tensor_mul, emb_iso, tensor_one]
  rw [difference, emb_R, tensor_mul, tensor_mul, tensor_star, tensor_law]
  apply compress_optimum he ((tensor_psd k h.states.2.1).smul
    (show (0 : ℂ) ≤ t by exact_mod_cast ht)) _ ho
  rw [Matrix.smul_mul, ← tensor_mul, emb_S, tensor_mul, tensor_smul,
    tensor_ket k h.weight_pos, Matrix.mul_smul, smul_smul, Complex.ofReal_mul,
    Complex.ofReal_pow, Matrix.mul_smul]

theorem Family.above (h : Family g s p q w z) (k : ℕ) {t : ℝ} (ht : 1/g^k < t) :
    ∃! c, 0 < c ∧ binomialS k p q w z c = 1/(t*s^k) ∧
      Optimum (difference k s p q w z t) (1-t*s^k+c) := by
  have hg : 0 < g := by linarith [h.hg]
  have hs := h.hs
  have ht0 : 0 < t := lt_trans (by positivity) ht
  have he : 1/(t*s^k) < resolvent (words k p q) (words k w z) 0 := by
    rw [words_resolvent, copies_zero, h.hr, div_pow, ← div_div,
      div_lt_div_iff_of_pos_right (by positivity), div_lt_iff₀ ht0]
    linarith [(div_lt_iff₀ (by positivity : 0 < g^k)).mp ht]
  have hd := words_pos k h.hp h.hq
  have hw := words_pos k h.hw h.hz
  have hd1 := words_sum k h.hpq
  have hw1 := words_sum k h.hwz
  obtain ⟨c,⟨hc,hr⟩,hu⟩ := positive_root hd hw hw1 (by positivity) he
  simp_rw [← copies_resolvent, ← words_resolvent]
  exact ⟨c, ⟨hc,hr,h.reduce k ht0.le (weighted_optimum hd hw hd1 hw1
    (by positivity) hc.le hr)⟩, fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩

theorem Family.below (h : Family g s p q w z) (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1/g^k) : Optimum (difference k s p q w z t) (1-t*s^k) := by
  have hg : 0 < g := by linarith [h.hg]
  have hs := h.hs
  apply h.reduce k ht
  apply weighted_below (words_pos k h.hp h.hq) (words_pos k h.hw h.hz)
    (words_sum k h.hpq) (words_sum k h.hwz) (b := s^k/g^k) (by positivity)
  · rw [le_div_iff₀ (by positivity : 0 < g^k)]
    nlinarith [mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : 0 < g^k)).mp ht') (pow_pos hs k).le]
  · rw [words_resolvent, copies_zero, h.hr, div_pow, one_div, inv_div]

open Lean in
run_cmd do
  for n in #[``Family.above, ``Family.below] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! From the secular equation to the exact two-copy separation criterion. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix
open scoped Matrix MatrixOrder ComplexOrder

variable {g s p q w z : ℝ}

theorem Family.reverse_all (h : Family g s p q w z) (k : ℕ) {t : ℝ} (ht : g^k ≤ t) :
    Optimum (tensor k (qS s w z) - (t : ℂ) • tensor k (qR p q)) (1-s^k) := by
  have hg : 0 < g := by linarith [h.hg]
  have ht0 := lt_of_lt_of_le (pow_pos hg k) ht
  have ho := h.below k (by positivity : 0 ≤ 1/t)
    (div_le_div_of_nonneg_left zero_le_one (pow_pos hg k) ht)
  have hneg := scale_optimum ht0.le (reverse_optimum ho)
  have hd : (difference k s p q w z (1/t)).trace = 1 - ((1/t : ℝ) : ℂ) := by
    rw [difference, trace_sub, trace_smul, tensor_trace, tensor_trace, h.states.1.2,
      h.states.2.2, one_pow, smul_eq_mul, mul_one]
  rw [hd, Complex.sub_re, Complex.one_re, Complex.ofReal_re, difference, neg_sub,
    smul_sub, smul_smul, Complex.ofReal_div, Complex.ofReal_one, mul_one_div,
    div_self (by exact_mod_cast ht0.ne'), one_smul] at hneg
  convert hneg using 1
  field_simp
  ring

theorem classical_formula (hg : 1 < g) (hs : 0 < s) (hu : s < 1) :
    classicalTwo g (1-s) = 1-s^2 + s^2*(g-1)/(g+1) := by
  have hg0 : 0 < g := by linarith
  have hδ := sub_pos.mpr hu
  let c := s/(1+g)
  have hc : 0 < c := by unfold c; positivity
  have hgc : c ≤ g*c := by nlinarith
  have h2 := mul_self_le_mul_self hc.le hgc
  have hcan : canon g (1-s) = ![1-s,g*c,c,0] := by simp [canon,c]
  unfold classicalTwo
  rw [hcan]
  norm_num [Fin.sum_univ_succ, Fin.rev, mul_comm c (g*c),
    max_eq_left (sub_nonneg.mpr h2), max_eq_right (sub_nonpos.mpr h2),
    max_eq_left (mul_nonneg hδ.le hδ.le), max_eq_left (mul_nonneg hδ.le hc.le),
    max_eq_left (mul_nonneg hc.le hδ.le), max_eq_left (mul_nonneg hδ.le (hc.le.trans hgc)),
    max_eq_left (mul_nonneg (hc.le.trans hgc) hδ.le)]
  simp only [max_eq_right (neg_nonpos.mpr (mul_nonneg hδ.le hδ.le)),
    max_eq_right (neg_nonpos.mpr (mul_nonneg hδ.le hc.le)),
    max_eq_right (neg_nonpos.mpr (mul_nonneg hc.le hδ.le)),
    max_eq_right (neg_nonpos.mpr (mul_nonneg hδ.le (hc.le.trans hgc))),
    max_eq_right (neg_nonpos.mpr (mul_nonneg (hc.le.trans hgc) hδ.le))]
  unfold c
  field_simp
  ring

def excessRoot (g s : ℝ) := s^2*(g-1)/(g+1)

theorem Family.sign (h : Family g s p q w z) :
    1/s^2 < binomialS 2 p q w z (excessRoot g s) ↔ 1-1/g < 1-s := by
  have hv : 0 < g-1 := sub_pos.mpr h.hg
  have ha : p*z+q*w = A s (g-1)/(2+(g-1)) := by
    rw [h.ha, A, show 1+(g-1) = g by ring, show 2+(g-1) = g+1 by ring]
  have hm : p*q = M s/(2+(g-1)) := by
    rw [h.hm, M, show 2+(g-1) = g+1 by ring]
  have hx := two_sign h.hp h.hq h.hpq h.hwz h.hs h.hu hv hm ha
  rw [L, show 2+(g-1) = g+1 by ring, show 1+(g-1) = g by ring] at hx
  exact hx

theorem Family.threshold (h : Family g s p q w z) :
    ∃ a, Optimum (difference 2 s p q w z 1) a ∧
      (classicalTwo g (1-s) < a ↔ 1-1/g < 1-s) := by
  have hg : 0 < g := by linarith [h.hg]
  have hs := h.hs
  have hg1 := h.hg
  have ht : 1/g^2 < 1 := (div_lt_iff₀ (by positivity : 0 < g^2)).mpr (by nlinarith)
  obtain ⟨c,⟨hc,hr,ho⟩,_⟩ := h.above 2 ht
  rw [one_mul] at hr ho
  refine ⟨_, ho, ?_⟩
  rw [classical_formula h.hg h.hs h.hu, add_lt_add_iff_left, ← h.sign, ← hr]
  change excessRoot g s < c ↔ _
  have he : 0 < excessRoot g s := by
    unfold excessRoot
    exact div_pos (mul_pos (by positivity) (sub_pos.mpr h.hg)) (by positivity)
  rw [← copies_resolvent, ← copies_resolvent]
  exact ((resolvent_decreases (copies_pos 2 h.hp h.hq)
    (copies_pos 2 h.hw h.hz)).lt_iff_gt hc.le he.le).symm

/-- Uniform construction for every admissible g and δ. Both local optima and
the sharp threshold refer to actual finite complex matrices. -/
theorem qutrit_separation {g δ : ℝ} (hg : 1 < g) (hd : 0 < δ) (hu : δ < 1) :
    ∃ ρ σ : Op (Fin 2 ⊕ Unit), State ρ ∧ State σ ∧
      Optimum (ρ - (g : ℂ) • σ) δ ∧ Optimum (σ - (g : ℂ) • ρ) δ ∧
      ∃ a, Optimum (tensor 2 ρ - tensor 2 σ) a ∧
        (classicalTwo g δ < a ↔ 1-1/g < δ) := by
  obtain ⟨p,q,w,z,h⟩ := family_exists hg (sub_pos.mpr hu) (by linarith)
  obtain ⟨a,ha,he⟩ := h.threshold
  refine ⟨_,_,h.states.1,h.states.2, ?_, ?_,a, ?_, ?_⟩
  · simpa using h.forward_exact
  · simpa using h.reverse_exact le_rfl
  · simpa [difference] using ha
  · simpa using he

open Lean in
run_cmd do
  for n in #[``Family.reverse_all, ``qutrit_separation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Explicit test, rank, and score for a general diagonal rank-one perturbation. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix
open scoped Matrix MatrixOrder ComplexOrder
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem projection_rank {P : Op ι} (hp : P*P = P) :
    P.trace = (P.rank : ℂ) := by
  have h : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hp]
  have he := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr h).trace
  rw [Matrix.trace_toLin'_eq] at he
  exact he

def secVec (d w : ι → ℝ) (c : ℝ) (i : ι) : ℂ := amplitude w i / ((d i+c : ℝ) : ℂ)
def second (d w : ι → ℝ) (c : ℝ) := ∑ i, w i / (d i+c)^2

omit [DecidableEq ι] in
theorem secVec_pairings {d w : ι → ℝ} (hw : ∀ i, 0 < w i) (c : ℝ) :
    star (amplitude w) ⬝ᵥ secVec d w c = (resolvent d w c : ℂ) ∧
    star (secVec d w c) ⬝ᵥ amplitude w = (resolvent d w c : ℂ) ∧
    star (secVec d w c) ⬝ᵥ secVec d w c = (second d w c : ℂ) := by
  unfold dotProduct resolvent second
  refine ⟨?_, ?_, ?_⟩ <;> rw [Complex.ofReal_sum] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> rw [Pi.star_apply, Complex.ofReal_div]
  · rw [secVec, ← mul_div_assoc, amplitude_norm _ hw]
  · rw [secVec, star_div₀, show star ((d i+c : ℝ) : ℂ) = ((d i+c : ℝ) : ℂ) by simp,
      div_mul_eq_mul_div, amplitude_norm _ hw]
  · rw [secVec, star_div₀, show star ((d i+c : ℝ) : ℂ) = ((d i+c : ℝ) : ℂ) by simp,
      div_mul_div_comm, amplitude_norm _ hw, Complex.ofReal_pow, sq]

omit [DecidableEq ι] in
theorem resolvent_derivative {d w : ι → ℝ} (hd : ∀ i, 0 < d i) {c : ℝ} (hc : 0 ≤ c) :
    HasDerivAt (resolvent d w) (-second d w c) c := by
  unfold resolvent second
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((hasDerivAt_id' c).const_add (d i)).inv (add_pos_of_pos_of_nonneg (hd i) hc).ne'
  simpa [div_eq_mul_inv] using h.const_mul (w i)

def testOp (d w : ι → ℝ) (c : ℝ) : Op ι :=
  1 - (second d w c : ℂ)⁻¹ • ket (secVec d w c)

variable [Nonempty ι] {d w : ι → ℝ} {c : ℝ}

omit [DecidableEq ι] in
theorem second_pos (hd : ∀ i, 0 < d i) (hw : ∀ i, 0 < w i) (hc : 0 ≤ c) :
    0 < second d w c :=
  Finset.sum_pos (fun i _ => div_pos (hw i) (pow_pos (add_pos_of_pos_of_nonneg (hd i) hc) _))
    Finset.univ_nonempty

theorem test_projection (hd : ∀ i, 0 < d i) (hw : ∀ i, 0 < w i) (hc : 0 ≤ c) :
    let P := testOp d w c
    Effect P ∧ P*P = P ∧ P.trace = Fintype.card ι - (1 : ℂ) := by
  intro P
  let Y := (second d w c : ℂ)⁻¹ • ket (secVec d w c)
  have hn := second_pos hd hw hc
  have hne : (second d w c : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hy : Y.PosSemidef := (ket_psd _).smul
    (inv_nonneg.mpr (show (0 : ℂ) ≤ second d w c by exact_mod_cast hn.le))
  have he := (secVec_pairings (d := d) hw c).2.2
  have hyy : Y*Y = Y := by
    unfold Y ket
    rw [smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec, he, vecMulVec_smul,
      smul_smul _ (second d w c : ℂ), inv_mul_cancel₀ hne, one_smul]
  have hp : P*P = P := by
    change (1-Y)*(1-Y) = 1-Y
    rw [sub_mul, one_mul, mul_sub, mul_one, hyy, sub_self, sub_zero]
  refine ⟨projection_effect ?_ hp, hp, ?_⟩
  · change (1-Y)ᴴ = 1-Y
    rw [conjTranspose_sub, conjTranspose_one, show Yᴴ = Y from hy.isHermitian]
  · rw [show P = 1-Y from rfl, trace_sub, trace_one, show Y = _ from rfl,
      trace_smul, ket, trace_vecMulVec, dotProduct_comm, he, smul_eq_mul, inv_mul_cancel₀ hne]

theorem test_score (hd : ∀ i, 0 < d i) (hw : ∀ i, 0 < w i)
    (hd1 : ∑ i, d i = 1) (hw1 : ∑ i, w i = 1) (hc : 0 ≤ c) (t : ℝ) :
    let r := resolvent d w c
    (testOp d w c * perturb d w t).trace.re =
      1 - t + c + r*(t*r-1)/second d w c := by
  intro r
  obtain ⟨h₁,h₂,h₃⟩ := secVec_pairings (d := d) hw c
  have he : lawDiag d *ᵥ secVec d w c + (c : ℂ) • secVec d w c = amplitude w := by
    funext i
    have hn : (d i : ℂ) + c ≠ 0 := by exact_mod_cast (add_pos_of_pos_of_nonneg (hd i) hc).ne'
    simp only [Pi.add_apply, lawDiag, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, secVec,
      Complex.ofReal_add, ← add_mul, mul_div_cancel₀ _ hn]
  have hs : (ket (secVec d w c) * perturb d w t).trace =
      (r : ℂ) - c * (second d w c : ℂ) - t * (r : ℂ) * r := by
    rw [trace_mul_comm, ket, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, perturb,
      sub_mulVec, smul_mulVec, ket, vecMulVec_mulVec, op_smul_eq_smul, h₁, smul_smul,
      eq_sub_of_add_eq he, dotProduct_sub, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, h₂, h₃, smul_eq_mul, smul_eq_mul]
  have hn : (second d w c : ℂ) ≠ 0 := by exact_mod_cast (second_pos hd hw hc).ne'
  have hx : (testOp d w c * perturb d w t).trace =
      ((1 - t + c + r*(t*r-1)/second d w c : ℝ) : ℂ) := by
    rw [testOp, sub_mul, one_mul, trace_sub, perturb_trace hw hd1 hw1, smul_mul_assoc,
      trace_smul, hs, smul_eq_mul]
    push_cast
    field_simp
    ring
  rw [hx, Complex.ofReal_re]

open Lean in
run_cmd do
  for n in #[``projection_rank, ``test_projection, ``test_score, ``resolvent_derivative] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
