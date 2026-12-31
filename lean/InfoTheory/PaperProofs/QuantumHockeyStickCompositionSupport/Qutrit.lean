module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Roots
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
/-! An exact test against arbitrary complex local effects. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition

open Matrix
open scoped Matrix ComplexOrder MatrixOrder Kronecker

abbrev Op (ι : Type) := Matrix ι ι ℂ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Effect (T : Op ι) := T.PosSemidef ∧ (1 - T).PosSemidef
def State (R : Op ι) := R.PosSemidef ∧ R.trace = 1

def Private (R S : Op ι) (g δ : ℝ) :=
  ∀ T : Op ι, Effect T → (T * (R - (g : ℂ) • S)).trace.re ≤ δ

theorem positivePairing {X Y : Op ι} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  let D := CFC.sqrt Y
  have hd : D * D = Y := CFC.sqrt_mul_sqrt_self Y hY.nonneg
  have hsa : Dᴴ = D := (CFC.sqrt_nonneg Y).isSelfAdjoint
  rw [← hd, ← Matrix.mul_assoc, trace_mul_cycle]
  have h := (hX.conjTranspose_mul_mul_same D).trace_nonneg
  rw [hsa] at h
  exact (Complex.le_def.mp h).1

theorem private_of_split {R S X Y : Op ι} {g δ : ℝ}
    (hs : R - (g : ℂ) • S = X - Y) (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ht : X.trace.re ≤ δ) : Private R S g δ := by
  intro T hT
  have h := positivePairing hT.2 hx
  rw [sub_mul, one_mul, trace_sub, Complex.sub_re] at h
  rw [hs, mul_sub, trace_sub, Complex.sub_re]
  exact (sub_le_self _ (positivePairing hT.1 hy)).trans ((sub_nonneg.mp h).trans ht)

def ket (v : ι → ℂ) := vecMulVec v (star v)

omit [Fintype ι] [DecidableEq ι] in
theorem ket_psd (v : ι → ℂ) : (ket v).PosSemidef :=
  posSemidef_vecMulVec_self_star v

def x : ℂ := ↑(Real.sqrt 95)
@[simp] theorem x_star : star x = x := by simp [x]
@[simp] theorem x_conj : (starRingEnd ℂ) x = x := x_star
@[simp] theorem x_sq : x ^ 2 = 95 := by
  unfold x
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num
@[simp] theorem x_mul : x * x = 95 := by rw [← sq, x_sq]

abbrev Q3 := Op (Fin 3)
def R : Q3 := diagonal ![7/8,1/8,0]
def S : Q3 := !![19/48,x/48,0; x/48,5/48,0; 0,0,1/2]
def Flag : Q3 := diagonal ![0,0,1/2]

theorem flag_psd : Flag.PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num [Complex.le_def]

theorem R_state : State R := by
  refine ⟨PosSemidef.diagonal ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Complex.le_def]
  · norm_num [R, trace, Fin.sum_univ_succ]

theorem S_state : State S := by
  have h : S = (1/912 : ℂ) • ket ![19,x,0] + Flag := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, Flag, ket, vecMulVec, diagonal_apply, map_ofNat] <;> ring
  refine ⟨?_, by norm_num [S, trace, Fin.sum_univ_succ]⟩
  rw [h]
  exact ((ket_psd _).smul (by norm_num [Complex.le_def] : (0 : ℂ) ≤ 1/912)).add flag_psd

theorem forward : Private R S (9/7) (1/2) := by
  have hs : R - (((9 / 7 : ℝ) : ℂ)) • S =
      (1/240 : ℂ) • ket ![x,-5,0] -
      ((1/840 : ℂ) • ket ![5,x,0] + (9/7 : ℂ) • Flag) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R, S, Flag, ket, vecMulVec, diagonal_apply, map_ofNat] <;> ring
  exact private_of_split hs ((ket_psd _).smul (by norm_num [Complex.le_def]))
    (((ket_psd _).smul (by norm_num [Complex.le_def])).add (flag_psd.smul (by norm_num [Complex.le_def])))
    (by norm_num [trace, Fin.sum_univ_succ, ket, vecMulVec, x, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt])

theorem reverse : Private S R (9/7) (1/2) := by
  have hs : S - (((9 / 7 : ℝ) : ℂ)) • R =
      Flag - (1/1680 : ℂ) • ket ![35,-x,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R, S, Flag, ket, vecMulVec, diagonal_apply, map_ofNat] <;> ring
  exact private_of_split hs flag_psd ((ket_psd _).smul (by norm_num [Complex.le_def]))
    (by norm_num [Flag, trace, Fin.sum_univ_succ])


abbrev Two := Fin 3 × Fin 3
def bit (i : Two) : ℂ := if i.1 = 2 ∨ i.2 = 2 then 0 else 1
def block : Op Two := diagonal bit

/-- The printed vector multiplied by 24 · 153 / 64. -/
def v (i : Two) : ℂ := !![57,17*x,0; 17*x,255,0; 0,0,0] i.1 i.2
def cut : Op Two := (1/123184 : ℂ) • ket v
def joint : Op Two := block - cut

theorem v_norm : star v ⬝ᵥ v = 123184 := by
  norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ, map_ofNat, v]
  ring_nf
  norm_num

theorem cut_proj : cut * cut = cut := by
  unfold cut ket
  rw [smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec, v_norm, vecMulVec_smul,
    smul_smul, smul_smul]
  norm_num

theorem block_cut : block * cut = cut := by
  have hv : block *ᵥ v = v := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [block, bit, mulVec_diagonal, v]
  rw [cut, mul_smul_comm, ket, mul_vecMulVec, hv]

theorem block_sa : blockᴴ = block := by
  apply isHermitian_diagonal_of_self_adjoint
  funext i; rw [Pi.star_apply]
  unfold bit
  split <;> simp

theorem cut_sa : cutᴴ = cut :=
  ((ket_psd v).smul (by norm_num [Complex.le_def] : (0 : ℂ) ≤ 1/123184)).isHermitian

theorem joint_proj : joint * joint = joint := by
  have h : block * block = block := by
    rw [block, diagonal_mul_diagonal]
    congr 1
    funext i
    unfold bit
    split <;> simp
  have h' : cut * block = cut := by
    simpa only [conjTranspose_mul, cut_sa, block_sa] using congrArg conjTranspose block_cut
  rw [joint, sub_mul, mul_sub, mul_sub, h, h', block_cut, cut_proj, sub_self, sub_zero]

theorem joint_effect : Effect joint := by
  have h : jointᴴ = joint := by rw [joint, conjTranspose_sub, block_sa, cut_sa]
  constructor
  · simpa only [h, joint_proj] using posSemidef_conjTranspose_mul_self joint
  · have hh := posSemidef_conjTranspose_mul_self (1 - joint)
    rw [conjTranspose_sub, conjTranspose_one, h, sub_mul, one_mul, mul_sub, mul_one,
      joint_proj, sub_self, sub_zero] at hh
    exact hh

theorem v_R : (ket v * (R ⊗ₖ R)).trace = 152149/16 := by
  rw [trace_mul_comm, ket, mul_vecMulVec, trace_vecMulVec, R, diagonal_kronecker_diagonal]
  norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ, map_ofNat, v, mulVec_diagonal,
    diagonal_apply]
  ring_nf
  norm_num

theorem v_S : (ket v * (S ⊗ₖ S)).trace = 1951609/144 := by
  rw [trace_mul_comm, ket, mul_vecMulVec, trace_vecMulVec]
  norm_num [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ, map_ofNat, v, S,
    kroneckerMap_apply]
  ring_nf
  norm_num [show x^4 = 9025 by rw [show 4 = 2*2 from rfl, pow_mul, x_sq]; norm_num]

theorem joint_value : (joint * ((R ⊗ₖ R) - (S ⊗ₖ S))).trace = 3471535/4434624 := by
  have hr : (block * (R ⊗ₖ R)).trace = 1 := by
    norm_num [block, diagonal_mul, trace, R, bit, Fintype.sum_prod_type, Fin.sum_univ_succ]
  have hs : (block * (S ⊗ₖ S)).trace = 1/4 := by
    norm_num [block, diagonal_mul, trace, S, bit, Fintype.sum_prod_type, Fin.sum_univ_succ]
  rw [joint, cut, sub_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc,
    trace_sub, trace_sub, trace_sub, trace_smul, trace_smul, hr, hs, v_R, v_S]
  norm_num

def canon (g δ : ℝ) : Fin 4 → ℝ := ![δ,g*((1-δ)/(1+g)),(1-δ)/(1+g),0]

def classicalTwo (g δ : ℝ) :=
  ∑ i : Fin 4, ∑ j : Fin 4, max (canon g δ i * canon g δ j -
    canon g δ i.rev * canon g δ j.rev) 0

theorem classical_value : classicalTwo (9/7) (1/2) = 25/32 := by
  norm_num [classicalTwo, canon, Fin.sum_univ_succ, Fin.rev, max_def]

theorem two_copy_separation :
    ∃ ρ σ : Q3, State ρ ∧ State σ ∧ Private ρ σ (9/7) (1/2) ∧ Private σ ρ (9/7) (1/2) ∧
      ∃ T : Op Two, Effect T ∧ T * T = T ∧
        classicalTwo (9/7) (1/2) < (T * ((ρ ⊗ₖ ρ) - (σ ⊗ₖ σ))).trace.re := by
  exact ⟨R, S, R_state, S_state, forward, reverse, joint, joint_effect, joint_proj,
    by rw [joint_value, classical_value]; norm_num⟩

open Lean in
run_cmd do
  for n in #[``two_copy_separation, ``joint_value, ``classical_value] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Rank-one secular reduction over arbitrary finite complex Hilbert spaces. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix
open scoped Matrix MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An attained optimum over all complex effects. -/
def Optimum (H : Op ι) (a : ℝ) : Prop :=
  (∀ T : Op ι, Effect T → (T * H).trace.re ≤ a) ∧
  ∃ T : Op ι, Effect T ∧ (T * H).trace.re = a

theorem projection_effect {T : Op ι} (h : Tᴴ = T) (hp : T*T = T) : Effect T := by
  constructor
  · simpa only [h, hp] using posSemidef_conjTranspose_mul_self T
  · have hh := posSemidef_conjTranspose_mul_self (1 - T)
    rw [conjTranspose_sub, conjTranspose_one, h, sub_mul, one_mul, mul_sub, mul_one,
      hp, sub_self, sub_zero] at hh
    exact hh

theorem jordan_optimum {H X Y P : Op ι}
    (hs : H = X - Y) (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hp : Effect P) (hpx : P * X = X) (hpy : P * Y = 0) :
    Optimum H X.trace.re := by
  constructor
  · intro T ht
    have h := positivePairing ht.2 hx
    rw [sub_mul, one_mul, trace_sub, Complex.sub_re] at h
    rw [hs, mul_sub, trace_sub, Complex.sub_re]
    exact (sub_le_self _ (positivePairing ht.1 hy)).trans (sub_nonneg.mp h)
  · exact ⟨P, hp, by rw [hs, mul_sub, hpx, hpy, sub_zero]⟩

/-- If the secular equation gives a negative eigenvalue, the negative part is
rank one. The oblique projection Q along v onto ψ⊥ proves positivity of the
remaining part without appealing to eigenvalue interlacing. -/
theorem secular_optimum {D : Op ι} (hd : D.PosSemidef) {ψ v : ι → ℂ}
    {t c : ℝ} (hl : 0 ≤ c) (hv : v ≠ 0)
    (hroot : (t : ℂ) * (star ψ ⬝ᵥ v) = 1)
    (hres : D *ᵥ v + (c : ℂ) • v = ψ) :
    Optimum (D - (t : ℂ) • ket ψ) ((D - (t : ℂ) • ket ψ).trace.re + c) := by
  let H := D - (t : ℂ) • ket ψ
  let N := star v ⬝ᵥ v
  have hn : N ≠ 0 := by simpa [N, dotProduct_star_self_eq_zero] using hv
  let P := N⁻¹ • ket v
  have hpk : P.PosSemidef :=
    (ket_psd v).smul (inv_nonneg.mpr (dotProduct_star_self_nonneg _))
  have hpt : P.trace = 1 := by
    rw [show P = N⁻¹ • vecMulVec v (star v) from rfl, trace_smul, trace_vecMulVec,
      dotProduct_comm, smul_eq_mul, inv_mul_cancel₀ hn]
  have hpp : P * P = P := by
    unfold P ket
    rw [smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul,
      smul_smul N⁻¹ (star v ⬝ᵥ v), inv_mul_cancel₀ hn, one_smul]
  let X := H + (c : ℂ) • P
  have hsa : Xᴴ = X := by
    have hs : (ket ψ)ᴴ = ket ψ := (ket_psd ψ).isHermitian
    have hp : Pᴴ = P := hpk.isHermitian
    simp only [X, H, conjTranspose_add, conjTranspose_sub, conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hs, hp, show Dᴴ = D from hd.isHermitian]
  have hx : X *ᵥ v = 0 := by
    have hp : P *ᵥ v = v := by
      rw [show P = N⁻¹ • vecMulVec v (star v) from rfl, smul_mulVec,
        vecMulVec_mulVec, op_smul_eq_smul, smul_smul, inv_mul_cancel₀ hn, one_smul]
    unfold X H
    rw [add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, hp, ket,
      vecMulVec_mulVec, op_smul_eq_smul, smul_smul, hroot, one_smul, sub_add_eq_add_sub, hres, sub_self]
  have hxp : X * P = 0 := by
    unfold P ket
    rw [mul_smul_comm, mul_vecMulVec, hx, zero_vecMulVec, smul_zero]
  have hpx : P * X = 0 := by
    simpa only [conjTranspose_mul, hsa, show Pᴴ = P from hpk.isHermitian,
      conjTranspose_zero] using congrArg conjTranspose hxp
  let Q := 1 - (t : ℂ) • vecMulVec v (star ψ)
  have hxq : X * Q = X := by
    unfold Q
    rw [mul_sub, mul_one, mul_smul_comm, mul_vecMulVec, hx, zero_vecMulVec, smul_zero, sub_zero]
  have hqx : Qᴴ * X = X := by
    simpa only [conjTranspose_mul, hsa] using congrArg conjTranspose hxq
  have hkq : ket ψ * Q = 0 := by
    unfold Q ket
    rw [mul_sub, mul_one, mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul,
      smul_smul, hroot, one_smul, sub_self]
  have hc : (0 : ℂ) ≤ c := by exact_mod_cast hl
  have hpos : X.PosSemidef := by
    have h : (D + (c : ℂ) • P) * Q = X := by
      have he : D + (c : ℂ) • P = X + (t : ℂ) • ket ψ := by
        unfold X H
        rw [sub_add_eq_add_sub, sub_add_cancel]
      rw [he, add_mul, hxq, smul_mul_assoc, hkq, smul_zero, add_zero]
    have := (hd.add (hpk.smul hc)).conjTranspose_mul_mul_same Q
    rwa [Matrix.mul_assoc, h, hqx] at this
  have ht : X.trace.re = H.trace.re + c := by simp [X, trace_add, trace_smul, hpt]
  rw [← ht]
  apply jordan_optimum (Y := (c : ℂ) • P) (P := 1-P) (add_sub_cancel_right H _).symm
    hpos (hpk.smul hc)
  · exact ⟨(projection_effect hpk.isHermitian hpp).2, by simpa using hpk⟩
  · rw [sub_mul, one_mul, hpx, sub_zero]
  · rw [mul_smul_comm, sub_mul, one_mul, hpp, sub_self, smul_zero]

open Lean in
run_cmd do
  for n in #[``secular_optimum, ``jordan_optimum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Direct-sum calculus and the secular formula with arbitrary exclusive flags. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix
open scoped Matrix MatrixOrder ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def joinOp (A : Op ι) (B : Op κ) : Op (ι ⊕ κ) := fromBlocks A 0 0 B

omit [DecidableEq ι] [DecidableEq κ] in
theorem join_psd {A : Op ι} {B : Op κ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (joinOp A B).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨ha.isHermitian.fromBlocks (by simp) hb.isHermitian, ?_⟩
  intro y
  have h := add_nonneg (ha.dotProduct_mulVec_nonneg (y ∘ Sum.inl))
    (hb.dotProduct_mulVec_nonneg (y ∘ Sum.inr))
  simpa [joinOp, dotProduct, mulVec, Fintype.sum_sum_type, Function.comp_def] using h

theorem join_effect {A : Op ι} {B : Op κ} (ha : Effect A) (hb : Effect B) :
    Effect (joinOp A B) := by
  refine ⟨join_psd ha.1 hb.1, ?_⟩
  have h : 1 - joinOp A B = joinOp (1-A) (1-B) := by
    ext i j
    cases i <;> cases j <;> simp [joinOp, Matrix.one_apply]
  rw [h]
  exact join_psd ha.2 hb.2

omit [Fintype ι] [Fintype κ] in
theorem compress_effect {T : Op ι} (ht : Effect T) {f : κ → ι} (hf : Function.Injective f) :
    Effect (T.submatrix f f) := by
  refine ⟨ht.1.submatrix f, ?_⟩
  have h := ht.2.submatrix f
  rw [submatrix_sub] at h
  change ((1 : Op ι).submatrix f f - T.submatrix f f).PosSemidef at h
  rwa [submatrix_one _ hf] at h

omit [DecidableEq ι] [DecidableEq κ] in
theorem trace_join (T : Op (ι ⊕ κ)) (A : Op ι) (B : Op κ) :
    (T * joinOp A B).trace =
      (T.submatrix Sum.inl Sum.inl * A).trace +
      (T.submatrix Sum.inr Sum.inr * B).trace := by
  simp [trace, joinOp, Matrix.mul_apply, Fintype.sum_sum_type]

theorem join_optimum {A : Op ι} {B : Op κ} {a b : ℝ}
    (ha : Optimum A a) (hb : Optimum B b) : Optimum (joinOp A B) (a+b) := by
  constructor
  · intro T ht
    rw [trace_join, Complex.add_re]
    exact add_le_add (ha.1 _ (compress_effect ht Sum.inl_injective))
      (hb.1 _ (compress_effect ht Sum.inr_injective))
  · obtain ⟨P,hp,he⟩ := ha.2
    obtain ⟨Q,hq,hf⟩ := hb.2
    refine ⟨joinOp P Q, join_effect hp hq, ?_⟩
    rw [trace_join, Complex.add_re]
    exact congrArg₂ (· + ·) he hf

theorem neg_optimum {A : Op ι} (ha : A.PosSemidef) : Optimum (-A) 0 := by
  constructor
  · intro T ht
    rw [mul_neg, trace_neg, Complex.neg_re]
    exact neg_nonpos.mpr (positivePairing ht.1 ha)
  · exact ⟨0, ⟨PosSemidef.zero, by rw [sub_zero]; exact PosSemidef.one⟩, by simp⟩

theorem psd_optimum {A : Op ι} (ha : A.PosSemidef) : Optimum A A.trace.re := by
  exact jordan_optimum (P := 1) (sub_zero A).symm ha PosSemidef.zero
    ⟨PosSemidef.one, by rw [sub_self]; exact PosSemidef.zero⟩ (one_mul _) (one_mul _)

def amplitude (w : ι → ℝ) (i : ι) : ℂ := ↑(Real.sqrt (w i))

def lawDiag (d : ι → ℝ) := diagonal (fun i => (d i : ℂ))

def perturb (d w : ι → ℝ) (t : ℝ) :=
  lawDiag d - (t : ℂ) • ket (amplitude w)

omit [DecidableEq ι] [Fintype ι] in
theorem amplitude_norm (w : ι → ℝ) (hw : ∀ i, 0 < w i) (i : ι) :
    star (amplitude w i) * amplitude w i = (w i : ℂ) := by
  simp [amplitude, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hw i).le]

theorem perturb_trace {d w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hd : ∑ i, d i = 1) (hs : ∑ i, w i = 1) (t : ℝ) :
    (perturb d w t).trace = 1 - (t : ℂ) := by
  rw [perturb, trace_sub, trace_smul, ket, trace_vecMulVec, dotProduct_comm, lawDiag,
    trace_diagonal]
  simp only [dotProduct, Pi.star_apply, amplitude_norm w hw, ← Complex.ofReal_sum, hs, hd]
  simp

theorem weighted_optimum {d w : ι → ℝ} (hd : ∀ i, 0 < d i) (hw : ∀ i, 0 < w i)
    (hd1 : ∑ i, d i = 1) (hw1 : ∑ i, w i = 1) {t c : ℝ}
    (ht : 0 < t) (hc : 0 ≤ c) (hr : resolvent d w c = 1/t) :
    Optimum (perturb d w t) (1-t+c) := by
  let u : ι → ℂ := fun i => amplitude w i / ((d i + c : ℝ) : ℂ)
  have hroot : (t : ℂ) * (star (amplitude w) ⬝ᵥ u) = 1 := by
    have he : star (amplitude w) ⬝ᵥ u = (resolvent d w c : ℂ) := by
      unfold dotProduct resolvent
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.star_apply, show u i = _ from rfl, ← mul_div_assoc,
        amplitude_norm w hw, Complex.ofReal_div]
    rw [he, hr, Complex.ofReal_div, Complex.ofReal_one, mul_one_div,
      div_self (by exact_mod_cast ht.ne')]
  have hres : lawDiag d *ᵥ u + (c : ℂ) • u = amplitude w := by
    funext i
    have hn : (d i : ℂ) + c ≠ 0 := by exact_mod_cast (add_pos_of_pos_of_nonneg (hd i) hc).ne'
    simp only [Pi.add_apply, lawDiag, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, u,
      Complex.ofReal_add, ← add_mul, mul_div_cancel₀ _ hn]
  have hps : (lawDiag d).PosSemidef :=
    PosSemidef.diagonal (fun i => by change (0 : ℂ) ≤ d i; exact_mod_cast (hd i).le)
  have hu : u ≠ 0 := by intro h; simp [h] at hroot
  have ho := secular_optimum hps hc hu hroot hres
  change Optimum (perturb d w t) ((perturb d w t).trace.re + c) at ho
  simpa [perturb_trace hw hd1 hw1] using ho

theorem flagged_formula [Nonempty ι] {d w : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hw : ∀ i, 0 < w i) (hd1 : ∑ i, d i = 1) (hw1 : ∑ i, w i = 1)
    {t : ℝ} (ht : 0 < t) (he : 1/t < resolvent d w 0)
    {F : Op κ} (hf : F.PosSemidef) :
    ∃! c, 0 < c ∧ resolvent d w c = 1/t ∧
      Optimum (joinOp (perturb d w t) (-F)) (1-t+c) := by
  obtain ⟨c,⟨hc,hr⟩,hu⟩ := positive_root hd hw hw1 ht he
  refine ⟨c, ⟨hc,hr,?_⟩, fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩
  simpa using join_optimum (weighted_optimum hd hw hd1 hw1 ht hc.le hr) (neg_optimum hf)


omit [Fintype ι] in
theorem complement {T : Op ι} (ht : Effect T) : Effect (1-T) :=
  ⟨ht.2, by simpa using ht.1⟩

theorem reverse_optimum {A : Op ι} {a : ℝ} (h : Optimum A a) :
    Optimum (-A) (a - A.trace.re) := by
  constructor
  · intro T ht
    have he := h.1 _ (complement ht)
    rw [sub_mul, one_mul, trace_sub, Complex.sub_re] at he
    rw [mul_neg, trace_neg, Complex.neg_re]
    linarith
  · obtain ⟨T,ht,he⟩ := h.2
    exact ⟨_, complement ht, by
      rw [mul_neg, sub_mul, one_mul, trace_neg, trace_sub, Complex.neg_re,
        Complex.sub_re, he, neg_sub]⟩

theorem weighted_below {d w : ι → ℝ} (hd : ∀ i, 0 < d i) (hw : ∀ i, 0 < w i)
    (hd1 : ∑ i, d i = 1) (hw1 : ∑ i, w i = 1) {t b : ℝ}
    (hb : 0 < b) (ht : t ≤ b) (hr : resolvent d w 0 = 1/b) :
    Optimum (perturb d w t) (1-t) := by
  have ho := weighted_optimum hd hw hd1 hw1 hb le_rfl hr
  have hh : perturb d w t = perturb d w b + ((b-t : ℝ) : ℂ) • ket (amplitude w) := by
    rw [perturb, perturb, Complex.ofReal_sub, sub_smul, ← add_sub_assoc, sub_add_cancel]
  constructor
  · intro T hT
    have hz := (reverse_optimum ho).1 _ (complement hT)
    rw [perturb_trace hw hd1 hw1, mul_neg, trace_neg, Complex.neg_re] at hz
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, add_zero, sub_self] at hz
    have hk := positivePairing hT.2 ((ket_psd (amplitude w)).smul
      (show (0 : ℂ) ≤ ((b-t : ℝ) : ℂ) by exact_mod_cast sub_nonneg.mpr ht))
    have hn : 0 ≤ ((1-T)*perturb d w t).trace.re := by
      rw [hh, mul_add, trace_add, Complex.add_re]
      exact add_nonneg (neg_nonpos.mp hz) hk
    rw [sub_mul, one_mul, trace_sub, perturb_trace hw hd1 hw1, Complex.sub_re,
      Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hn
    exact sub_nonneg.mp hn
  · exact ⟨1, ⟨PosSemidef.one, by rw [sub_self]; exact PosSemidef.zero⟩, by rw [one_mul, perturb_trace hw hd1 hw1]; simp⟩

open Lean in
run_cmd do
  for n in #[``flagged_formula, ``join_optimum, ``psd_optimum, ``weighted_below] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! A subset of the k registers specifies exactly those copies in basis state zero. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Finset
open scoped Matrix MatrixOrder ComplexOrder

def copies (k : ℕ) (p q : ℝ) (s : Finset (Fin k)) := p^s.card * q^(k-s.card)

theorem copies_sum (k : ℕ) (p q : ℝ) : ∑ i, copies k p q i = (p+q)^k := by
  rw [add_pow]
  have h := sum_powerset_apply_card (x := (univ : Finset (Fin k))) (fun j => p^j*q^(k-j))
  simpa only [powerset_univ, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm (↑(Nat.choose _ _) : ℝ), copies] using h

theorem copies_pos (k : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (s : Finset (Fin k)) :
    0 < copies k p q s := by unfold copies; positivity

def binomialS (k : ℕ) (p q w z c : ℝ) :=
  ∑ j ∈ range (k+1), (k.choose j : ℝ)*(w^j*z^(k-j)/(p^j*q^(k-j)+c))

theorem copies_resolvent (k : ℕ) (p q w z c : ℝ) :
    resolvent (copies k p q) (copies k w z) c = binomialS k p q w z c := by
  have h := sum_powerset_apply_card (x := (univ : Finset (Fin k)))
    (fun j => w^j*z^(k-j)/(p^j*q^(k-j)+c))
  simpa only [powerset_univ, card_univ, Fintype.card_fin, nsmul_eq_mul,
    resolvent, copies, binomialS] using h

theorem copies_zero (k : ℕ) (p q w z : ℝ) :
    resolvent (copies k p q) (copies k w z) 0 = (w/p+z/q)^k := by
  rw [← copies_sum]
  unfold resolvent
  apply sum_congr rfl
  intro i _
  simp only [copies, add_zero, div_pow, div_mul_div_comm]

theorem copies_positive_root {κ : Type} [Fintype κ] [DecidableEq κ]
    (k : ℕ) {p q w z s g t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hw : 0 < w) (hz : 0 < z) (hpq : p + q = 1) (hwz : w + z = 1)
    (hs : 0 < s) (hg : 0 < g) (hrel : w/p + z/q = g/s)
    (ht : 1/g^k < t) {F : Op κ} (hf : F.PosSemidef) :
    ∃! c, 0 < c ∧ binomialS k p q w z c = 1/(t*s^k) ∧
      Optimum (joinOp (perturb (copies k p q) (copies k w z) (t*s^k)) (-F)) (1-t*s^k+c) := by
  have ht0 : 0 < t := lt_trans (by positivity) ht
  have he : 1/(t*s^k) < resolvent (copies k p q) (copies k w z) 0 := by
    rw [copies_zero, hrel, div_pow, ← div_div, div_lt_div_iff_of_pos_right (by positivity),
      div_lt_iff₀ ht0]
    linarith [(div_lt_iff₀ (by positivity : 0 < g^k)).mp ht]
  simp_rw [← copies_resolvent]
  exact flagged_formula (copies_pos k hp hq) (copies_pos k hw hz)
    (by rw [copies_sum, hpq, one_pow]) (by rw [copies_sum, hwz, one_pow]) (by positivity) he hf

theorem binomial_two (p q w z c : ℝ) :
    binomialS 2 p q w z c = secularMoment 1 p q w z c := by
  norm_num [binomialS, secularMoment, Finset.sum_range_succ, Nat.choose]
  ring

theorem two_rational {p q w z c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 < c)
    (hpq : p + q = 1) (hwz : w + z = 1) :
    let m := p*q
    let a := p*z+q*w
    binomialS 2 p q w z c = (a^2*m+c*(a*(2-a)-m)+c^2) /
      ((m+c)*((m+c)^2+c*(1-4*m))) := by
  intro m a
  have hd : (m+c)^2 + c*(1-4*m) = (p^2+c)*(q^2+c) := by
    unfold m
    rw [show q = 1-p by linarith]
    ring
  rw [hd, binomial_two]
  unfold m a secularMoment
  simp only [pow_one]
  field_simp
  rw [show q = 1-p by linarith, show z = 1-w by linarith]
  ring

theorem two_sign {p q w z s v : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) (hwz : w + z = 1) (hs : 0 < s) (hu : s < 1) (hv : 0 < v)
    (hm : p*q = M s/(2+v)) (ha : p*z+q*w = A s v/(2+v)) :
    1/s^2 < binomialS 2 p q w z (L s v/(2+v)) ↔ 1 - 1/(1+v) < 1-s := by
  have hc : 0 < L s v/(2+v) := by unfold L; positivity
  rw [two_rational hp hq hc hpq hwz]
  rw [hm, ha, ← (threshold hs hu hv).1]
  have hu' : 0 < 2+v := by positivity
  let m := M s/(2+v)
  let a := A s v/(2+v)
  let c := L s v/(2+v)
  have hn : a^2*m + c*(a*(2-a)-m)+c^2 = num s v/(2+v)^3 := by
    unfold a m c num
    field_simp
  have hd : (m+c)*((m+c)^2+c*(1-4*m)) = den s v/(2+v)^3 := by
    unfold m c den
    field_simp
  rw [hn, hd, div_div_div_cancel_right₀ (by positivity : (2+v)^3 ≠ 0)]

open Lean in
run_cmd do
  for n in #[``copies_positive_root, ``two_sign] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Exact two-way saturation on one qutrit, with the third coordinate an exclusive flag. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix
open scoped Matrix MatrixOrder ComplexOrder
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem scale_optimum {A : Op ι} {a c : ℝ} (hc : 0 ≤ c) (ha : Optimum A a) :
    Optimum ((c : ℂ) • A) (c*a) := by
  have h (T : Op ι) : (T * ((c : ℂ) • A)).trace.re = c * (T*A).trace.re := by
    rw [mul_smul_comm, trace_smul, smul_eq_mul]
    simp
  constructor
  · intro T ht
    rw [h]
    exact mul_le_mul_of_nonneg_left (ha.1 _ ht) hc
  · obtain ⟨T,ht,he⟩ := ha.2
    exact ⟨T, ht, by rw [h, he]⟩

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem join_sub (A B : Op ι) (C D : Op κ) (t : ℂ) :
    joinOp A C - t • joinOp B D = joinOp (A - t • B) (C - t • D) := by
  ext i j
  cases i <;> cases j <;> simp [joinOp]

omit [DecidableEq ι] [DecidableEq κ] in
theorem join_trace (A : Op ι) (B : Op κ) :
    (joinOp A B).trace = A.trace + B.trace := by
  simp [trace, Fintype.sum_sum_type, joinOp]

def qR (p q : ℝ) := joinOp (lawDiag ![p,q]) (0 : Op Unit)
def qS (s w z : ℝ) := joinOp ((s : ℂ) • ket (amplitude ![w,z])) (((1-s : ℝ) : ℂ) • (1 : Op Unit))

structure Family (g s p q w z : ℝ) : Prop where
  hg : 1 < g
  hs : 0 < s
  hu : s < 1
  hp : 0 < p
  hq : 0 < q
  hw : 0 < w
  hz : 0 < z
  hpq : p+q = 1
  hwz : w+z = 1
  hm : p*q = s*(1-s)/(g+1)
  ha : p*z+q*w = g*(1-s)/(g+1)
  hr : w/p+z/q = g/s

variable {g s p q w z : ℝ}

theorem family_exists (hg : 1 < g) (hs : 0 < s) (hu : s < 1) :
    ∃ p q w z, Family g s p q w z := by
  let m := (1-s)*(1-(1-s))/(g+1)
  let a := g*(1-s)/(g+1)
  let p := (1 + Real.sqrt (1-4*m))/2
  let q := 1-p
  let w := (p-a)/(p-q)
  let z := (a-q)/(p-q)
  have h : 0 < q ∧ q < a ∧ a < p ∧ p < 1 ∧ 0 < w ∧ w < 1 ∧ 0 < z ∧ z < 1 ∧
      w + z = 1 ∧ p*q = m ∧ p*z + q*w = a ∧ w/p + z/q = g/(1-(1-s)) :=
    parameters hg (by linarith : 0 < 1-s) (by linarith)
  obtain ⟨hq,hqa,hap,_,hw,_,hz,_,hwz,hm,ha,hr⟩ := h
  exact ⟨p,q,w,z,hg,hs,hu,by linarith,hq,hw,hz,by unfold q; ring,hwz,
    by simpa [m, mul_comm] using hm,ha,by simpa using hr⟩

theorem Family.diag_pos (h : Family g s p q w z) : ∀ i, 0 < ![p,q] i := by
  intro i
  fin_cases i
  · exact h.hp
  · exact h.hq

theorem Family.weight_pos (h : Family g s p q w z) : ∀ i, 0 < ![w,z] i := by
  intro i
  fin_cases i
  · exact h.hw
  · exact h.hz

theorem Family.states (h : Family g s p q w z) : State (qR p q) ∧ State (qS s w z) := by
  have h1 : (0 : ℂ) ≤ s := by exact_mod_cast h.hs.le
  have h2 : (0 : ℂ) ≤ ((1-s : ℝ) : ℂ) := by exact_mod_cast (sub_pos.mpr h.hu).le
  constructor
  · refine ⟨join_psd (PosSemidef.diagonal ?_) PosSemidef.zero, ?_⟩
    · intro i
      change (0 : ℂ) ≤ (![p,q] i : ℝ)
      exact_mod_cast (h.diag_pos i).le
    · rw [qR, join_trace, lawDiag, trace_diagonal, trace_zero, add_zero, ← Complex.ofReal_sum]
      simp [Fin.sum_univ_two, h.hpq]
  · refine ⟨join_psd ((ket_psd _).smul h1) (PosSemidef.one.smul h2), ?_⟩
    rw [qS, join_trace, trace_smul, trace_smul, ket, trace_vecMulVec, dotProduct_comm]
    have he : star (amplitude ![w,z]) ⬝ᵥ amplitude ![w,z] = 1 := by
      simp only [dotProduct, Pi.star_apply, amplitude_norm _ h.weight_pos,
        ← Complex.ofReal_sum]
      simp [Fin.sum_univ_two, h.hwz]
    rw [he]
    simp

theorem Family.forward_root (h : Family g s p q w z) :
    resolvent ![p,q] ![w,z] ((g-1)*s) = 1/(g*s) := by
  let c := (g-1)*s
  have hg : 0 < g := by linarith [h.hg]
  have hs := h.hs
  have hc := mul_pos (sub_pos.mpr h.hg) hs
  have hp := h.hp
  have hq := h.hq
  simp only [resolvent, Fin.sum_univ_two]
  change w/(p+c)+z/(q+c) = _
  have hc' : 0 < c := hc
  rw [div_add_div w z (by positivity : p+c ≠ 0) (by positivity : q+c ≠ 0),
    div_eq_div_iff (by positivity) (by positivity)]
  calc
    _ = (p*z+q*w+c*(w+z))*(g*s) := by ring
    _ = p*q + c*(p+q) + c^2 := by
      rw [h.ha, h.hwz, h.hm, h.hpq]
      unfold c
      field_simp
      ring
    _ = _ := by ring

theorem Family.forward_exact (h : Family g s p q w z) :
    Optimum (qR p q - (g : ℂ) • qS s w z) (1-s) := by
  have hg : 0 < g := by linarith [h.hg]
  have ho := weighted_optimum h.diag_pos h.weight_pos (by simp [Fin.sum_univ_two,h.hpq])
    (by simp [Fin.sum_univ_two,h.hwz]) (mul_pos hg h.hs)
    (mul_pos (sub_pos.mpr h.hg) h.hs).le h.forward_root
  have hf := neg_optimum ((PosSemidef.one (n := Unit) (R := ℂ)).smul
    (show (0 : ℂ) ≤ ((1-s : ℝ) : ℂ) by exact_mod_cast (sub_pos.mpr h.hu).le) |>.smul
    (show (0 : ℂ) ≤ g by exact_mod_cast hg.le))
  rw [qR, qS, join_sub, zero_sub, smul_smul, ← Complex.ofReal_mul]
  convert join_optimum ho hf using 1
  · rfl
  ring

theorem Family.reverse_exact (h : Family g s p q w z) {t : ℝ} (ht : g ≤ t) :
    Optimum (qS s w z - (t : ℂ) • qR p q) (1-s) := by
  have hg : 0 < g := by linarith [h.hg]
  have ht0 := hg.trans_le ht
  have hh : resolvent ![p,q] ![w,z] 0 = 1/(s/g) := by
    simp [resolvent, Fin.sum_univ_two, h.hr]
  have ho := weighted_below h.diag_pos h.weight_pos (by simp [Fin.sum_univ_two,h.hpq])
    (by simp [Fin.sum_univ_two,h.hwz]) (div_pos h.hs hg)
    (div_le_div_of_nonneg_left h.hs.le hg ht) hh
  have hrev := scale_optimum ht0.le (reverse_optimum ho)
  rw [perturb_trace h.weight_pos (by simp [Fin.sum_univ_two,h.hpq])
    (by simp [Fin.sum_univ_two,h.hwz])] at hrev
  have hmul : (t : ℂ) • -perturb ![p,q] ![w,z] (s/t) =
      (s : ℂ) • ket (amplitude ![w,z]) - (t : ℂ) • lawDiag ![p,q] := by
    rw [perturb, neg_sub, smul_sub, smul_smul, Complex.ofReal_div,
      mul_div_cancel₀ _ (by exact_mod_cast ht0.ne')]
  rw [hmul] at hrev
  have hf := psd_optimum ((PosSemidef.one (n := Unit) (R := ℂ)).smul
    (show (0 : ℂ) ≤ ((1-s : ℝ) : ℂ) by exact_mod_cast (sub_pos.mpr h.hu).le))
  rw [qR, qS, join_sub, smul_zero, sub_zero]
  convert join_optimum hrev hf using 1
  simp

open Lean in
run_cmd do
  for n in #[``family_exists, ``Family.states, ``Family.forward_exact, ``Family.reverse_exact] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
