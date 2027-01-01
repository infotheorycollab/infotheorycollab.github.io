import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Adaptive
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Spectral

/-! Subsampling a tensor power with a deterministic budget. Each success
of an independent coin spends one copy. On excess we use a fixed state. -/
noncomputable section
open Matrix Finset Real
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Toss
open Recovery (Op Hist power)
open Product
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {t : ℝ}

abbrev Mask (n : ℕ) := Fin n → Bool
def coin (t : ℝ) (b : Bool) := if b then t else 1-t
def weight (t : ℝ) (b : Mask n) := ∏ i, coin t (b i)
def used (b : Mask n) := ∑ i, if b i then 1 else (0:ℕ)
def cap (n : ℕ) (t : ℝ) := ⌊48*n*t⌋₊
def kept (t : ℝ) (b : Mask n) : Mask n := if used b ≤ cap n t then b else fun _ => false

lemma weight_nonneg (ht : t ∈ Set.Icc (0:ℝ) 1) (b : Mask n) : 0 ≤ weight t b :=
  prod_nonneg fun _ _ => by unfold coin;split; exact ht.1;exact sub_nonneg.mpr ht.2

lemma total (n : ℕ) (t : ℝ) : ∑ b : Mask n, weight t b=1 := by
  rw [show weight t (n:=n) = fun b => ∏ i, coin t (b i) from rfl,← Fintype.prod_sum]
  simp [coin]

lemma cost (n : ℕ) (t : ℝ) : ∑ b : Mask n, weight t b * used b = n*t := by
  have he (i : Fin n) :
      ∑ b : Mask n, weight t b*(if b i then 1 else 0)=t := by
    let f (j : Fin n) (a : Bool) := coin t a*(if i=j then if a then 1 else 0 else 1)
    have hf (b : Mask n) : ∏ j, f j (b j) = weight t b*(if b i then 1 else 0) := by
      unfold f weight; rw [prod_mul_distrib]; congr 1; simp
    simp_rw [← hf]
    have h (j : Fin n) : ∑ a, f j a=if i=j then t else 1 := by
      by_cases hi : i=j <;> simp [f,coin,hi]
    rw [← Fintype.prod_sum]
    simp_rw [h];simp
  simp only [used,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum]
  rw [sum_comm]
  simp_rw [he];simp

lemma excess (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    ∑ b : Mask n, (if cap n t < used b then weight t b else 0) ≤ 1/48 := by
  have hp := Nat.lt_floor_add_one (48*n*t)
  have hh : 0 < (cap n t:ℝ)+1 := by positivity
  apply le_of_mul_le_mul_left _ hh
  rw [mul_sum]
  refine le_trans (b:=(∑ b : Mask n, weight t b * used b)) (sum_le_sum ?_) ?_
  · intro b _
    split
    · rename_i h
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h : (cap n t:ℝ)+1 ≤ used b)
        (weight_nonneg ht _)
    rw [mul_zero]
    exact mul_nonneg (weight_nonneg ht _) (Nat.cast_nonneg _)
  rw [cost]
  unfold cap
  linarith

lemma bound (ht : t ∈ Set.Icc (0:ℝ) 1) (b : Mask n) :
    (used (kept t b):ℝ) ≤ 48*n*t := by
  unfold kept
  split
  · rename_i h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le
      (mul_nonneg (by positivity) ht.1))
  simpa [used] using mul_nonneg (show 0 ≤ 48*(n:ℝ) by positivity) ht.1

def branch (A B : Op D) (b : Mask n) : Op (Hist n D) :=
  tensor (H:=fun _ => D) (fun i => if b i then B else A)

omit [Fintype D] [DecidableEq D] in
lemma expand (n : ℕ) (t : ℝ) (A B : Op D) :
    power n (((1-t:ℝ):ℂ) • A + (t:ℂ) • B) =
      ∑ b : Mask n, (weight t b:ℂ) • branch A B b := by
  ext x y
  let f (i : Fin n) (a : Bool) := (coin t a:ℂ) *
    (if a then B else A) (x i) (y i)
  have hf (i) : ∑ a, f i a = (((1-t:ℝ):ℂ) • A + (t:ℂ) • B) (x i) (y i) := by
    simp [f,coin,add_comm]
  simp only [power, Matrix.of_apply]
  simp_rw [← hf]
  rw [Fintype.prod_sum]
  simp only [f,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib,
    weight,Complex.ofReal_prod,branch,tensor,Matrix.of_apply]


lemma branch_pos {A B : Op D} (ha : A.PosSemidef) (hb : B.PosSemidef) (b : Mask n) :
    (branch A B b).PosSemidef := by
  exact tensor_pos (fun i => by split; exact hb; exact ha)

lemma branch_trace {A B : Op D} (ha : A.trace=1) (hb : B.trace=1) (b : Mask n) :
    (branch A B b).trace=1 := by
  rw [branch,tensor_trace]
  exact prod_eq_one fun i _ => by split; exact hb; exact ha

lemma effect {A M : Op D} (ha : A.PosSemidef) (ht : A.trace=1)
    (he : 0 ≤ M) (he' : M ≤ 1) : (M*A).trace.re ∈ Set.Icc (0:ℝ) 1 := by
  have h := Observation.expectation_nonneg (sub_nonneg.mpr he') ha
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,ht,Complex.sub_re,Complex.one_re] at h
  exact ⟨Observation.expectation_nonneg he ha,sub_nonneg.mp h⟩

lemma truncate (ht : t ∈ Set.Icc (0:ℝ) 1) {A B : Op D}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (ha' : A.trace=1) (hb' : B.trace=1)
    {M : Op (Hist n D)} (he : 0 ≤ M) (he' : M ≤ 1) :
    (M*power n (((1-t:ℝ):ℂ) • A + (t:ℂ) • B)).trace.re - 1/48 ≤
      ∑ b : Mask n, weight t b * (M*branch A B (kept t b)).trace.re := by
  have hm (b : Mask n) := effect (branch_pos ha hb b) (branch_trace ha' hb' b) he he'
  apply (sub_le_sub_left (excess ht n) _).trans
  rw [expand,Matrix.mul_sum,trace_sum,Complex.re_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro b _
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  split
  · exact le_trans (sub_nonpos.mpr (mul_le_of_le_one_right (weight_nonneg ht _) (hm b).2))
      (mul_nonneg (weight_nonneg ht _) (hm _).1)
  rename_i h
  simp [kept, le_of_not_gt h]
open Spectral Hinge InfoTheory
variable {d : ℕ}

def pad (d : ℕ) : Matrix (Fin (d+1)) (Fin d) ℂ :=
  Matrix.of fun i j => if i=j.succ then 1 else 0

lemma pad_iso (d : ℕ) : (pad d)ᴴ*pad d=1 := by
  ext i j
  simp [Matrix.mul_apply,pad,Matrix.one_apply,eq_comm]

lemma pad_mat (ω : DensityMatrix d) : pad d*ω.mat*(pad d)ᴴ=affix 0 ω.mat := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply,pad,affix,eq_comm (a:=(0:Fin (d+1)))]

lemma base (hd : 0 < d) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (fixed d p).PosSemidef ∧ (fixed d p).trace=1 := by
  have h : fixed d p = diagR (a d p ∘ finSuccEquiv d) := by
    rw [affix_diag,fixed]
    congr 1
    ext i j
    by_cases h : i=j <;> simp [a,diagR,h]
  rw [h,diagR]
  constructor
  · rw [posSemidef_diagonal_iff]
    intro i
    rw [Complex.zero_le_real,Function.comp_apply]
    cases finSuccEquiv d i
    · exact sub_nonneg.mpr hp.2
    exact div_nonneg hp.1 (Nat.cast_nonneg _)
  rw [trace_diagonal,← Complex.ofReal_sum]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp (finSuccEquiv d) (a d p)]
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Fintype.sum_option]
  simp [a, mul_div_cancel₀ _ hn]

theorem recipe (hd : 0 < d) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (u : Param) :
    let t := q*u.val
    t ∈ Set.Icc (0:ℝ) q ∧
    ∃ C : Op (Fin (d+1)), C.PosSemidef ∧ C.trace=1 ∧
      ∀ ω : DensityMatrix d, mixed ω q u =
        ((1-t:ℝ):ℂ) • C + (t:ℂ) • (pad d*ω.mat*(pad d)ᴴ) := by
  intro t
  have ht : t ≤ u.val := mul_le_of_le_one_left u.property.1.le hq.2
  have hn : 0 < 1-t := by linarith [u.property.2]
  let p := q*(1-u.val)/(1-t)
  have hp : p ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (mul_nonneg hq.1 (by linarith [u.property.2])) hn.le
    have he : t=q*u.val := rfl
    exact (div_le_iff₀ hn).mpr (by linarith [hq.2])
  have ha : (1-t)*(1-p)=1-q := by
    have he : t=q*u.val := rfl
    unfold p
    field_simp
    ring_nf
    linarith
  have hb : (1-t)*(p/d)=q*(1-u.val)/d := by
    unfold p
    rw [← mul_div_assoc, mul_div_cancel₀ _ hn.ne']
  obtain ⟨hc,hc'⟩ := base hd hp
  refine ⟨⟨mul_nonneg hq.1 u.property.1.le,mul_le_of_le_one_right hq.1 (by linarith [u.property.2])⟩,
    fixed d p,hc,hc',?_⟩
  intro ω
  rw [pad_mat,mixed,fixed]
  have ht' : q*u.val=t := rfl
  rw [ht',← ha,← hb,Complex.ofReal_mul,Complex.ofReal_mul]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [affix,of_apply,Matrix.add_apply,Matrix.smul_apply,Fin.cases_zero,
      Fin.cases_succ,smul_eq_mul,mul_zero,add_zero,mul_assoc]
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Toss
