module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Envelope

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}
variable {n : ℕ}

def multi (E : Fin n → Op J) : Op (Fin n → J) :=
  Matrix.of fun i j => ∏ k, E k (i k) (j k)

def wordVec (v : Fin n → J → ℂ) (i : Fin n → J) := ∏ k, v k (i k)

def sepEffect (M : Op (Fin n → J)) :=
  ∃ (Y : Type) (i : Fintype Y), letI := i; ∃ E : Y → Fin n → Op J,
    (∀ y k, (E y k).PosSemidef) ∧ ∑ y, multi (E y) = M

omit [DecidableEq J] in
theorem multi_mul (E F : Fin n → Op J) : multi E * multi F = multi (fun k => E k * F k) := by
  ext i j
  simp only [multi,Matrix.mul_apply,of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => J) fun k x => E k (i k) x * F k x (j k)).symm

omit [DecidableEq J] in
theorem multi_trace (E : Fin n → Op J) : (multi E).trace = ∏ k, (E k).trace := by
  simp only [multi,Matrix.trace,diag_apply,of_apply]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => J) fun k x => E k x x).symm

omit [DecidableEq J] in
theorem multi_vec (E : Fin n → Op J) (v : Fin n → J → ℂ) :
    multi E *ᵥ wordVec v = wordVec (fun k => E k *ᵥ v k) := by
  funext i
  simp only [multi,wordVec,mulVec,dotProduct,of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => J) fun k x => E k (i k) x * v k x).symm

omit [DecidableEq J] in
theorem multi_quad (E : Fin n → Op J) (v : Fin n → J → ℂ) :
    quad (multi E) (wordVec v) = ∏ k, quad (E k) (v k) := by
  rw [quad,multi_vec]
  simp only [wordVec,quad,dotProduct,Pi.star_apply,star_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => J)
    fun k x => star (v k x) * (E k *ᵥ v k) x).symm

omit [DecidableEq J] in
theorem multi_Q {E : Fin n → Op J} (hE : ∀ k, (E k).PosSemidef) (v : Fin n → J → ℂ) :
    Q (multi E) (wordVec v) = ∏ k, Q (E k) (v k) := by
  rw [Q,multi_quad]
  simp_rw [fun k => quad_real (hE k),← Complex.ofReal_prod,Complex.ofReal_re]

theorem word_size (v : Fin n → J → ℂ) :
    sizeSq (wordVec v) = ∏ k, sizeSq (v k) := by
  have h : multi (fun _ : Fin n => (1:Op J)) = 1 := tensor_one
  rw [sizeSq,← h,multi_Q (fun _ => PosSemidef.one)]
  rfl

omit [DecidableEq J] in
theorem obs_real (hA : A.PosSemidef) {E : Op J} (hE : E.PosSemidef) :
    (E*A).trace = (obs A E : ℂ) := by
  have h := congrArg Complex.im (trace_conjTranspose (E*A))
  rw [conjTranspose_mul,hA.isHermitian.eq,hE.isHermitian.eq,trace_mul_comm,
    Complex.star_def,Complex.conj_im] at h
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

omit [DecidableEq J] in
theorem multi_obs (hA : A.PosSemidef) {E : Fin n → Op J} (hE : ∀ k, (E k).PosSemidef) :
    obs (tensor n A) (multi E) = ∏ k, obs A (E k) := by
  change (multi E * multi (fun _ => A)).trace.re = _
  rw [multi_mul,multi_trace]
  simp_rw [fun k => obs_real hA (hE k),← Complex.ofReal_prod,Complex.ofReal_re]

theorem identity_test {E : X → Fin n → Op J} (hE : ∀ x k, (E x k).PosSemidef)
    (h : ∑ x, multi (E x) ≤ 1) (v : Fin n → J → ℂ) :
    ∑ x, ∏ k, Q (E x k) (v k) ≤ ∏ k, sizeSq (v k) := by
  have hh := Q_mono h (wordVec v)
  rw [Q_sum] at hh
  simp_rw [fun x => multi_Q (hE x)] at hh
  rw [← word_size]
  exact hh

theorem likelihood_positive (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef)
    {E : Op J} (hE : E.PosSemidef) (h : 0 < Q E a) : 0 < obs A E := by
  let := anchor_nonempty ha
  obtain ⟨μ,hμ,hh⟩ := spectral_floor hA
  exact (mul_pos hμ h).trans_le (likelihood_floor ha hμ.le hh hE)

theorem scaled_moment (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) {t c : ℝ}
    (ht : 0 < t) (hc : 0 ≤ c) (hM : ∀ x, (M x).PosSemidef)
    {b : X → ℝ} (hb : ∀ x, 0 ≤ b x)
    (h : ∀ v, ∑ x, b x * Q (M x) v ≤ c * sizeSq v) :
    ∑ x, b x * contribution t (Q (M x) a) (obs A (M x)) ≤ c * exp (t*measuredR t A a) := by
  rcases hc.eq_or_lt with he|he
  · subst c
    rw [zero_mul]
    have hh := h a
    rw [zero_mul] at hh
    apply sum_nonpos
    intro x _
    have hk := (single_le_sum (f := fun y => b y*Q (M y) a)
      (fun y _ => mul_nonneg (hb y) (Q_nonneg (hM y) a)) (mem_univ x)).trans hh
    rw [contribution,← mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg hk (exp_pos _).le
  let N := mixOp (fun x => b x/c) M
  have hn x := (hM x).smul (Complex.zero_le_real.mpr (div_nonneg (hb x) hc))
  have hu : N ≤ 1 := by
    refine le_of_Q (sum_nonneg fun x _ => (hn x).nonneg).posSemidef PosSemidef.one ?_
    intro v
    change Q (mixOp (fun x => b x/c) M) v ≤ sizeSq v
    rw [mixQ]
    simp_rw [div_mul_eq_mul_div,← sum_div]
    exact (div_le_iff₀ he).mpr ((h v).trans_eq (mul_comm _ _))
  have hh := moment_partial hA ha ht
    (M := fun x => ((b x/c:ℝ):ℂ) • M x) ⟨fun x => (hn x).nonneg,hu⟩
  simp only [moment,Q_scale,obs_scale,fun x => contribution_scale (div_nonneg (hb x) hc)
    (Q_nonneg (hM x) a) (likelihood_positive ha hA (hM x)) t] at hh
  simp only [
    div_mul_eq_mul_div,← sum_div] at hh
  exact ((div_le_iff₀ he).mp hh).trans_eq (mul_comm _ _)

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
