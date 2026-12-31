module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.PrimalRate

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
variable {a e : J → ℂ} {s : X → ℝ} {A B : Op J}

/-- Squared Hilbert length in coordinate form. -/
def sizeSq (v : J → ℂ) : ℝ := Q 1 v

theorem size_nonneg (v : J → ℂ) : 0 ≤ sizeSq v := Q_nonneg PosSemidef.one _

theorem size_eq_zero {v : J → ℂ} : sizeSq v = 0 ↔ v = 0 := by
  have he := quad_real (PosSemidef.one : (1 : Op J).PosSemidef) v
  rw [quad,one_mulVec] at he
  rw [sizeSq,← Complex.ofReal_eq_zero,← he,dotProduct_star_self_eq_zero]

theorem size_unit (ha : star a ⬝ᵥ a = 1) : sizeSq a = 1 := by simp [sizeSq,Q,quad,ha]

theorem size_sub (v u : J → ℂ) : sizeSq (v-u) = sizeSq v - 2*pairing v u + sizeSq u := by
  simpa [sizeSq] using square_expand (isHermitian_one (n := J)) v u 1

omit [DecidableEq J] in
theorem Q_sub (A B : Op J) (v : J → ℂ) : Q (A-B) v = Q A v - Q B v := by
  simp only [Q,quad,sub_mulVec,dotProduct_sub,Complex.sub_re]

theorem size_add (v u : J → ℂ) : sizeSq (v+u) = sizeSq v + 2*pairing v u + sizeSq u := by
  simpa [sizeSq] using square_expand (isHermitian_one (n := J)) v u (-1)

theorem size_triangle (v u : J → ℂ) : sizeSq (v+u) ≤ 2*sizeSq v + 2*sizeSq u := by
  have h := size_nonneg (v-u)
  rw [size_sub] at h
  rw [size_add]
  linarith

omit [DecidableEq J] in
theorem le_of_Q (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : ∀ v, Q A v ≤ Q B v) : A ≤ B := by
  apply Matrix.le_iff.mpr
  apply PosSemidef.of_dotProduct_mulVec_nonneg (hB.isHermitian.sub hA.isHermitian)
  intro v
  rw [sub_mulVec,dotProduct_sub,← quad,← quad,quad_real hA,quad_real hB,
    ← Complex.ofReal_sub,Complex.zero_le_real]
  exact sub_nonneg.mpr (h v)

omit [DecidableEq J] in
theorem ket_flip (u v : J → ℂ) : Q (ket u) v = Q (ket v) u := by
  rw [Q,Q,ket_quad,ket_quad,star_dotProduct,Complex.star_def,Complex.norm_conj]

theorem ket_cauchy (u v : J → ℂ) : Q (ket u) v ≤ sizeSq u * sizeSq v := by
  have h := effect_cost (PosSemidef.one : (1 : Op J).PosSemidef) (ket_pos v) u
  rwa [one_mulVec,trace_ket,ket_flip] at h

theorem perp_positive (ha : star a ⬝ᵥ a = 1) : (perp a).PosSemidef := by
  apply Matrix.le_iff.mp
  exact le_of_Q (ket_pos _) PosSemidef.one fun v => by
    simpa only [size_unit ha,one_mul] using! ket_cauchy a v

theorem centered_ket (ha : star a ⬝ᵥ a = 1) (he : star a ⬝ᵥ e = 0) (hu : sizeSq e ≤ 1) :
    ket e ≤ perp a := by
  have hp := perp_positive ha
  have hv : perp a *ᵥ e = e := by rw [perp,sub_mulVec,one_mulVec,ket_act,he,zero_smul,sub_zero]
  have hh : Q (perp a) e = sizeSq e := by rw [Q,quad,hv,sizeSq,Q,quad,one_mulVec]
  refine le_of_Q (ket_pos _) hp fun v => ?_
  have hk := effect_cost hp (ket_pos v) e
  rw [hv,hh,ket_flip,trace_ket] at hk
  exact hk.trans (mul_le_of_le_one_left (Q_nonneg hp v) hu)

def mixVec (s : X → ℝ) (u : X → J → ℂ) := ∑ x, (s x : ℂ) • u x

def mixOp (s : X → ℝ) (M : X → Op J) := ∑ x, (s x : ℂ) • M x

omit [DecidableEq J] in
theorem mixApply (s : X → ℝ) (M : X → Op J) (v : J → ℂ) :
    mixOp s M *ᵥ v = mixVec s (fun x => M x *ᵥ v) := by
  simp [mixOp,mixVec,sum_mulVec,smul_mulVec]

omit [DecidableEq J] in
theorem mixQ (s : X → ℝ) (M : X → Op J) (v : J → ℂ) :
    Q (mixOp s M) v = ∑ x, s x * Q (M x) v := by
  rw [mixOp,Q_sum]
  simp_rw [Q_scale]

omit [DecidableEq J] in
theorem mixPair (s : X → ℝ) (u : X → J → ℂ) (v : J → ℂ) :
    pairing v (mixVec s u) = ∑ x, s x * pairing v (u x) := by
  simp [mixVec,pairing,dotProduct_sum,dotProduct_smul,Complex.re_sum]

omit [Fintype J] [DecidableEq J] in
theorem mix_const (hs : law s) (u : J → ℂ) : mixVec s (fun _ => u) = u := by
  rw [mixVec,← sum_smul,← Complex.ofReal_sum,hs.2,Complex.ofReal_one,one_smul]

omit [Fintype J] [DecidableEq J] in
theorem mix_const_op (hs : law s) (A : Op J) : mixOp s (fun _ => A) = A := by
  rw [mixOp,← sum_smul,← Complex.ofReal_sum,hs.2,Complex.ofReal_one,one_smul]

omit [Fintype J] [DecidableEq J] in
theorem mix_pos (hs : law s) {M : X → Op J} (hM : ∀ x, (M x).PosSemidef) :
    (mixOp s M).PosSemidef :=
  (sum_nonneg fun x _ => ((hM x).smul (Complex.zero_le_real.mpr (hs.1 x))).nonneg).posSemidef

omit [Fintype J] [DecidableEq J] in
theorem mix_bound (hs : law s) {M : X → Op J} (h : ∀ x, M x ≤ A) :
    mixOp s M ≤ A := by
  conv_rhs => rw [← mix_const_op hs A]
  refine sum_le_sum fun x _ => Matrix.le_iff.mpr ?_
  rw [← smul_sub]
  exact (Matrix.le_iff.mp (h x)).smul (Complex.zero_le_real.mpr (hs.1 x))

omit [Fintype J] [DecidableEq J] in
theorem mix_ket (hs : law s) {u : X → J → ℂ} (h : mixVec s u = 0) (a : J → ℂ) :
    mixOp s (fun x => ket (a+u x)) = ket a + mixOp s (fun x => ket (u x)) := by
  have hv i : ∑ x, (s x : ℂ) * u x i = 0 := by
    simpa [mixVec,sum_apply] using congrFun h i
  have hw i : ∑ x, (s x : ℂ) * star (u x i) = 0 := by
    simpa [star_sum,Complex.star_def] using congrArg star (hv i)
  ext i j
  simp only [mixOp,ket,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,vecMulVec_apply,
    smul_eq_mul,Pi.add_apply,Pi.star_apply,star_add]
  calc
    _ = ∑ x, ((s x : ℂ) * (a i * star (a j)) + a i * (s x * star (u x j)) +
        (s x * u x i) * star (a j) + (s x : ℂ)*(u x i * star (u x j))) := by
          refine sum_congr rfl fun x _ => ?_
          ring
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,← Complex.ofReal_sum,
        hs.2,Complex.ofReal_one,← mul_sum,hw,← sum_mul,hv]
      ring

theorem error_feasible (ha : star a ⬝ᵥ a = 1) (hs : law s) {u : X → J → ℂ}
    (h : mixVec s u = 0) (hv : ∀ x, star a ⬝ᵥ u x = 0) (hu : ∀ x, sizeSq (u x) ≤ 1) :
    let M := fun x => (s x : ℂ) • ket (a+u x)
    M ∈ feasible X J ∧ Q (remainder M) a = 0 := by
  let M := fun x => (s x : ℂ) • ket (a+u x)
  have he : ∑ x, M x = ket a + mixOp s (fun x => ket (u x)) := mix_ket hs h a
  refine ⟨⟨fun x => ((ket_pos _).smul (Complex.zero_le_real.mpr (hs.1 x))).nonneg,?_⟩,?_⟩
  · change ∑ x, M x ≤ 1
    rw [he,add_comm,← le_sub_iff_add_le]
    exact mix_bound hs (fun x => centered_ket ha (hv x) (hu x))
  · change Q (remainder M) a = 0
    rw [remainder,he,Q_sub,Q_add,mixQ]
    have hh x : Q (ket (u x)) a = 0 := by rw [ket_flip,Q,ket_quad,hv]; simp
    simp only [hh,mul_zero,sum_const_zero]
    simp [Q,quad,ket_act,ha]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
