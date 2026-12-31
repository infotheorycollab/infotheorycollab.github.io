module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Tensor

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

/-- Tensor stability directly from the order intervals. No inverse is required. -/
theorem kron_interval (h : -A ≤ Z ∧ Z ≤ A) (k : -B ≤ W ∧ W ≤ B) :
    -(A ⊗ₖ B) ≤ Z ⊗ₖ W ∧ Z ⊗ₖ W ≤ A ⊗ₖ B := by
  have h₁ := Matrix.le_iff.mp h.1
  have h₂ := Matrix.le_iff.mp h.2
  have k₁ := Matrix.le_iff.mp k.1
  have k₂ := Matrix.le_iff.mp k.2
  constructor
  · apply Matrix.le_iff.mpr
    convert ((h₁.kronecker k₁).add (h₂.kronecker k₂)).smul
      (show (0:ℂ) ≤ 1/2 by exact div_nonneg zero_le_one (by positivity)) using 1
    ext ⟨i,j⟩ ⟨s,t⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.add_apply, kronecker_apply]
    ring
  · apply Matrix.le_iff.mpr
    convert ((h₁.kronecker k₂).add (h₂.kronecker k₁)).smul
      (show (0:ℂ) ≤ 1/2 by exact div_nonneg zero_le_one (by positivity)) using 1
    ext ⟨i,j⟩ ⟨s,t⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.add_apply, kronecker_apply]
    ring

variable [Fintype J] [DecidableEq J] [Nonempty X] {ρ : X → Op J}

def dualSet (ρ : X → Op J) := {Z : Op J | ∀ x, -(ρ x) ≤ Z ∧ Z ≤ ρ x}

def twoSided (ρ : X → Op J) :=
  sSup ((fun Z : Op J => Z.trace.re) '' dualSet ρ)

def dual (ρ : X → Op J) (n : ℕ) := twoSided (fun x => tensor n (ρ x))

theorem dualSet_compact (ρ : X → Op J) : IsCompact (dualSet ρ) := by
  let x : X := Classical.arbitrary X
  have hc : IsClosed (dualSet ρ) := by
    simp only [dualSet, Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun _ =>
      (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_id continuous_const)
  apply (isCompact_closedBall (-(ρ x)) ‖ρ x + ρ x‖).of_isClosed_subset hc
  intro Z hZ
  rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (add_le_add_left (hZ x).2 _)
    (neg_le_iff_add_nonneg.mp (hZ x).1)

theorem twoSided_max (hρ : ∀ x, (ρ x).PosSemidef) :
    ∃ Z ∈ dualSet ρ, Z.trace.re = twoSided ρ ∧ ∀ Y ∈ dualSet ρ, Y.trace.re ≤ Z.trace.re := by
  have hz : (0 : Op J) ∈ dualSet ρ := fun x =>
    ⟨neg_nonpos.mpr (hρ x).nonneg,(hρ x).nonneg⟩
  have hc : Continuous (fun Z : Op J => Z.trace.re) := by
    simp only [trace, diag_apply]; fun_prop
  obtain ⟨Z,hZ,he⟩ := (dualSet_compact ρ).exists_isMaxOn ⟨_,hz⟩ hc.continuousOn
  have hg : IsGreatest ((fun Y : Op J => Y.trace.re) '' dualSet ρ) Z.trace.re :=
    ⟨Set.mem_image_of_mem _ hZ, by rintro _ ⟨Y,hY,rfl⟩; exact he hY⟩
  exact ⟨Z,hZ,hg.csSup_eq.symm,fun _ hY => he hY⟩

omit [DecidableEq J] in
theorem dual_trace_real (hρ : ∀ x, (ρ x).PosSemidef) (hZ : Z ∈ dualSet ρ) :
    Z.trace.im = 0 := by
  let x := Classical.arbitrary X
  have hh : Zᴴ = Z := by
    have he := (Matrix.le_iff.mp (hZ x).2).isHermitian.eq
    rw [conjTranspose_sub, (hρ x).isHermitian.eq] at he
    exact sub_right_inj.mp he
  have h := congrArg Complex.im (trace_conjTranspose Z)
  rw [hh, Complex.star_def, Complex.conj_im] at h
  linarith

theorem dual_supermul (hρ : ∀ x, (ρ x).PosSemidef) (n m : ℕ) :
    dual ρ n * dual ρ m ≤ dual ρ (n+m) := by
  obtain ⟨Z,hZ,eZ,_⟩ := twoSided_max (fun x => tensor_psd (n := n) (hρ x))
  obtain ⟨W,hW,eW,_⟩ := twoSided_max (fun x => tensor_psd (n := m) (hρ x))
  obtain ⟨Y,_,eY,hm⟩ := twoSided_max (fun x => tensor_psd (n := n+m) (hρ x))
  let e := (Fin.appendEquiv (α := J) n m).symm
  have hh : (Z ⊗ₖ W).submatrix e e ∈ dualSet (fun x => tensor (n+m) (ρ x)) := by
    intro x
    dsimp only
    rw [tensor_add]
    obtain ⟨hl,hu⟩ := kron_interval (hZ x) (hW x)
    exact ⟨submatrix_mono hl e, submatrix_mono hu e⟩
  have hk := hm _ hh
  rwa [trace_relabel, trace_kronecker, Complex.mul_re,
    dual_trace_real (fun x => tensor_psd (n := n) (hρ x)) hZ, zero_mul, sub_zero,
    eZ, eW, eY] at hk

omit [DecidableEq J] in
theorem trace_tensor (A : Op J) (n : ℕ) : (tensor n A).trace = A.trace^n := by
  simp [trace, tensor, Fintype.sum_pow]

theorem dual_le_one (hρ : ∀ x, (ρ x).PosSemidef) (ht : ∀ x, (ρ x).trace = 1)
    (n : ℕ) : dual ρ n ≤ 1 := by
  obtain ⟨Z,hZ,eZ,_⟩ := twoSided_max (fun x => tensor_psd (n := n) (hρ x))
  let x := Classical.arbitrary X
  have hh := tr_mono (Matrix.PosSemidef.one) (hZ x).2
  simpa [dual, trace_tensor, ht, eZ] using hh

theorem dual_pos (hρ : ∀ x, (ρ x).PosSemidef) (h : 0 < dual ρ 1) (n : ℕ) : 0 < dual ρ n := by
  induction n with
  | zero =>
    obtain ⟨Z,hZ,eZ,hm⟩ := twoSided_max (fun x => tensor_psd (n := 0) (hρ x))
    let A := tensor 0 (ρ (Classical.arbitrary X))
    have hk : A ∈ dualSet (fun x => tensor 0 (ρ x)) := by
      intro x
      have he : A = tensor 0 (ρ x) := by ext; simp [A, tensor]
      rw [he]
      exact ⟨(neg_nonpos.mpr (tensor_psd (hρ x)).nonneg).trans (tensor_psd (hρ x)).nonneg,le_rfl⟩
    exact lt_of_lt_of_le (show 0 < A.trace.re by simp [A,trace_tensor]) ((hm _ hk).trans_eq eZ)
  | succ n ih => exact (mul_pos ih h).trans_le (dual_supermul hρ n 1)

variable [Fintype X]

def fullPOVM (X J : Type) [Fintype X] [DecidableEq J] :=
  {M : X → Op J | (∀ x, (M x).PosSemidef) ∧ ∑ x, M x = 1}

def exclusionCost (ρ : X → Op J) (p : X → ℝ) (M : X → Op J) :=
  ∑ x, p x * ((ρ x * M x).trace).re

def errorProb (ρ : X → Op J) (p : X → ℝ) (n : ℕ) :=
  sInf (exclusionCost (fun x => tensor n (ρ x)) p '' fullPOVM X (Fin n → J))

omit [Nonempty X] in
theorem full_simple (x : X) [DecidableEq X] :
    (fun i => if i = x then (1 : Op J) else 0) ∈ fullPOVM X J := by
  constructor
  · intro i; dsimp only; split <;> simp [← Matrix.nonneg_iff_posSemidef]
  · simp

theorem errorProb_le (hρ : ∀ x, (ρ x).PosSemidef) (ht : ∀ x, (ρ x).trace = 1)
    {p : X → ℝ} (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) (n : ℕ) : errorProb ρ p n ≤ 1 := by
  classical
  let x := Classical.arbitrary X
  have hl : BddBelow (exclusionCost (fun x => tensor n (ρ x)) p '' fullPOVM X (Fin n → J)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨M,hM,rfl⟩
    exact sum_nonneg fun i _ => mul_nonneg (hp i).1.le (trace_pos (tensor_psd (hρ i)) (hM.1 i))
  refine (csInf_le hl (Set.mem_image_of_mem _ (full_simple x))).trans ?_
  simpa [exclusionCost, apply_ite, mul_ite, trace_tensor, ht] using (hp x).2

theorem errorProb_ge (hρ : ∀ x, (ρ x).PosSemidef) {p : X → ℝ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ x, c ≤ p x) (n : ℕ) : c*dual ρ n ≤ errorProb ρ p n := by
  classical
  obtain ⟨Z,hZ,eZ,_⟩ := twoSided_max (fun x => tensor_psd (n := n) (hρ x))
  refine le_csInf ⟨_, Set.mem_image_of_mem _ (full_simple (Classical.arbitrary X))⟩ ?_
  rintro _ ⟨M,hM,rfl⟩
  calc
    _ = c*Z.trace.re := by rw [eZ]; rfl
    _ = ∑ i, c*(Z * M i).trace.re := by
      rw [← mul_sum, ← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, hM.2, mul_one]
    _ ≤ _ := sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (tr_mono (hM.1 i)
      (hZ i).2) hc.le).trans (mul_le_mul_of_nonneg_right (hp i)
        (trace_pos (tensor_psd (hρ i)) (hM.1 i)))

theorem dual_exponent (hρ : ∀ x, (ρ x).PosSemidef) (ht : ∀ x, (ρ x).trace = 1)
    (h : 0 < dual ρ 1) {p : X → ℝ} (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) :
    Tendsto (rate (dual ρ)) atTop (𝓝 (exponentInf (dual ρ))) ∧
    limsup (rate (errorProb ρ p)) atTop ≤ exponentInf (dual ρ) := by
  have hl := (rate_limit (dual_pos hρ h) (dual_le_one hρ ht) (dual_supermul hρ)).2
  obtain ⟨x,_,hx⟩ := exists_min_image univ p univ_nonempty
  exact ⟨hl,rate_limsup_le (hp x).1 (dual_pos hρ h)
    (errorProb_ge hρ (hp x).1 (fun i => hx i (mem_univ i))) (errorProb_le hρ ht hp) hl⟩

theorem interval_range (hA : A.PosSemidef) (h : -A ≤ Z ∧ Z ≤ A) (v : J → ℂ) :
    ∃ u, A *ᵥ u = Z *ᵥ v := by
  have hk (u : J → ℂ) (hu : A *ᵥ u = 0) : Z *ᵥ u = 0 := by
    have hlo := (Matrix.le_iff.mp h.1).dotProduct_mulVec_nonneg u
    have hhi := (Matrix.le_iff.mp h.2).dotProduct_mulVec_nonneg u
    rw [sub_mulVec, neg_mulVec, hu, neg_zero, sub_zero] at hlo
    rw [sub_mulVec, hu, zero_sub, dotProduct_neg, neg_nonneg] at hhi
    have hx := (Matrix.le_iff.mp h.2).dotProduct_mulVec_zero_iff.mp
      (show star u ⬝ᵥ (A-Z) *ᵥ u = 0 by
        rw [sub_mulVec, hu, zero_sub, dotProduct_neg, le_antisymm hhi hlo, neg_zero])
    rwa [sub_mulVec, hu, zero_sub, neg_eq_zero] at hx
  have hh : Zᴴ = Z := by
    have he := (Matrix.le_iff.mp h.2).isHermitian.eq
    rw [conjTranspose_sub, hA.isHermitian.eq] at he
    exact sub_right_inj.mp he
  have hl : LinearMap.ker A.toEuclideanLin ≤ LinearMap.ker Z.toEuclideanLin := by
    intro u hu
    exact congrArg (WithLp.toLp 2) (hk u.ofLp (congrArg WithLp.ofLp
      (show A.toEuclideanLin u = 0 from hu)))
  have hr := Submodule.orthogonal_le hl
  rw [LinearMap.orthogonal_ker, LinearMap.orthogonal_ker,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hh, hA.isHermitian.eq] at hr
  obtain ⟨u,hu⟩ := hr (LinearMap.mem_range_self Z.toEuclideanLin (WithLp.toLp 2 v))
  exact ⟨u.ofLp, congrArg WithLp.ofLp hu⟩

def commonSupport (ρ : X → Op J) := ∃ v : J → ℂ, v ≠ 0 ∧ ∀ x, ∃ u, ρ x *ᵥ u = v

theorem dual_support (hρ : ∀ x, (ρ x).PosSemidef) :
    0 < twoSided ρ ↔ commonSupport ρ := by
  obtain ⟨Z,hZ,eZ,hm⟩ := twoSided_max hρ
  rw [← eZ]
  constructor
  · intro h
    have hn : ∃ v, Z *ᵥ v ≠ 0 := by
      by_contra! he
      have h₀ : Z = 0 := Matrix.ext_of_mulVec_single fun i => by simp [he]
      simp [h₀] at h
    obtain ⟨v,hv⟩ := hn
    exact ⟨_,hv,fun x => interval_range (hρ x) (hZ x) v⟩
  rintro ⟨v,hv,hh⟩
  choose u hu using hh
  have hp (x : X) : 0 < Q (ρ x) (u x) := by
    refine lt_of_le_of_ne (Q_nonneg (hρ x) _) ?_
    intro he
    have hz := (hρ x).dotProduct_mulVec_zero_iff.mp
      ((quad_real (hρ x) (u x)).trans (by simp [← he]))
    exact hv ((hu x).symm.trans hz)
  let f x := (Q (ρ x) (u x))⁻¹
  obtain ⟨x,_,hx⟩ := exists_min_image univ f univ_nonempty
  let Y := (f x : ℂ) • ket v
  have hf : 0 < f x := inv_pos.mpr (hp x)
  have hy : Y.PosSemidef := (ket_pos v).smul (Complex.zero_le_real.mpr hf.le)
  have hY : Y ∈ dualSet ρ := by
    intro i
    refine ⟨(neg_nonpos.mpr (hρ i).nonneg).trans hy.nonneg, le_trans ?_ (trim_le (hρ i) (u i))⟩
    rw [trim, quad_real (hρ i), hu, ← Complex.ofReal_inv]
    apply Matrix.le_iff.mpr
    rw [show Y = (f x : ℂ) • ket v from rfl, ← sub_smul, ← Complex.ofReal_sub]
    exact (ket_pos v).smul (Complex.zero_le_real.mpr (sub_nonneg.mpr (hx i (mem_univ _))))
  apply lt_of_lt_of_le _ (hm Y hY)
  have ht : (ket v).trace = star v ⬝ᵥ v := by simpa [quad] using trace_ket 1 v
  have hk : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.mpr hv
  rw [show Y = (f x : ℂ) • ket v from rfl, trace_smul, smul_eq_mul, ht,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos hf (Complex.pos_iff.mp hk).1

theorem dual_one_support (hρ : ∀ x, (ρ x).PosSemidef) :
    0 < dual ρ 1 ↔ commonSupport ρ := by
  rw [dual, dual_support (fun x => tensor_psd (n := 1) (hρ x))]
  let e := Equiv.funUnique (Fin 1) J
  have he (x : X) : tensor 1 (ρ x) = (ρ x).submatrix e e := by
    ext i j; simp [tensor, e, Equiv.funUnique]
  constructor
  · rintro ⟨v,hv,hh⟩
    refine ⟨v ∘ e.symm, fun h => hv (by simpa [Function.comp_def] using! congrArg (fun f => f ∘ e) h), fun x => ?_⟩
    obtain ⟨u,hu⟩ := hh x
    refine ⟨u ∘ e.symm, ?_⟩
    dsimp only at hu
    rw [he] at hu
    funext i
    rw [Function.comp_apply, ← hu, mulVec, mulVec, dotProduct, dotProduct]
    simpa [Function.comp_def] using e.sum_comp (fun j => ρ x i j * u (e.symm j)) |>.symm
  · rintro ⟨v,hv,hh⟩
    refine ⟨v ∘ e, fun h => hv (by simpa [Function.comp_def] using! congrArg (fun f => f ∘ e.symm) h), fun x => ?_⟩
    obtain ⟨u,hu⟩ := hh x
    refine ⟨u ∘ e, ?_⟩
    dsimp only
    rw [he, ← hu]
    funext i
    exact e.sum_comp (fun j => ρ x (e i) j * u j)

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
