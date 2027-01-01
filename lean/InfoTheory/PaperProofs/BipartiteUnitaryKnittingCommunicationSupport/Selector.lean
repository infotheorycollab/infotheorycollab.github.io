import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.TargetFrame

/-! Ordered-difference tests on the input register. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty α] [Nonempty β]

def differenceFamily (V : α → Matrix β β ℂ) :
    Option {p : α × α // p.1 ≠ p.2} → Matrix β β ℂ
  | none => 1
  | some p => (V p.val.1)ᴴ * V p.val.2

def detects (V : α → Matrix β β ℂ) (i j : α) (D : Matrix β β ℂ) : Prop :=
  D.trace = 0 ∧ ∀ a b, (D * ((V a)ᴴ * V b)).trace =
    if a = j ∧ b = i then (Fintype.card β : ℂ) else 0

lemma trace_represent (f : Matrix β β ℂ →ₗ[ℂ] ℂ) :
    ∃ D : Matrix β β ℂ, ∀ X, (D*X).trace = f X := by
  refine ⟨Matrix.of fun i j => f (Matrix.single j i 1),fun X => ?_⟩
  have he : X = ∑ i, ∑ j, X j i • Matrix.single j i (1:ℂ) := by
    ext a b; simp [Matrix.sum_apply,Matrix.single_apply,ite_and]
  conv_rhs => rw [he]
  simp only [map_sum,map_smul,smul_eq_mul,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma exists_detector {V : α → Matrix β β ℂ}
    (hv : ∀ i, IsUnitary (V i))
    (hi : LinearIndependent ℂ (differenceFamily V)) {i j : α} (hne : i ≠ j) :
    ∃ D, detects V i j D := by
  let p : Option {p : α × α // p.1 ≠ p.2} := some ⟨(j,i),hne.symm⟩
  let B := Module.Basis.span hi
  obtain ⟨f,hf⟩ := (B.coord p).exists_extend
  have ha : ∀ k, f (differenceFamily V k) = if k = p then 1 else 0 := by
    intro k
    have h := LinearMap.congr_fun hf (B k)
    simp only [LinearMap.comp_apply,Submodule.subtype_apply,B,Module.Basis.coe_span_apply] at h
    rw [h]
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  obtain ⟨D,hd⟩ := trace_represent f
  have hz : D.trace = 0 := by
    simpa [differenceFamily,p] using (hd (differenceFamily V none)).trans (ha none)
  refine ⟨(Fintype.card β : ℂ) • D,?_,fun a b => ?_⟩
  · simp [hz]
  rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  by_cases hab : a = b
  · subst b
    have h : ¬(a=j ∧ a=i) := fun h => hne (h.2.symm.trans h.1)
    rw [hv a,Matrix.mul_one,hz,mul_zero,ite_eq_right h]
  · let k : Option {p : α × α // p.1 ≠ p.2} := some ⟨(a,b),hab⟩
    have h := (hd (differenceFamily V k)).trans (ha k)
    simp [differenceFamily,p,k] at h
    rw [h]
    simp [mul_ite]

def liftDetector (D : Matrix β β ℂ) := kron Dᵀ (1 : Matrix β β ℂ)

lemma trace_liftDetector (D : Matrix β β ℂ) (C : Matrix (β × β) (β × β) ℂ) :
    (liftDetector D * C).trace = (Dᵀ * partialTraceOut C).trace := by
  simp only [liftDetector,Matrix.trace,Matrix.diag,Matrix.mul_apply,kron,Matrix.of_apply,
    Fintype.sum_prod_type,Matrix.one_apply,partialTraceOut,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma selector_of_detector {V : α → Matrix β β ℂ} {i j : α} {D : Matrix β β ℂ}
    (hd : detects V i j D) {L : ℝ}
    (hn : (((L^2:ℝ) : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) -
      (liftDetector D)ᴴ * liftDetector D).PosSemidef) : Selector V i j L := by
  refine ⟨liftDetector D,hn,fun C ht => ?_,?_⟩
  · rw [trace_liftDetector,ht,Matrix.mul_one,Matrix.trace_transpose,hd.1]
  have he : ∀ a b, ((colB V)ᴴ * liftDetector D * colB V) a b =
      (D*((V a)ᴴ*V b)).trace := by
    intro a b
    simp only [Matrix.mul_apply,Matrix.trace,Matrix.diag,Matrix.conjTranspose_apply,
      colB,krausVec,Matrix.of_apply,liftDetector,kron,Matrix.transpose_apply,Fintype.sum_prod_type,
      Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      ↓reduceIte,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  change (((Fintype.card β : ℂ)⁻¹) • colB V)ᴴ * liftDetector D * colB V = _
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul]
  ext a b
  rw [Matrix.smul_apply,he,hd.2]
  simp [Matrix.single_apply,mul_ite,Fintype.card_ne_zero,eq_comm]

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
