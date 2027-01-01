import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Indicator
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.PowerBasis

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ThreeUsers
open VLSAInstance
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000

variable {F P : Type} [Field F] [DecidableEq F] [Fintype F]
    [Field P] [Fintype P] [Algebra P F]
    (a : F) (h0 : a ≠ 0) (h1 : a ≠ 1)
local notation "J" => instK3 a h0 h1

/-- A paired prime-field basis gives a single-symbol additive section. -/
theorem paired_section {I : Type} [Fintype I]
    (b : Module.Basis (Fin 2 × I) P F) (hb : ∀ i, b (1,i) = a * b (0,i)) :
    ∃ s : DetSection J 1,
      (∀ u v, s.toFun (u+v) = s.toFun u + s.toFun v) ∧
      (∀ c : P, ∀ u, s.toFun (c • u) = c • s.toFun u) ∧
      ∀ k, s.coordEntropyVec k ≤ 1/2 := by
  classical
  let w : (I → P) →ₗ[P] F :=
    { toFun := fun x => ∑ i, x i • b (0,i)
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  let y (t : Fin 2) (u : F) (i : I) := b.repr u (t,i)
  have he (u : F) : w (y 0 u) + a*w (y 1 u) = u := by
    have h := b.sum_repr u
    rw [Fintype.sum_prod_type,Fin.sum_univ_two] at h
    simp_rw [hb,← mul_smul_comm] at h
    simpa [w,y,Finset.mul_sum] using h
  let f (u : F) : Fin 3 → I → P := ![-(y 0 u + y 1 u),y 0 u,y 1 u]
  let s : DetSection J 1 :=
    { hL := by decide
      toFun := fun u => Matrix.of fun k _ => w (f (u 0 0) k)
      ker_F := by
        intro u; ext i j
        simp [instK3,Matrix.mul_apply,Fin.sum_univ_three,f]
      sec_G := by
        intro u; ext i j; fin_cases i; fin_cases j
        simpa [instK3,Matrix.mul_apply,Fin.sum_univ_three,f] using he (u 0 0) }
  have hya (u v : F) (t : Fin 2) : y t (u+v) = y t u + y t v := by
    ext; simp [y]
  have hys (c : P) (u : F) (t : Fin 2) : y t (c • u) = c • y t u := by
    ext; simp [y]
  refine ⟨s,?_,?_,fun k => ?_⟩
  · intro u v; ext i j; fin_cases i <;> simp [s,f,hya] <;> abel
  · intro c u; ext i j; fin_cases i <;> simp [s,f,hys,smul_add]
  rw [scalar_entropy]
  let g (u : F) := f u k
  have hcard : Fintype.card F = Fintype.card (I → P) ^ 2 := by
    rw [Fintype.card_congr b.equivFun.toEquiv]
    simp [Fintype.card_fun,pow_mul,Nat.mul_comm]
  have hl : log2 (Fintype.card F) = 2 * log2 (Fintype.card (I → P)) := by
    rw [hcard,Nat.cast_pow]
    unfold log2
    rw [Real.log_pow]; push_cast; ring
  apply (div_le_iff₀ (log2_pos_of_two_le Fintype.one_lt_card)).mpr
  refine ((H2_map_le _ g w).trans (H2_le_log2_card _ g)).trans ?_
  linarith

omit [Fintype P] in
lemma even_basis {Q : Type} [Field Q] [Algebra P Q] [Algebra Q F] [IsScalarTower P Q F]
    [FiniteDimensional Q F] (pb : PowerBasis P Q) (ha : algebraMap Q F pb.gen = a)
    {m : ℕ} (he : pb.dim = m*2) :
    ∃ b : Module.Basis (Fin 2 × (Fin m × Fin (Module.finrank Q F))) P F,
      ∀ i, b (1,i) = a * b (0,i) := by
  let T := Fin (Module.finrank Q F)
  let e : Fin 2 × (Fin m × T) ≃ Fin pb.dim × T :=
    (Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodComm _ _ |>.trans finProdFinEquiv |>.trans (finCongr he.symm)).prodCongr (Equiv.refl T))
  let B := Module.finBasis Q F
  refine ⟨(pb.basis.smulTower B).reindex e.symm,?_⟩
  rintro ⟨i,j⟩
  simp only [Module.Basis.reindex_apply,Equiv.symm_symm,Module.Basis.smulTower_apply,
    pb.basis_eq_pow,Algebra.smul_def,map_pow,ha]
  change a ^ (1 + 2*i.val) * B j = a * (a ^ (0 + 2*i.val) * B j)
  rw [pow_add,pow_one,zero_add,mul_assoc]

theorem even_section {Q : Type} [Field Q] [Algebra P Q] [Algebra Q F] [IsScalarTower P Q F]
    [FiniteDimensional Q F] (pb : PowerBasis P Q) (ha : algebraMap Q F pb.gen = a)
    (he : Even pb.dim) :
    ∃ s : DetSection J 1,
      (∀ u v, s.toFun (u+v) = s.toFun u + s.toFun v) ∧
      (∀ c : P, ∀ u, s.toFun (c • u) = c • s.toFun u) ∧
      ∀ k, s.coordEntropyVec k ≤ 1/2 := by
  obtain ⟨m,hm⟩ := he
  obtain ⟨b,hb⟩ := even_basis a pb ha (m := m) (by omega)
  exact paired_section a h0 h1 b hb

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ThreeUsers
