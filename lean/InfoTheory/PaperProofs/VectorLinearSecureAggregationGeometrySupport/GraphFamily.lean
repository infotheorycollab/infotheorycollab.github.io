import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.GraphArc
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.TwoConics

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TwoGraphs
open ConicModel UniformInstance ArcBounds MovingLines MvPolynomial VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K : ℕ}

def switch : Matrix (Fin 3) (Fin 3) F := !![0,1,0;1,0,0;0,0,1]
def outside : Plane F := linSubst switch Q

lemma outside_eval (x : Fin 3 → F) : eval x outside = x 1*x 2 - x 0^2 := by
  unfold outside
  rw [eval_linSubst]
  simp [switch,Q,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

lemma outside_base : eval (basePoint 2) (outside : Plane F) ≠ 0 := by
  simp [outside_eval,basePoint]

lemma inside_base : eval (basePoint 2) (Q : Plane F) = 0 := by
  simp [Q,basePoint]

def common (inst : VLSAInstance F (K-3) 1 K) : Prop :=
  Uniform inst.F (K-3) ∧ Uniform (stackMatrix inst.F inst.G) (K-2)

theorem construct (hK : 8 ≤ K) (hF : K^2 ≤ Fintype.card F)
    (s r : ℕ) (h : s+r = K) :
    ∃ inst : VLSAInstance F (K-3) 1 K, ∃ H : AdaptedBasis inst 2, ∃ m n : Fin K → ℕ,
      common inst ∧ (∀ i, m i + n i = 1) ∧ ∑ i, m i = s ∧ ∑ i, n i = r ∧
      Curve (point H) outside m 2 ∧ Curve (point H) Q n 2 := by
  have hq : K*(K-1)+4 < Fintype.card F := by
    rw [Nat.mul_sub,Nat.mul_one];rw [sq] at hF
    have : K ≤ K*K := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq (show s ≤ (Finset.univ : Finset (Fin K)).card
    by simp;omega)
  let b (i : Fin K) := decide (i ∈ S)
  let m (i : Fin K) : ℕ := if i ∈ S then 1 else 0
  let n (i : Fin K) : ℕ := if i ∈ S then 0 else 1
  have h1 (i : Fin K) : m i + n i = 1 := by unfold m n;split <;> simp
  have hsm : ∑ i, m i = s := by simp [m,← Finset.sum_filter,hs]
  have hsn : ∑ i, n i = r := by
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h1 i)
    rw [Finset.sum_add_distrib,hsm] at he
    simp at he;omega
  obtain ⟨t,ht,ha,hc⟩ := choose b hq
  let x (i : Fin K) := sample (b i) (t i)
  obtain ⟨hu,hv⟩ := spark ha hc
  obtain ⟨inst,H,h2,h3,h4,h5⟩ := realize (d := 2) (Matrix.of x) (by omega) hu hv
  have he (i : Fin K) : point H i = x i := by
    ext j; refine Fin.cases ?_ (fun k => ?_) j <;> simp [point,h2,h3]
  have hn (i : Fin K) : point H i ≠ 0 := by
    rw [he]
    by_cases hi : i ∈ S
    · exact Function.ne_iff.mpr ⟨1,by simp [x,sample,b,hi]⟩
    · exact Function.ne_iff.mpr ⟨2,by simp [x,sample,b,hi]⟩
  have hsep : Separate (point H) := by
    intro i j hij;rw [he,he];exact ⟨1,2,ha _ _ hij⟩
  refine ⟨inst,H,m,n,⟨h4,h5⟩,h1,hsm,hsn,?_,?_⟩
  · apply split_image hn hsep (T := switch) (by simp [switch,Matrix.det_fin_three])
    intro i
    rw [he,← show outside = linSubst switch (Q : Plane F) from rfl,outside_eval]
    by_cases hi : i ∈ S
    · exact Or.inl ⟨by simp [m,hi],by simp [x,sample,b,hi]⟩
    · refine Or.inr ⟨by simp [m,hi],fun hz => ht i ?_⟩
      simp [x,sample,b,hi] at hz
      linear_combination -hz
  · rw [← linSubst_one (Q : Plane F)]
    apply split_image hn hsep (by simp)
    intro i
    rw [he,linSubst_one]
    by_cases hi : i ∈ S
    · refine Or.inr ⟨by simp [n,hi],fun hz => ht i ?_⟩
      simp [x,sample,b,hi,Q] at hz
      linear_combination t i * hz
    · exact Or.inl ⟨by simp [n,hi],by simp [x,sample,b,hi,Q]⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TwoGraphs
