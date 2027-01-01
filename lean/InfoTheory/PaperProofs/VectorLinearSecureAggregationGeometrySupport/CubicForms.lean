import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ConicFrame

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Cubic
open MvPolynomial MovingLines ArcBounds
open scoped BigOperators Matrix
set_option maxHeartbeats 2200000
noncomputable section
variable {F : Type} [Field F]

def form (a : Fin 10 → F) : Plane F :=
    C (a 0)*X 2^3 + C (a 1)*X 1*X 2^2 + C (a 2)*X 1^2*X 2 + C (a 3)*X 1^3 +
    C (a 4)*X 0*X 2^2 + C (a 5)*X 0*X 1*X 2 + C (a 6)*X 0*X 1^2 +
    C (a 7)*X 0^2*X 2 + C (a 8)*X 0^2*X 1 + C (a 9)*X 0^3

lemma expansion (P : Plane F) (h : P.IsHomogeneous 3) : ∃ a, P = form a := by
  unfold IsHomogeneous at h
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0,by simp [form]⟩
  | add P R _ _ hp hr =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hr
    exact ⟨a+b,by simp [form];ring⟩
  | monomial d r hd =>
    have hdeg : d 0+d 1+d 2 = 3 := by
      rw [show (1 : Fin 3 → ℕ) = fun _ => 1 from rfl,← Finsupp.degree_eq_weight_one] at hd
      have he : d.degree = ∑ i : Fin 3, d i :=
        Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)
      rw [Fin.sum_univ_three] at he;omega
    rw [monomial_eq,Finsupp.prod_fintype d _ (by simp),Fin.prod_univ_three]
    have h0 : d 0 ≤ 3 := by omega
    have h1 : d 1 ≤ 3 := by omega
    have h2 : d 2 ≤ 3 := by omega
    interval_cases ha : d 0 <;> interval_cases hb : d 1 <;> interval_cases hc : d 2
    all_goals try omega
    · exact ⟨Pi.single 0 r,by simp [form,Pi.single_apply,ha,hb,hc] <;> ring⟩
    · exact ⟨Pi.single 1 r,by simp [form,Pi.single_apply,ha,hb,hc] <;> ring⟩
    · exact ⟨Pi.single 2 r,by simp [form,Pi.single_apply,ha,hb,hc] <;> ring⟩
    · exact ⟨Pi.single 3 r,by simp [form,Pi.single_apply,ha,hb,hc] <;> ring⟩
    · exact ⟨Pi.single 4 r,by simp [form,Pi.single_apply,ha,hb,hc] <;> ring⟩
    · exact ⟨Pi.single 5 r,by simp [form,Pi.single_apply,ha,hb,hc] <;> ring⟩
    · exact ⟨Pi.single 6 r,by simp [form,Pi.single_apply,ha,hb,hc] <;> ring⟩
    · exact ⟨Pi.single 7 r,by simp [form,Pi.single_apply,ha,hb,hc] <;> ring⟩
    · exact ⟨Pi.single 8 r,by simp [form,Pi.single_apply,ha,hb,hc] <;> ring⟩
    · exact ⟨Pi.single 9 r,by simp [form,Pi.single_apply,ha,hb,hc] <;> ring⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Cubic
