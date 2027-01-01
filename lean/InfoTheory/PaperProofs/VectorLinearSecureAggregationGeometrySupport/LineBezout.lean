import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BirationalPencil

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
open MvPolynomial ArcBounds
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {L D K : ℕ} {f : Fin 3 → Binary F} {Q : Plane F} {p : Fin 3 → F}

lemma linear_expansion (h : Q.IsHomogeneous 1) : ∃ a : Fin 3 → F, Q = ∑ i, C (a i) * X i := by
  unfold IsHomogeneous at h
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add P R _ _ hp hr =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hr
    exact ⟨a+b,by simp [add_mul,Finset.sum_add_distrib]⟩
  | monomial d r hd =>
    have hdeg : d 0+d 1+d 2 = 1 := by
      rw [show (1 : Fin 3 → ℕ) = fun _ => 1 from rfl,← Finsupp.degree_eq_weight_one] at hd
      have he : d.degree = ∑ i : Fin 3, d i :=
        Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)
      rw [Fin.sum_univ_three] at he;omega
    rw [monomial_eq,Finsupp.prod_fintype d _ (by simp),Fin.prod_univ_three]
    have h0 : d 0 ≤ 1 := by omega
    have h1 : d 1 ≤ 1 := by omega
    have h2 : d 2 ≤ 1 := by omega
    interval_cases ha : d 0 <;> interval_cases hb : d 1 <;> interval_cases hc : d 2
    all_goals try omega
    · exact ⟨Pi.single 2 r,by simp [Fin.sum_univ_three,Pi.single_apply,ha,hb,hc]⟩
    · exact ⟨Pi.single 1 r,by simp [Fin.sum_univ_three,Pi.single_apply,ha,hb,hc]⟩
    · exact ⟨Pi.single 0 r,by simp [Fin.sum_univ_three,Pi.single_apply,ha,hb,hc]⟩

lemma line_order (hq : Defines f Q 1) (hf : ∀ i, (f i).IsHomogeneous 1) (hp : p ≠ 0) :
    ∃ h : Binary F, h ≠ 0 ∧ h.IsHomogeneous (mvPolyMult Q p) ∧ Projects f p h := by
  have hn := hq.1
  by_cases hz : eval p Q = 0
  swap
  · have hm : mvPolyMult Q p = 0 := Nat.eq_zero_of_not_pos (mt (mvPolyMult_pos_iff hn).mp hz)
    rw [hm]
    exact ⟨1,one_ne_zero,by simpa using isHomogeneous_C (Fin 2) (1:F),fun _ _ => one_dvd _⟩
  have hm := (mvPolyMult_pos_iff hn).mpr hz
  have hu := (mvPolyMult_le_totalDegree (p:=p) hn).trans_eq (hq.2.1.totalDegree hn)
  rw [show mvPolyMult Q p = 1 by omega]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  let e := Equiv.swap (0 : Fin 3) i
  have h0 : p (e 0) ≠ 0 := by simpa [e] using hi
  obtain ⟨a,ha⟩ := linear_expansion hq.2.1
  rw [← Equiv.sum_comp e (fun j => C (a j) * X j : Fin 3 → Plane F),Fin.sum_univ_three] at ha
  have hq0 := (hq.2.2 Q).mpr (dvd_refl _)
  rw [ha] at hz hq0
  simp only [map_add,map_mul,eval_C,eval_X] at hz
  simp only [map_add,map_mul,aeval_C,aeval_X,algebraMap_eq] at hq0
  have he : a (e 0) + a (e 1)*(p (e 1)/p (e 0)) + a (e 2)*(p (e 2)/p (e 0)) = 0 := by
    field_simp;linear_combination hz
  have hnz : a (e 1) ≠ 0 ∨ a (e 2) ≠ 0 := by
    by_contra! h
    simp [h] at he
    exact hn (by simp [ha,h,he])
  let U := difference f p e 1
  let V := difference f p e 2
  have hd : C (a (e 1))*U + C (a (e 2))*V = 0 := by
    have hh := congrArg (C : F →+* Binary F) he
    simp only [map_mul,map_add,map_zero] at hh
    unfold U V difference
    linear_combination hq0 - hh * f (e 0)
  have hex : ∃ h : Binary F, h ≠ 0 ∧ h.IsHomogeneous 1 ∧ h ∣ U ∧ h ∣ V := by
    by_cases hU : U = 0
    · by_cases hV : V = 0
      · exact ⟨X 0,X_ne_zero _,isHomogeneous_X _ _,by rw [hU];exact dvd_zero _,by rw [hV];exact dvd_zero _⟩
      exact ⟨V,hV,diff_hom hf p e 2,by rw [hU];exact dvd_zero _,dvd_refl _⟩
    have hn2 : a (e 2) ≠ 0 := by
      intro h
      have h1 := hnz.resolve_right (not_not.mpr h)
      simp [h,h1,hU] at hd
    refine ⟨U,hU,diff_hom hf p e 1,dvd_refl _,?_⟩
    apply ((isUnit_iff_ne_zero.mpr hn2).map C).dvd_mul_left.mp
    rw [eq_neg_of_add_eq_zero_right hd]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  obtain ⟨h,hh,h1,hU,hV⟩ := hex
  exact ⟨h,hh,h1,projects_of_chart e h0 hU hV⟩

theorem rational_bezout [IsAlgClosed F] (hQ : Defines f Q L) (hl : 1 ≤ L)
    (hf : ∀ i, (f i).IsHomogeneous L) (hb : Birational f)
    (hc : ∀ z : Binary F, (∀ i, z ∣ f i) → IsUnit z)
    (x : Fin K → Fin 3 → F) (hx : ∀ i, x i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∃ u v, x i u * x j v - x i v * x j u ≠ 0)
    {R : Plane F} (hr : R.IsHomogeneous D) (hn : ¬ Q ∣ R) :
    ∑ i, mvPolyMult Q (x i) * mvPolyMult R (x i) ≤ L*D := by
  rcases eq_or_lt_of_le hl with rfl|h
  · exact projected_bezout x hx hsep hc hf Q (fun i => line_order hQ hf (hx i)) hr
      (mt (hQ.2.2 R).mp hn)
  exact birational_bezout hQ h hf hb hc x hx hsep hr hn
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
