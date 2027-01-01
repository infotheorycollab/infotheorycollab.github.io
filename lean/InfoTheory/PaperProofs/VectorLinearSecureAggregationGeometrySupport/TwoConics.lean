import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Mixed

/-! The quantitative inequalities in Theorem 6(c). Sum and symmetric
bounds have the same two-group proof, with different weights. -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
open MvPolynomial MovingLines VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section

variable {F : Type} [Field F] {K M : ℕ} {p : Fin K → Fin 3 → F} {Q : Plane F}
    {m n : Fin K → ℕ}

lemma two_groups (avoid : Prop) (hQ : Curve p Q m 2) (u v b r : ℕ)
    (hown : ∑ i, (u*m i+v*n i)*m i ≤ 2*b)
    (hres : ∀ L : ℕ, ∀ P : Plane F, P ≠ 0 → P.IsHomogeneous L → (avoid → eval (basePoint 2) P ≠ 0) →
      ∑ i, n i * mvPolyMult P (p i) ≤ r*L)
    (hlim : u*2+v*r ≤ b)
    (L : ℕ) (P : Plane F) (hP : P ≠ 0) (hL : P.IsHomogeneous L) (he : avoid → eval (basePoint 2) P ≠ 0) :
    ∑ i, (u*m i+v*n i)*mvPolyMult P (p i) ≤ b*L := by
  induction L using Nat.strong_induction_on generalizing P with
  | ind L ih =>
    by_cases hd : Q ∣ P
    · obtain ⟨R,hl,h2,rfl,hr,hh⟩ := divide p hQ hP hL hd
      have hn : avoid → eval (basePoint 2) R ≠ 0 := fun hav hz => he hav (by rw [map_mul,hz,mul_zero])
      simp_rw [mvPolyMult_mul hQ.ne hr,hQ.profile,Nat.mul_add]
      rw [Finset.sum_add_distrib]
      exact (Nat.add_le_add hown (ih _ hl R hr hh hn)).trans_eq
        (by rw [Nat.mul_comm 2,← Nat.mul_add,Nat.add_sub_of_le h2])
    · simp only [Nat.add_mul,Nat.mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
      refine (Nat.add_le_add (Nat.mul_le_mul_left _ (hQ.bezout P L hP hL hd))
        (Nat.mul_le_mul_left _ (hres L P hP hL he))).trans ?_
      rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.add_mul]
      exact Nat.mul_le_mul_right _ hlim

variable [Fintype F] [DecidableEq F] {inst : VLSAInstance F M 1 K} (H : AdaptedBasis inst 2)

lemma sum_many (hQ : Curve (point H) Q m 2) (h1 : ∀ i, m i+n i = 1)
    (hm : 2*(∑ i, n i)+4 ≤ ∑ i, m i) :
    ∀ R ∈ inst.R_lin, (K:ℝ) - ((∑ i, m i : ℕ):ℝ)/2 ≤ ∑ i, R i := by
  apply total_bound H
  intro L P hP hL
  have hown : ∑ i, (2*m i+2*n i)*m i ≤ 2*∑ i, m i := by
    simp_rw [← Nat.mul_add,h1,Nat.mul_one,Finset.mul_sum]
    exact le_rfl
  have hr : ∀ L : ℕ, ∀ P : Plane F, P ≠ 0 → P.IsHomogeneous L → True →
      ∑ i, n i * mvPolyMult P (point H i) ≤ (∑ i, n i)*L := by
    intro ℓ R hr hh _
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _
      ((mvPolyMult_le_totalDegree hr).trans_eq (hh.totalDegree hr))
  have hx : ∑ i, (2*m i + 2*n i)*mvPolyMult P (point H i) ≤ (∑ i, m i)*L := by
    apply two_groups False hQ 2 2 _ (∑ i, n i) hown (fun l g hg hh _ => hr l g hg hh trivial)
      (by omega) L P hP hL
    intro h; contradiction
  simp_rw [← Nat.mul_add,h1,Nat.mul_one,← Finset.mul_sum] at hx
  have hy : (2:ℝ)*∑ i, (mvPolyMult P (point H i):ℝ) ≤ ((∑ i, m i : ℕ):ℝ)*L := by
    exact_mod_cast hx
  linarith

lemma weighted_avoiding (w : Fin K → ℕ) (b : ℕ)
    (hb : ∀ L : ℕ, ∀ P : Plane F, P ≠ 0 → P.IsHomogeneous L → eval (basePoint 2) P ≠ 0 →
      ∑ i, w i * mvPolyMult P (point H i) ≤ b * L) :
    ∀ R ∈ inst.R_lin, ∑ i, (w i:ℝ)*(1-R i) ≤ b := by
  have hc : IsClosed {R : Fin K → ℝ | ∑ i, (w i:ℝ)*(1-R i) ≤ b} :=
    isClosed_le (by fun_prop) continuous_const
  apply show inst.R_lin ⊆ {R : Fin K → ℝ | ∑ i, (w i:ℝ)*(1-R i) ≤ b} from
    closure_minimal ?_ hc
  intro R hr
  obtain ⟨L,hL⟩ := Set.mem_iUnion.mp hr
  obtain ⟨P,hP,hh,hl,he,hd⟩ := single_deficit H hL
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  change ∑ i, (w i:ℝ)*(1-R i) ≤ b
  apply le_of_mul_le_mul_left _ hl'
  rw [Finset.mul_sum,mul_comm (L:ℝ) b]
  have ht : ∑ i, (w i:ℝ)*mvPolyMult P (point H i) ≤ (b:ℝ)*L := by
    exact_mod_cast hb L P hP hh (by rw [he]; exact one_ne_zero)
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) ht
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (le_max_right _ _) hl'.le).trans (hd i)) (Nat.cast_nonneg _)

theorem through_base {d : ℕ} (hQ : Curve (point H) Q m d)
    (h0 : eval (basePoint 2) Q = 0) :
    ∀ R ∈ inst.R_lin, ∑ i, (m i:ℝ)*(1-R i) ≤ d := by
  apply weighted_avoiding H
  intro L P hP hL he
  apply hQ.bezout P L hP hL
  rintro ⟨g,rfl⟩
  exact he (by rw [map_mul,h0,zero_mul])

theorem symmetric_many {T : Plane F} (hQ : Curve (point H) Q m 2)
    (hT : Curve (point H) T n 2) (ht : eval (basePoint 2) T = 0)
    (h1 : ∀ i, m i+n i = 1) {s r : ℕ}
    (hs : ∑ i, m i = s) (hr : ∑ i, n i = r) (hr5 : 5 ≤ r) (hm : 2*r ≤ s) :
    1 - 2/((r:ℝ)+2) ≤ inst.R_Z_lin_star := by
  let w (i : Fin K) := 4*m i + (s-4)*n i
  have he : ∑ i, w i = 4*s + (s-4)*r := by
    simp only [w,Finset.sum_add_distrib,← Finset.mul_sum,hs,hr]
  have hb := weighted_avoiding H w (2*s) (by
    intro L P hP hL h0
    apply two_groups True hQ 4 (s-4) (2*s) 2 _ _ (by omega) L P hP hL (fun _ => h0)
    · have hh (i : Fin K) : (4*m i + (s-4)*n i)*m i = 4*m i := by
        rcases show m i = 0 ∨ m i = 1 ∧ n i = 0 by have := h1 i; omega with h|⟨h,g⟩
        · simp [h]
        · simp [h,g]
      simp_rw [hh,← Finset.mul_sum,hs]
      omega
    · intro ℓ g hg hℓ hne
      apply hT.bezout g ℓ hg hℓ
      rintro ⟨z,rfl⟩
      exact hne trivial (by rw [map_mul,ht,zero_mul]))
  have hc := weighted_symmetric H w (2*s) (by rw [he]; omega) hb
  rw [he] at hc
  refine le_trans (sub_le_sub_left ?_ _) hc
  have hpos : (0:ℝ) < ((4*s+(s-4)*r : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hpos (by positivity)]
  have hm' : (2:ℝ)*r ≤ s := by exact_mod_cast hm
  push_cast [Nat.cast_sub (show 4 ≤ s by omega)]
  nlinarith

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
