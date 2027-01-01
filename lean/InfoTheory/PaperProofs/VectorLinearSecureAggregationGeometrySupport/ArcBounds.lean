import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FiberRank
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Hankel

/-! Plane pencil bounds. The common geometric input is Bézout's inequality
for distinct projective points on an irreducible curve and a homogeneous
form not divisible by its equation. All component removal happens here. -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
open MvPolynomial MovingLines
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section

variable {F : Type} [Field F] {K : ℕ} (p : Fin K → Fin 3 → F)

structure Curve (Q : Plane F) (m : Fin K → ℕ) (D : ℕ) : Prop where
  pos : 0 < D
  ne : Q ≠ 0
  hom : Q.IsHomogeneous D
  profile : ∀ i, mvPolyMult Q (p i) = m i
  bezout : ∀ (P : Plane F) (L : ℕ), P ≠ 0 → P.IsHomogeneous L → ¬ Q ∣ P →
    ∑ i, m i * mvPolyMult P (p i) ≤ D * L

lemma divide {P Q : Plane F} {D L : ℕ} {m : Fin K → ℕ}
    (hQ : Curve p Q m D) (hP : P ≠ 0) (hL : P.IsHomogeneous L) (hd : Q ∣ P) :
    ∃ R : Plane F, L-D < L ∧ D ≤ L ∧ P = Q * R ∧ R ≠ 0 ∧ R.IsHomogeneous (L-D) := by
  obtain ⟨R,rfl⟩ := hd
  have hr : R ≠ 0 := fun h => hP (by rw [h,mul_zero])
  have he := hL.totalDegree hP
  rw [totalDegree_mul_eq hQ.ne hr,hQ.hom.totalDegree hQ.ne] at he
  have hp := hQ.pos
  have hh := quotient_form Q R hQ.hom (show D ≤ L by omega) hL
  exact ⟨_,by omega,by omega,hh,fun hz => hP (hh.trans (by rw [hz,mul_zero])),
    homogeneousComponent_isHomogeneous _ _⟩

/-- Each test curve must itself meet the bound. For the residual form it
suffices to prove the bound from the simultaneous Bézout inequalities. -/
lemma components {ι : Type} {Q : ι → Plane F} {m : ι → Fin K → ℕ} {D : ι → ℕ}
    (hQ : ∀ j, Curve p (Q j) (m j) (D j)) (w : Fin K → ℕ) (b : ℕ)
    (hown : ∀ j, ∑ i, w i * m j i ≤ b * D j)
    (hres : ∀ (L : ℕ) (a : Fin K → ℕ),
      (∀ j, ∑ i, m j i * a i ≤ D j * L) → ∑ i, w i * a i ≤ b * L)
    (L : ℕ) (P : Plane F) (hP : P ≠ 0) (hL : P.IsHomogeneous L) :
    ∑ i, w i * mvPolyMult P (p i) ≤ b * L := by
  induction L using Nat.strong_induction_on generalizing P with
  | ind L ih =>
    by_cases h : ∃ j, Q j ∣ P
    · obtain ⟨j,hj⟩ := h
      obtain ⟨R,hl,hd,rfl,hr,hh⟩ := divide p (hQ j) hP hL hj
      simp_rw [mvPolyMult_mul (hQ j).ne hr, (hQ j).profile, Nat.mul_add]
      rw [Finset.sum_add_distrib]
      exact (Nat.add_le_add (hown j) (ih _ hl R hr hh)).trans_eq
        (by rw [← Nat.mul_add,Nat.add_sub_of_le hd])
    · exact hres L _ fun j => (hQ j).bezout P L hP hL (fun hd => h ⟨j,hd⟩)

variable {ι : Type} [Fintype ι] {Q : ι → Plane F} {m : ι → Fin K → ℕ} {D : ℕ}

lemma residual_uniform (L r : ℕ) (a : Fin K → ℕ)
    (hcol : ∀ i, ∑ j, m j i = r)
    (h : ∀ j, ∑ i, m j i * a i ≤ D * L) :
    r * ∑ i, a i ≤ Fintype.card ι * D * L := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, m j i * a i := Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul,hcol]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simpa [Nat.mul_assoc] using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j))

lemma uniform_bound (hQ : ∀ j, Curve p (Q j) (m j) D)
    {r a b : ℕ} (hcol : ∀ i, ∑ j, m j i = r) (hr : 0 < r)
    (hrow : ∀ j, ∑ i, a * m j i ≤ b * D) (hh : a * (Fintype.card ι * D) ≤ b * r)
    (L : ℕ) (P : Plane F) (hP : P ≠ 0) (hL : P.IsHomogeneous L) :
    a * ∑ i, mvPolyMult P (p i) ≤ b * L := by
  rw [Finset.mul_sum]
  refine components p hQ (fun _ => a) b hrow ?_ L P hP hL
  intro n v h
  rw [← Finset.mul_sum]
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    _ = a * (r * ∑ i, v i) := by ring
    _ ≤ a * (Fintype.card ι * D * n) := Nat.mul_le_mul_left _ (residual_uniform n r v hcol h)
    _ ≤ r * (b * n) := by rw [← Nat.mul_assoc,← Nat.mul_assoc r b,Nat.mul_comm r b]; exact Nat.mul_le_mul_right _ hh

/-- Six conics through five points each. -/
theorem six {Q : Fin 6 → Plane F} (x : Fin 6 → Fin 3 → F)
    (hQ : ∀ j, Curve x (Q j) (fun i => if i = j then 0 else 1) 2)
    (L : ℕ) (P : Plane F) (hP : P ≠ 0) (hL : P.IsHomogeneous L) :
    2 * ∑ i, mvPolyMult P (x i) ≤ 5 * L := by
  refine uniform_bound x hQ (r := 5) ?_ (by decide) ?_ (by decide) L P hP hL
  · intro i; revert i; decide
  · intro j; revert j; decide

/-- Seven cubics with one double point each. -/
theorem seven {Q : Fin 7 → Plane F} (x : Fin 7 → Fin 3 → F)
    (hQ : ∀ j, Curve x (Q j) (fun i => if i = j then 2 else 1) 3)
    (L : ℕ) (P : Plane F) (hP : P ≠ 0) (hL : P.IsHomogeneous L) :
    3 * ∑ i, mvPolyMult P (x i) ≤ 8 * L := by
  refine uniform_bound x hQ (r := 8) ?_ (by decide) ?_ (by decide) L P hP hL
  · intro i; revert i; decide
  · intro j; revert j; decide

/-- Bertini sextics, with no condition on ordinary singularities. -/
theorem eight {Q : Fin 8 → Plane F} (x : Fin 8 → Fin 3 → F)
    (hQ : ∀ j, Curve x (Q j) (fun i => if i = j then 3 else 2) 6)
    (L : ℕ) (P : Plane F) (hP : P ≠ 0) (hL : P.IsHomogeneous L) :
    6 * ∑ i, mvPolyMult P (x i) ≤ 17 * L := by
  refine uniform_bound x hQ (r := 17) ?_ (by decide) ?_ (by decide) L P hP hL
  · intro i; revert i; decide
  · intro j; revert j; decide

theorem eight_small {Q : Fin 8 → Plane F} (x : Fin 8 → Fin 3 → F)
    (hQ : ∀ j, Curve x (Q j) (fun i => if i = j then 3 else 2) 6)
    (L : ℕ) (P : Plane F) (hP : P ≠ 0) (hL : P.IsHomogeneous L) (hl : L < 6) :
    ∑ i, mvPolyMult P (x i) ≤ (48 * L)/17 := by
  have h (j : Fin 8) := (hQ j).bezout P L hP hL (by
    intro hd
    obtain ⟨_,_,h6,_⟩ := divide x (hQ j) hP hL hd
    omega)
  have he := residual_uniform L 17 _ (m := fun j i : Fin 8 => if i = j then 3 else 2)
    (by decide) h
  rw [Fintype.card_fin] at he
  omega

theorem smooth_cubic {Q : Plane F} (hQ : Curve p Q (fun _ => 1) 3) (hK : 9 ≤ K)
    (L : ℕ) (P : Plane F) (hP : P ≠ 0) (hL : P.IsHomogeneous L) :
    3 * ∑ i, mvPolyMult P (p i) ≤ K * L := by
  refine uniform_bound p (Q := fun _ : Unit => Q) (m := fun _ _ => 1)
    (D := 3) (fun _ => hQ) (r := 1) (by simp) (by decide) (by simp)
    (by simpa using hK) L P hP hL

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ArcBounds
