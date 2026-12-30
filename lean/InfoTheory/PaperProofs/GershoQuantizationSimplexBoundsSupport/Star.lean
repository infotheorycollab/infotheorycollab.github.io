import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! A finite obstruction to extending a regular Delaunay star. -/
namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module.Finite ℝ E]

theorem no_four (dim : Module.finrank ℝ E = 3)
    (a b c d : E) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : ⟪a,b⟫ = 0) (hac : ⟪a,c⟫ = 0) (had : ⟪a,d⟫ = 0)
    (hbc : ⟪b,c⟫ = 0) (hbd : ⟪b,d⟫ = 0) (hcd : ⟪c,d⟫ = 0) : d = 0 := by
  by_contra hd
  let v : Fin 4 → E := ![a,b,c,d]
  have li : LinearIndependent ℝ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i <;> simp [v, ha, hb, hc, hd]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [v, real_inner_comm b a, real_inner_comm c a, real_inner_comm d a,
          real_inner_comm c b, real_inner_comm d b, real_inner_comm d c]
  have h := li.fintype_card_le_finrank
  rw [dim] at h
  norm_num at h

/-- In midpoint coordinates ±e, the opposite vertices c and r of
consecutive regular tetrahedra satisfy c + r = (2/3)d. -/
theorem star_step (dim : Module.finrank ℝ E = 3) (e c d r : E)
    (he : e ≠ 0) (hd : d ≠ 0) (hne : r ≠ c)
    (ec : ⟪e,c⟫ = 0) (ed : ⟪e,d⟫ = 0) (er : ⟪e,r⟫ = 0)
    (hc : ‖c‖ ^ 2 = ‖d‖ ^ 2) (hr : ‖r‖ ^ 2 = ‖d‖ ^ 2)
    (cd : ⟪d,c⟫ = ‖d‖ ^ 2 / 3) (rd : ⟪d,r⟫ = ‖d‖ ^ 2 / 3) :
    r + c = (2/3 : ℝ) • d := by
  apply sub_eq_zero.mp
  apply no_four dim e d (r-c) _ he hd (sub_ne_zero.mpr hne) ed
  all_goals
    simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm d r, real_inner_comm d c, real_inner_comm r c]
    <;> linarith

/-- Impossible to continue a regular Delaunay star for six successive cells.
The edge endpoints are ±e, and u is squared distance to their midpoint.
No hypothesis that the sector angles sum to a full turn is required. -/
theorem no_six_cells (dim : Module.finrank ℝ E = 3) (e : E) (he : e ≠ 0)
    (p : ℕ → E) (u : ℝ) (hu : 0 < u)
    (rad : ∀ i ≤ 6, ‖p i‖ ^ 2 = u)
    (plane : ∀ i ≤ 6, ⟪e,p i⟫ = 0)
    (side : ∀ i < 6, ⟪p i,p (i+1)⟫ = u/3)
    (distinct : ∀ i < 5, p (i+2) ≠ p i) :
    ‖p 6 - (1/4 : ℝ) • (p 0 + p 1)‖ ^ 2 <
      ‖p 0 - (1/4 : ℝ) • (p 0 + p 1)‖ ^ 2 := by
  let f (i : ℕ) := ⟪p i,p 0 + p 1⟫
  have step (i : ℕ) (h : i < 5) : f (i+2) + f i = 2/3 * f (i+1) := by
    have h₁ := rad (i+1) (by omega)
    have h₂ : p (i+1) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h₁
      linarith
    have eq := star_step dim e (p i) (p (i+1)) (p (i+2)) he h₂ (distinct i h)
      (plane i (by omega)) (plane _ (by omega)) (plane _ (by omega))
      ((rad i (by omega)).trans h₁.symm) ((rad _ (by omega)).trans h₁.symm)
      (by rw [real_inner_comm, side i (by omega), h₁])
      (by rw [side (i+1) (by omega), h₁])
    unfold f
    rw [← inner_add_left, eq, real_inner_smul_left]
  have a : f 0 = 4*u/3 := by
    simp only [f, inner_add_right, real_inner_self_eq_norm_sq, rad 0 (by decide)]
    linarith [show ⟪p 0,p 1⟫ = u/3 from side 0 (by decide)]
  have b : f 1 = 4*u/3 := by
    simp only [f, inner_add_right, real_inner_self_eq_norm_sq, rad 1 (by decide),
      real_inner_comm (p 0) (p 1)]
    linarith [show ⟪p 0,p 1⟫ = u/3 from side 0 (by decide)]
  have t : f 6 = 1052*u/729 := by
    have h₀ := step 0 (by decide)
    have h₁ := step 1 (by decide)
    have h₂ := step 2 (by decide)
    have h₃ := step 3 (by decide)
    have h₄ := step 4 (by decide)
    norm_num at h₀ h₁ h₂ h₃ h₄
    linarith
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
    rad 6 (by decide), rad 0 (by decide)]
  unfold f at a t
  linarith

/-- A nonempty family of regular empty-sphere tetrahedra about the fixed
edge ±e cannot always be continued across the next face. R x y records
the two opposite vertices in traversal order. -/
theorem star_obstruction (dim : Module.finrank ℝ E = 3) (e : E) (he : 0 < ‖e‖)
    (R : E → E → Prop) (start : ∃ x y, R x y)
    (regular : ∀ x y, R x y →
      ‖x-e‖ = 2*‖e‖ ∧ ‖x+e‖ = 2*‖e‖ ∧ ‖x-y‖ = 2*‖e‖)
    (next : ∀ x y, R x y → ∃ z, R y z ∧ z ≠ x)
    (empty : ∀ x y a b, R x y → R a b →
      ‖x - (1/4 : ℝ) • (x+y)‖ ^ 2 ≤ ‖a - (1/4 : ℝ) • (x+y)‖ ^ 2) : False := by
  classical
  let T := {p : E × E // R p.1 p.2}
  obtain ⟨x,y,hxy⟩ := start
  let follow (v : T) : T := ⟨(v.val.2,(next _ _ v.property).choose),
    (next _ _ v.property).choose_spec.1⟩
  let seq : ℕ → T := Nat.rec ⟨(x,y), hxy⟩ (fun _ v => follow v)
  let p (i : ℕ) := (seq i).val.1
  have rel (i : ℕ) : R (p i) (p (i+1)) := (seq i).property
  have diff (i : ℕ) : p (i+2) ≠ p i := (next _ _ (seq i).property).choose_spec.2
  have data (i : ℕ) : ‖p i‖ ^ 2 = 3*‖e‖ ^ 2 ∧ ⟪e,p i⟫ = 0 := by
    obtain ⟨hm,hp,_⟩ := regular _ _ (rel i)
    have a := norm_sub_sq_real (p i) e
    have b := norm_add_sq_real (p i) e
    rw [hm] at a
    rw [hp] at b
    rw [real_inner_comm]
    constructor <;> linarith
  apply (not_lt_of_ge (empty _ _ _ _ (rel 0) (rel 6)))
  apply no_six_cells dim e (norm_pos_iff.mp he) p (3*‖e‖ ^ 2)
    (by linarith [sq_pos_of_pos he]) (fun i _ => (data i).1) (fun i _ => (data i).2)
    _ (fun i _ => diff i)
  intro i _
  have hs := norm_sub_sq_real (p i) (p (i+1))
  rw [(regular _ _ (rel i)).2.2] at hs
  linarith [(data i).1, (data (i+1)).1]

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
