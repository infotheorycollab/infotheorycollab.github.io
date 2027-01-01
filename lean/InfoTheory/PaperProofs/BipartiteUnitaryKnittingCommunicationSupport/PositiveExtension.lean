import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.Selector
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.CyclicGram
import Mathlib.Analysis.Convex.Cone.Extension

/-! A finite-dimensional matrix form of the M. Riesz extension theorem. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma real_trace_represent (f : Matrix ι ι ℂ →ₗ[ℝ] ℝ) :
    ∃ A : Matrix ι ι ℂ, A.IsHermitian ∧ ∀ X : Matrix ι ι ℂ, X.IsHermitian → (A*X).trace.re = f X := by
  let F : Matrix ι ι ℂ →ₗ[ℂ] ℂ := {
    toFun := fun X => (f X : ℂ) - (f (Complex.I • X) : ℂ) * Complex.I
    map_add' := by intros; simp [smul_add]; ring
    map_smul' := by
      intro z X
      have h : z • X = z.re • X + z.im • (Complex.I • X) := by
        rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]
      have h' : Complex.I • (z • X) = z.re • (Complex.I • X) - z.im • X := by
        rw [h,smul_add,smul_comm Complex.I z.re,smul_comm Complex.I z.im,smul_smul]
        simp [sub_eq_add_neg]
      rw [h',h,map_add,map_sub,map_smul f z.re,map_smul f z.im,map_smul f z.re,map_smul f z.im]
      simp only [smul_eq_mul,RingHom.id_apply,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
      conv_rhs => rw [← Complex.re_add_im z]
      ring_nf
      simp [Complex.I_sq] }
  obtain ⟨D,hd⟩ := trace_represent F
  refine ⟨(2:ℂ)⁻¹ • (D + Dᴴ),?_,fun X hx => ?_⟩
  · simp [Matrix.IsHermitian,add_comm]
  have he : (Dᴴ * X).trace = star (D*X).trace := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hx.eq,Matrix.trace_mul_comm]
  rw [Matrix.smul_mul,Matrix.add_mul,Matrix.trace_smul,Matrix.trace_add,he,hd]
  simp [F]; ring

lemma psd_of_positive_test {A : Matrix ι ι ℂ} (ha : A.IsHermitian)
    (h : ∀ X : Matrix ι ι ℂ, X.PosSemidef → 0 ≤ (A*X).trace.re) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨ha,fun x => ?_⟩
  have hx := h _ (ketbra_posSemidef x)
  rw [trace_mul_ketbra] at hx
  exact Complex.le_def.mpr ⟨hx,(isHermitian_quad_im ha x).symm⟩

lemma trace_positive_represent (f : Matrix ι ι ℂ →ₗ[ℝ] ℝ)
    (h : ∀ X : Matrix ι ι ℂ, X.PosSemidef → 0 ≤ f X) :
    ∃ A : Matrix ι ι ℂ, A.PosSemidef ∧ ∀ X : Matrix ι ι ℂ, X.IsHermitian → f X = (A*X).trace.re := by
  obtain ⟨A,ha,he⟩ := real_trace_represent f
  refine ⟨A,psd_of_positive_test ha (fun X hx => ?_),fun X hx => (he X hx).symm⟩
  rw [he X hx.isHermitian]
  exact h X hx

private def acPositive (X : Matrix ι ι ℂ) : Prop := (X + Xᴴ).PosSemidef

private lemma ac_add {X Y : Matrix ι ι ℂ} (hx : acPositive X) (hy : acPositive Y) :
    acPositive (X+Y) := by
  unfold acPositive
  rw [Matrix.conjTranspose_add,add_add_add_comm]; exact hx.add hy

private lemma ac_scale {X : Matrix ι ι ℂ} (hx : acPositive X) {c : ℝ} (hc : 0 ≤ c) :
    acPositive (c • X) := by
  unfold acPositive
  rw [← Complex.coe_smul,Matrix.conjTranspose_smul,show star (c:ℂ) = (c:ℂ) by simp,← smul_add]
  exact hx.smul (Complex.zero_le_real.mpr hc)

private lemma ac_psd {X : Matrix ι ι ℂ} (hx : X.PosSemidef) : acPositive X := by
  unfold acPositive; rw [hx.isHermitian.eq]; exact hx.add hx

private lemma ac_iff {X : Matrix ι ι ℂ} (hx : X.IsHermitian) (h : acPositive X) :
    X.PosSemidef := by
  unfold acPositive at h
  rw [hx.eq,← two_smul ℂ] at h
  have h1 := h.smul (show 0 ≤ (2:ℂ)⁻¹ by simp)
  rw [smul_smul,inv_mul_cancel₀ (by norm_num),one_smul] at h1
  exact h1

private lemma ac_shift (X : Matrix ι ι ℂ) :
    ∃ b : ℝ, ∀ c : ℝ, b ≤ c → acPositive ((c:ℂ) • 1 + X) := by
  let b := (Xᴴ * X).trace.re
  refine ⟨(b+1)/2,fun c hc => ?_⟩
  have h1 := trace_slack (Matrix.posSemidef_conjTranspose_mul_self X)
  have h2 := Matrix.posSemidef_conjTranspose_mul_self (1 + X)
  have h3 := (Matrix.PosSemidef.one : (1 : Matrix ι ι ℂ).PosSemidef).smul
    (Complex.zero_le_real.mpr (show 0 ≤ 2*c-b-1 by linarith))
  unfold acPositive
  convert (h1.add h2).add h3 using 1
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one]
  ext i j
  simp [b]; ring


abbrev SlackTuple (ι : Type*) :=
  ℝ × ℝ × Matrix ι ι ℂ × Matrix ι ι ℂ × Matrix ι ι ℂ

private def slackCone (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] : PointedCone ℝ (SlackTuple ι) where
  carrier := {x | 0 ≤ x.2.1 ∧ acPositive x.2.2.1 ∧ acPositive x.2.2.2.1 ∧ acPositive x.2.2.2.2}
  zero_mem' := ⟨le_rfl,ac_psd Matrix.PosSemidef.zero,ac_psd Matrix.PosSemidef.zero,
    ac_psd Matrix.PosSemidef.zero⟩
  add_mem' := fun hx hy => ⟨add_nonneg hx.1 hy.1,ac_add hx.2.1 hy.2.1,
    ac_add hx.2.2.1 hy.2.2.1,ac_add hx.2.2.2 hy.2.2.2⟩
  smul_mem' := fun ⟨c,hc⟩ _ hx => ⟨mul_nonneg hc hx.1,ac_scale hx.2.1 hc,
    ac_scale hx.2.2.1 hc,ac_scale hx.2.2.2 hc⟩

private lemma slack_dense (p : Submodule ℝ (SlackTuple ι)) {d : ℝ} {J : Matrix ι ι ℂ}
    (h1 : (d,0,1,1,1) ∈ p) (h2 : (0,1,0,J,0) ∈ p) :
    ∀ y, ∃ x : p, (x : SlackTuple ι) + y ∈ slackCone ι := by
  rintro ⟨u,v,X,Y,Z⟩
  obtain ⟨a,ha⟩ := ac_shift X
  obtain ⟨b,hb⟩ := ac_shift ((-v) • J + Y)
  obtain ⟨c,hc⟩ := ac_shift Z
  let t := max a (max b c)
  refine ⟨⟨_,p.add_mem (p.smul_mem t h1) (p.smul_mem (-v) h2)⟩,?_⟩
  change 0 ≤ t*0 + (-v)*1 + v ∧ acPositive ((t • (1 : Matrix ι ι ℂ) + (-v) • 0) + X) ∧
    acPositive ((t • (1 : Matrix ι ι ℂ) + (-v) • J) + Y) ∧
    acPositive ((t • (1 : Matrix ι ι ℂ) + (-v) • 0) + Z)
  simp only [smul_zero,add_zero,add_assoc,← Complex.coe_smul]
  exact ⟨by linarith,ha t (le_max_left _ _),hb t ((le_max_left _ _).trans (le_max_right _ _)),
    hc t ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem slack_extension (p : Submodule ℝ (SlackTuple ι)) {d δ : ℝ} {J : Matrix ι ι ℂ}
    (h1 : (d,0,1,1,1) ∈ p) (h2 : (0,1,0,J,0) ∈ p)
    (hh : ∀ s t X Y Z, (s,t,X,Y,Z) ∈ p → X.IsHermitian ∧ Y.IsHermitian ∧ Z.IsHermitian)
    (hp : ∀ s t X Y Z, (s,t,X,Y,Z) ∈ p → 0 ≤ t → X.PosSemidef → Y.PosSemidef →
      Z.PosSemidef → 0 ≤ s - t * δ) :
    ∃ (A B C : Matrix ι ι ℂ) (u : ℝ), A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ 0 ≤ u ∧
      ∀ s t X Y Z, (s,t,X,Y,Z) ∈ p →
      (A*X).trace.re + (B*Y).trace.re + (C*Z).trace.re + t*u = s - t * δ := by
  let f : SlackTuple ι →ₗ[ℝ] ℝ := {
    toFun x := x.1 - x.2.1 * δ
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp; ring }
  have hn : ∀ x : (f.toPMap p).domain, (x : SlackTuple ι) ∈ slackCone ι →
      0 ≤ f.toPMap p x := by
    rintro ⟨⟨s,t,X,Y,Z⟩,hx⟩ h
    obtain ⟨hx1,hy,hz⟩ := hh s t X Y Z hx
    exact hp s t X Y Z hx h.1 (ac_iff hx1 h.2.1) (ac_iff hy h.2.2.1) (ac_iff hz h.2.2.2)
  obtain ⟨g,hg,hg0⟩ := riesz_extension (slackCone ι) (f.toPMap p) hn (slack_dense p h1 h2)
  let fA : Matrix ι ι ℂ →ₗ[ℝ] ℝ := {
    toFun X := g (0,0,X,0,0)
    map_add' := by intro X Y; simpa using map_add g (0,0,X,0,0) (0,0,Y,0,0)
    map_smul' := by intro a X; simpa using map_smul g a (0,0,X,0,0) }
  let fB : Matrix ι ι ℂ →ₗ[ℝ] ℝ := {
    toFun X := g (0,0,0,X,0)
    map_add' := by intro X Y; simpa using map_add g (0,0,0,X,0) (0,0,0,Y,0)
    map_smul' := by intro a X; simpa using map_smul g a (0,0,0,X,0) }
  let fC : Matrix ι ι ℂ →ₗ[ℝ] ℝ := {
    toFun X := g (0,0,0,0,X)
    map_add' := by intro X Y; simpa using map_add g (0,0,0,0,X) (0,0,0,0,Y)
    map_smul' := by intro a X; simpa using map_smul g a (0,0,0,0,X) }
  have hz := ac_psd (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
  obtain ⟨A,ha,hea⟩ := trace_positive_represent fA (fun X hx => hg0 (0,0,X,0,0)
    ⟨le_rfl,ac_psd hx,hz,hz⟩)
  obtain ⟨B,hb,heb⟩ := trace_positive_represent fB (fun X hx => hg0 (0,0,0,X,0)
    ⟨le_rfl,hz,ac_psd hx,hz⟩)
  obtain ⟨C,hc,hec⟩ := trace_positive_represent fC (fun X hx => hg0 (0,0,0,0,X)
    ⟨le_rfl,hz,hz,ac_psd hx⟩)
  refine ⟨A,B,C,g (0,1,0,0,0),ha,hb,hc,hg0 _ ⟨zero_le_one,hz,hz,hz⟩,?_⟩
  intro s t X Y Z h
  obtain ⟨hx,hy,hz'⟩ := hh _ _ _ _ _ h
  have h0 : g (s,0,0,0,0) = 0 := by
    have hge := hg0 (s,0,0,0,0) ⟨le_rfl,hz,hz,hz⟩
    have hle := hg0 (-(s,0,0,0,0)) (by
      rw [show -(s,(0:ℝ),(0:Matrix ι ι ℂ),(0:Matrix ι ι ℂ),(0:Matrix ι ι ℂ)) = (-s,0,0,0,0) by ext <;> simp]; exact ⟨le_rfl,hz,hz,hz⟩)
    rw [map_neg] at hle
    linarith
  have he : g (s,t,X,Y,Z) = s-t*δ := hg ⟨_,h⟩
  rw [← hea X hx,← heb Y hy,← hec Z hz']
  change g (0,0,X,0,0) + g (0,0,0,Y,0) + g (0,0,0,0,Z) + t • g (0,1,0,0,0) = _
  rw [← map_smul,← map_add,← map_add,← map_add,← add_zero (g _)]
  conv_lhs => arg 2; rw [← h0]
  rw [← map_add]
  simpa using he

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
