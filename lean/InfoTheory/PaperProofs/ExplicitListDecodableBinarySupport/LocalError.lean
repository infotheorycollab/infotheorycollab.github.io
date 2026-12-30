import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Quadrature

/-! Uniform two-sided control on compact subintervals away from zero. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory Filter Topology

structure Mesh (p b ε δ : ℝ) : Prop where
  left : 0 < b
  tol : 0 < ε
  step : 0 < δ
  osc : ∀ x ∈ Icc b (c p), ∀ y ∈ Icc b (c p),
    dist x y ≤ δ → density p x ≤ density p y+ε

variable {p b ε δ l r : ℝ}

lemma mesh_exists (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b) (he : 0 < ε) :
    ∃ δ, Mesh p b ε δ := by
  have hc := (density_cont hp).mono (show Icc b (c p) ⊆ Ioc 0 (c p) from
    fun _ hx => ⟨hb.trans_le hx.1,hx.2⟩)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε he
  refine ⟨δ,hb,he,hδ,fun x hx y hy hxy => ?_⟩
  have hh := h x hx y hy hxy
  rw [Real.dist_eq,abs_le] at hh
  linarith [hh.2]

lemma floor_exists (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb : b ∈ Ioc 0 (c p)) :
    ∃ k : ℝ, 0 < k ∧ ∀ t ∈ Icc b (c p), k ≤ density p t := by
  have hi : Icc b (c p) ⊆ Ioc 0 (c p) := fun _ hx => ⟨hb.1.trans_le hx.1,hx.2⟩
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.2)
    ((density_cont hp).mono hi)
  exact ⟨density p t,sqrt_pos.mpr (weight_pos hp (hi ht)),fun _ h => hm h⟩

variable (hp : p ∈ Ioo (0:ℝ) (1/2)) (h : Cell p l r) (m : Mesh p b ε δ)
    (hb : b ≤ l) (hw : r-l ≤ δ)
include hp h m hb hw

lemma Cell.local_upper :
    err p l r ≤ (mass p r-mass p l+ε*(r-l))^2/2 := by
  have hl := m.left.trans_le hb
  have hi : Icc l r ⊆ Ioc 0 (c p) := fun _ hx => ⟨hl.trans_le hx.1,hx.2.trans h.cap⟩
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.ord)
    ((density_cont hp).mono hi)
  have hs : ∀ x ∈ Icc l r, density p x ≤ density p t + ε := by
    intro x hx
    refine m.osc x ⟨hb.trans hx.1,hx.2.trans h.cap⟩ t ⟨hb.trans ht.1,ht.2.trans h.cap⟩ ?_
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hx.1,hx.2,ht.1,ht.2]
  have hn : 0 ≤ density p t := sqrt_nonneg _
  refine (h.err_max hp hl hs).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (add_nonneg hn m.tol.le) h.width) ?_ 2) (by norm_num))
  rw [add_mul]
  exact add_le_add_left (h.mass_min hp (k:=density p t) (fun _ he => hm he)) _

lemma Cell.local_lower {τ : ℝ} (htau : 0 ≤ τ) :
    2*τ*(mass p r-mass p l-ε*(r-l))-τ^2 ≤ 2*err p l r := by
  have hl := m.left.trans_le hb
  have hi : Icc l r ⊆ Ioc 0 (c p) := fun _ hx => ⟨hl.trans_le hx.1,hx.2.trans h.cap⟩
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.ord)
    ((density_cont hp).mono hi)
  have hs : ∀ x ∈ Icc l r, density p x ≤ density p t + ε := by
    intro x hx
    refine m.osc x ⟨hb.trans hx.1,hx.2.trans h.cap⟩ t ⟨hb.trans ht.1,ht.2.trans h.cap⟩ ?_
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hx.1,hx.2,ht.1,ht.2]
  have hn : 0 ≤ density p t := sqrt_nonneg _
  have hmin := h.err_min hp hl hn (fun _ hx => hm hx)
  nlinarith only [hmin,mul_le_mul_of_nonneg_left (h.mass_max hp hs) htau,sq_nonneg (τ-density p t*(r-l))]

open Lean in
run_cmd do
  for n in #[``Mesh, ``mesh_exists, ``floor_exists, ``Cell.local_upper, ``Cell.local_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
