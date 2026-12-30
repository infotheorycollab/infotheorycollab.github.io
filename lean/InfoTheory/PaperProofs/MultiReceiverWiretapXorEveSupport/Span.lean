import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Rigidity

/-! Explicit bases from singleton and pair columns. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
open Finset

variable {X Z : Type*} [Fintype X] [DecidableEq X]
def atom (i x : X) : ℝ := if x = i then 1 else 0
def sym (i j x y : X) := atom i x * atom j y + atom j x * atom i y

theorem span_of_sym {w : Z → X → ℝ}
    (h : ∀ i j, sym i j ∈ Submodule.span ℝ (Set.range (fun z => outer (w z)))) :
    QuadraticSpan w := by
  intro M hM
  have decomp : M = ∑ i, ∑ j, (M i j / 2) • sym i j := by
    funext x y
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sym, mul_add, sum_add_distrib]
    simp [atom, mul_ite, hM y x]
  rw [decomp]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (h i j)

omit [Fintype X] [DecidableEq X] in
private theorem scaled {w : Z → X → ℝ} {v : X → ℝ} {r : ℝ} (hr : r ≠ 0)
    (h : ∃ z, w z = r • v) :
    outer v ∈ Submodule.span ℝ (Set.range (fun z => outer (w z))) := by
  obtain ⟨z,hz⟩ := h
  have e : outer v = (r*r)⁻¹ • outer (w z) := by
    rw [hz]
    funext x y
    simp only [outer, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z,rfl⟩)

theorem singleton_pair_span {w : Z → X → ℝ} {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    (one : ∀ i, ∃ z, w z = r • atom i)
    (two : ∀ i j, i ≠ j → ∃ z, w z = s • (atom i + atom j)) :
    QuadraticSpan w := by
  apply span_of_sym
  intro i j
  by_cases h : i = j
  · subst j
    have e : sym i i = outer (atom i) + outer (atom i) := rfl
    rw [e]
    exact Submodule.add_mem _ (scaled hr (one i)) (scaled hr (one i))
  have e : sym i j = outer (atom i + atom j) - outer (atom i) - outer (atom j) := by
    funext x y
    simp only [sym, outer, Pi.add_apply, Pi.sub_apply]
    ring
  rw [e]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (scaled hs (two i j h))
    (scaled hr (one i))) (scaled hr (one j))

/-- A common baseline permits strictly positive rational perturbations without
    a determinant test. Pairs here are ordered, including repeated indices. -/
theorem shifted_span {w : Z → X → ℝ} {r : ℝ} (hr : r ≠ 0) (v : X → ℝ)
    (base : ∃ z, w z = v)
    (one : ∀ i, ∃ z, w z = v + r • atom i)
    (two : ∀ i j, ∃ z, w z = v + r • (atom i + atom j)) :
    QuadraticSpan w := by
  apply span_of_sym
  intro i j
  obtain ⟨z,hz⟩ := base
  obtain ⟨a,ha⟩ := one i
  obtain ⟨b,hb⟩ := one j
  obtain ⟨c,hc⟩ := two i j
  have e : sym i j = (r*r)⁻¹ • (outer (w c) - outer (w a) - outer (w b) + outer (w z)) := by
    rw [hc, ha, hb, hz]
    funext x y
    simp only [sym, outer, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [e]
  have mem (d : Z) : outer (w d) ∈ Submodule.span ℝ (Set.range (fun z => outer (w z))) :=
    Submodule.subset_span ⟨d,rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.sub_mem _ (Submodule.sub_mem _ (mem c) (mem a)) (mem b)) (mem z))

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
