import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingBounds
import Mathlib.Data.ZMod.Basic

/-! The undirected one-hop bonds and the four incident positions on a torus. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

abbrev FadingTorusVertex (m : ℕ) := ZMod m × ZMod m
abbrev FadingTorusBond (m : ℕ) := Bool × FadingTorusVertex m

variable {m : ℕ}

def fadingTorusNeighbor (v : FadingTorusVertex m) (i : Fin 4) : FadingTorusVertex m :=
  ![(v.1+1, v.2), (v.1, v.2+1), (v.1-1, v.2), (v.1, v.2-1)] i

def fadingTorusIncident (v : FadingTorusVertex m) (i : Fin 4) : FadingTorusBond m :=
  ![(false, v), (true, v), (false, (v.1-1, v.2)), (true, (v.1, v.2-1))] i

private theorem fadingZMod_natCast_ne_zero {k : ℕ} (hk : 0 < k) (hkm : k < m) :
    (k : ZMod m) ≠ 0 := by
  intro hz
  have he := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hkm, ZMod.val_zero] at he
  exact hk.ne' he

private theorem fadingZMod_one_ne_zero (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  exact_mod_cast fadingZMod_natCast_ne_zero (m := m) (k := 1) (by decide) (by omega)

/-- A bond sample uses one bit per positively oriented horizontal or
vertical grid bond. Both endpoints hear the same state of that bond. -/
def fadingTorusGraph (hm : 2 ≤ m) (ω : FadingTorusBond m → Bool) : SimpleGraph (FadingTorusVertex m) where
  Adj a b := ((a.1+1, a.2) = b ∧ ω (false, a) = true) ∨
    ((b.1+1, b.2) = a ∧ ω (false, b) = true) ∨
    ((a.1, a.2+1) = b ∧ ω (true, a) = true) ∨
    ((b.1, b.2+1) = a ∧ ω (true, b) = true)
  symm := ⟨by intro a b; tauto⟩
  loopless := ⟨by
    rintro ⟨x, y⟩
    simp [fadingZMod_one_ne_zero hm]⟩

instance (hm : 2 ≤ m) (ω : FadingTorusBond m → Bool) : DecidableRel (fadingTorusGraph hm ω).Adj := by
  intro a b
  unfold fadingTorusGraph
  infer_instance

/-- The four compass neighbors are precisely the candidates for an
incident ON edge. -/
theorem fadingTorusGraph_adj (hm : 2 ≤ m) (ω : FadingTorusBond m → Bool) (v w : FadingTorusVertex m) :
    (fadingTorusGraph hm ω).Adj v w ↔
      ∃ i : Fin 4, fadingTorusNeighbor v i = w ∧ ω (fadingTorusIncident v i) = true := by
  rcases v with ⟨x,y⟩
  rcases w with ⟨x',y'⟩
  constructor
  · rintro (⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩)
    · exact ⟨0, he, h⟩
    · obtain ⟨hx, hy⟩ := Prod.mk.inj he
      have hwest : (x-1, y) = (x', y') := Prod.ext (sub_eq_iff_eq_add.mpr hx.symm) hy.symm
      exact ⟨2, hwest, by change ω (false, (x-1,y)) = true; rw [hwest]; exact h⟩
    · exact ⟨1, he, h⟩
    · obtain ⟨hx, hy⟩ := Prod.mk.inj he
      have hsouth : (x, y-1) = (x', y') := Prod.ext hx.symm (sub_eq_iff_eq_add.mpr hy.symm)
      exact ⟨3, hsouth, by change ω (true, (x,y-1)) = true; rw [hsouth]; exact h⟩
  · rintro ⟨i, he, h⟩
    fin_cases i
    · exact Or.inl ⟨he,h⟩
    · exact Or.inr (Or.inr (Or.inl ⟨he,h⟩))
    · change (x-1,y) = (x',y') at he
      obtain ⟨hx, hy⟩ := Prod.mk.inj he
      refine Or.inr (Or.inl ⟨Prod.ext (sub_eq_iff_eq_add.mp hx).symm hy.symm, ?_⟩)
      change ω (false, (x-1,y)) = true at h
      rwa [he] at h
    · change (x,y-1) = (x',y') at he
      obtain ⟨hx, hy⟩ := Prod.mk.inj he
      refine Or.inr (Or.inr (Or.inr ⟨Prod.ext hx.symm (sub_eq_iff_eq_add.mp hy).symm, ?_⟩))
      change ω (true, (x,y-1)) = true at h
      rwa [he] at h

theorem fadingTorusIncident_injective (hm : 2 ≤ m) (v : FadingTorusVertex m) :
    Function.Injective (fadingTorusIncident v) := by
  have h₁ := fadingZMod_one_ne_zero hm
  rcases v with ⟨x, y⟩
  intro i j he
  fin_cases i <;> fin_cases j <;>
    norm_num [fadingTorusIncident, Prod.mk.injEq, h₁] at he <;>
    first | rfl | (exfalso; apply h₁; linear_combination he)

theorem fadingTorusNeighbor_injective (hm : 3 ≤ m) (v : FadingTorusVertex m) :
    Function.Injective (fadingTorusNeighbor v) := by
  have h₁ := fadingZMod_one_ne_zero (m := m) (by omega)
  have h₂ : (2 : ZMod m) ≠ 0 := by
    exact_mod_cast fadingZMod_natCast_ne_zero (m := m) (k := 2) (by decide) (by omega)
  rcases v with ⟨x, y⟩
  intro i j he
  fin_cases i <;> fin_cases j <;>
    norm_num [fadingTorusNeighbor, Prod.mk.injEq, h₁] at he <;>
    first | rfl | (exfalso; apply h₂; linear_combination he) | (exfalso; apply h₂; linear_combination -he)

/-- The degree in the graph counts exactly the ON states of its four
distinct incident bonds. -/
theorem fadingTorusDegree_eq [NeZero m] (hm : 3 ≤ m) (ω : FadingTorusBond m → Bool)
    (v : FadingTorusVertex m) :
    (fadingTorusGraph (by omega : 2 ≤ m) ω).degree v =
      (Finset.univ.filter fun i => ω (fadingTorusIncident v i) = true).card := by
  let G := fadingTorusGraph (by omega : 2 ≤ m) ω
  let e : Fin 4 ↪ FadingTorusVertex m := ⟨fadingTorusNeighbor v, fadingTorusNeighbor_injective hm v⟩
  let active := Finset.univ.filter fun i => ω (fadingTorusIncident v i) = true
  have h : G.neighborFinset v = active.map e := by
    ext w
    rw [G.mem_neighborFinset, fadingTorusGraph_adj]
    simp only [Finset.mem_map, active, Finset.mem_filter, Finset.mem_univ, true_and]
    exact exists_congr fun i => and_comm
  change (G.neighborFinset v).card = _
  rw [h, Finset.card_map]

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingTorusGraph_adj, ``fadingTorusIncident_injective,
      ``fadingTorusNeighbor_injective, ``fadingTorusDegree_eq] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
