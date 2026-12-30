import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReflectionArrays

/-! An exact reduction of universal attainability to a smaller pair of antenna
dimensions, with no generic-rank hypotheses. -/
noncomputable section
open Module
namespace InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
variable {K M N D : ℕ} {x : Fin (M+1)} {y : Fin (N+1)} {u : Fin (D+1)}

theorem send_to_reverse (hD : D ≤ (K-1)*M) (hN : (K-1)*M ≤ D+N)
    (ha : Attainable K M N (x,y)) (G : CrossLink K D M) :
    ∃ V : Fin K → Submodule ℂ (Vec M), (∀ i, finrank ℂ (V i) = x.val) ∧
      ∀ j : Fin K, (K-1)*x.val ≤
        finrank ℂ ((box j V).comap (LinearMap.pi fun i : Others j => G i.val j)) + y.val := by
  let A (j : Fin K) : Vec D →ₗ[ℂ] Block j M := LinearMap.pi fun i => G i.val j
  choose B hB using fun j => quotient_link (F:=Vec N) (A j)
    (by rw [block_rank]; simpa [Vec] using hD)
    (by rw [block_rank]; simpa [Vec] using hN)
  obtain ⟨V,hV,h⟩ := row_feasible ha B
  refine ⟨V,hV,fun j => ?_⟩
  have hh := hB j (box j V)
  rw [box_rank j V hV] at hh
  exact hh.trans (Nat.add_le_add_left (h j) _)

theorem necessary_count (hK : 0 < K) (hD : D ≤ (K-1)*M) (hN : (K-1)*M ≤ D+N)
    (ha : Attainable K M N (x,y)) : (K-1)*x.val ≤ D+y.val := by
  obtain ⟨V,_,hV⟩ := send_to_reverse hD hN ha 0
  have h := hV ⟨0,hK⟩
  refine h.trans (Nat.add_le_add_right ?_ _)
  exact Submodule.finrank_le _ |>.trans (by simp [Vec])

theorem reverse_of_attainable (hD : D ≤ (K-1)*M) (hN : (K-1)*M ≤ D+N)
    (ha : Attainable K M N (x,y)) (hu : u.val+y.val ≤ (K-1)*x.val) :
    Attainable K D M (u,x) := by
  intro G
  obtain ⟨V,hV,h⟩ := send_to_reverse hD hN ha G
  let A (j : Fin K) : Vec D →ₗ[ℂ] Block j M := LinearMap.pi fun i => G i.val j
  choose U hU hr using fun j => smaller ((box j V).comap (A j)) (d:=u.val)
    (Nat.le_of_add_le_add_right (hu.trans (h j)))
  refine ⟨U,V,hr,hV,fun j i hji => ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact box_mem.mp (show A j z ∈ box j V from hU j hz) ⟨i,hji.symm⟩

theorem attainable_of_reverse (hD : D+N ≤ (K-1)*M)
    (ha : Attainable K D M (u,x)) (hu : (K-1)*x.val ≤ u.val+y.val) :
    Attainable K M N (x,y) := by
  apply of_row_feasible
  intro H
  choose A hA using fun j => kernel_link (E:=Vec D) (row H j)
    (by rw [block_rank]; simpa [Vec] using hD)
  let G : CrossLink K D M := fun i j => if h : i ≠ j then
    (LinearMap.proj (⟨i,h⟩ : Others j)).comp (A j) else 0
  obtain ⟨U,V,hU,hV,h⟩ := ha G
  refine ⟨V,hV,fun j => ?_⟩
  have hs : (U j).map (A j) ≤ box j V := by
    rintro _ ⟨z,hz,rfl⟩
    apply box_mem.mpr
    intro i
    have hh := h j i.val i.property.symm (Submodule.mem_map_of_mem (f:=G i.val j) hz)
    simpa [G,i.property] using hh
  have hm := hA j _ _ hs
  rw [box_rank j V hV,hU j] at hm
  dsimp only at hm
  omega

theorem attainable_reflection (hD : D+N = (K-1)*M)
    (hu : u.val+y.val = (K-1)*x.val) :
    Attainable K M N (x,y) ↔ Attainable K D M (u,x) :=
  ⟨fun h => reverse_of_attainable (by omega) hD.ge h hu.le,
    fun h => attainable_of_reverse hD.le h hu.ge⟩

open Lean in
run_cmd do
  for d in #[``send_to_reverse,``necessary_count,``reverse_of_attainable,``attainable_of_reverse,
    ``attainable_reflection] do
    let extra := (← Lean.collectAxioms d).filter (· ∉ [``propext,``Classical.choice,``Quot.sound])
    unless extra.isEmpty do throwError "{d} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
