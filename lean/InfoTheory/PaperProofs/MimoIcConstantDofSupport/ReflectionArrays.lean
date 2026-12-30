import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReflectionRanks

/-! Reversal of the incoming links, keeping the same subspaces at each
transmitter for every other receiver. -/
noncomputable section
open Module
namespace InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
variable {K M N D : ℕ}

abbrev Others (j : Fin K) := {i : Fin K // i ≠ j}
abbrev Vec (m : ℕ) := Fin m → ℂ
abbrev Block (j : Fin K) (m : ℕ) := Others j → Vec m

theorem others_card (j : Fin K) : Fintype.card (Others j) = K-1 := by
  rw [Fintype.card_subtype_compl (fun i : Fin K => i = j), Fintype.card_subtype_eq,
    Fintype.card_fin]

theorem block_rank (j : Fin K) (m : ℕ) : finrank ℂ (Block j m) = (K-1)*m := by
  rw [finrank_pi_fintype]
  simp [Vec]

def boxMap (j : Fin K) (V : Fin K → Submodule ℂ (Vec M)) :
    ((i : Others j) → V i.val) →ₗ[ℂ] Block j M :=
  LinearMap.pi fun i => (V i.val).subtype.comp (LinearMap.proj i)

def box (j : Fin K) (V : Fin K → Submodule ℂ (Vec M)) := (boxMap j V).range

theorem box_mem {j : Fin K} {V : Fin K → Submodule ℂ (Vec M)} {z : Block j M} :
    z ∈ box j V ↔ ∀ i : Others j, z i ∈ V i.val := by
  constructor
  · rintro ⟨u,rfl⟩ i
    exact (u i).property
  · intro h
    exact ⟨fun i => ⟨z i,h i⟩,rfl⟩

theorem box_rank (j : Fin K) (V : Fin K → Submodule ℂ (Vec M)) {x : ℕ}
    (h : ∀ i, finrank ℂ (V i) = x) : finrank ℂ (box j V) = (K-1)*x := by
  have hi : Function.Injective (boxMap j V) := by
    intro a b he
    funext i
    exact Subtype.ext (congrFun he i)
  rw [box,LinearMap.finrank_range_of_inj hi,finrank_pi_fintype]
  simp [h]

def row (H : CrossLink K M N) (j : Fin K) : Block j M →ₗ[ℂ] Vec N :=
  LinearMap.lsum ℂ (fun _ : Others j => Vec M) ℂ (fun i => H j i)

theorem row_single (H : CrossLink K M N) (j : Fin K) (i : Others j) (v : Vec M) :
    row H j (Pi.single i v) = H j i v :=
  LinearMap.lsum_piSingle ℂ _ ℂ _ _ _

theorem box_single {j : Fin K} (i : Others j) {V : Fin K → Submodule ℂ (Vec M)}
    {u : Vec M} (hu : u ∈ V i.val) : Pi.single i u ∈ box j V := by
  rw [box_mem]
  intro k
  by_cases h : k = i
  · subst k; simpa using hu
  · simp [Pi.single_eq_of_ne h]

theorem row_feasible {x : Fin (M+1)} {y : Fin (N+1)} (ha : Attainable K M N (x,y))
    (B : ∀ j : Fin K, Block j M →ₗ[ℂ] Vec N) :
    ∃ V : Fin K → Submodule ℂ (Vec M), (∀ i, finrank ℂ (V i) = x.val) ∧
      ∀ j, finrank ℂ ((box j V).map (B j)) ≤ y.val := by
  let H : CrossLink K M N := fun j i => if h : i ≠ j then
    (B j).comp (LinearMap.single ℂ (fun _ : Others j => Vec M) ⟨i,h⟩) else 0
  obtain ⟨V,W,hV,hW,h⟩ := ha H
  refine ⟨V,hV,fun j => ?_⟩
  apply le_trans _ (hW j).le
  apply Submodule.finrank_mono
  rintro _ ⟨z,hz,rfl⟩
  rw [← Finset.univ_sum_single z,map_sum]
  apply Submodule.sum_mem
  intro i _
  have hh := h i.val j i.property (Submodule.mem_map_of_mem (f:=H j i.val)
    (box_mem.mp hz i))
  simpa [H,i.property] using hh

theorem of_row_feasible {x : Fin (M+1)} {y : Fin (N+1)}
    (h : ∀ H : CrossLink K M N, ∃ V : Fin K → Submodule ℂ (Vec M),
      (∀ i, finrank ℂ (V i) = x.val) ∧ ∀ j, finrank ℂ ((box j V).map (row H j)) ≤ y.val) :
    Attainable K M N (x,y) := by
  intro H
  obtain ⟨V,hV,hh⟩ := h H
  choose W hW hr using fun j => exists_larger_subspace _ (hh j)
    (by simpa [Vec] using Nat.le_of_lt_succ y.isLt)
  refine ⟨V,W,hV,hr,fun i j hij => le_trans ?_ (hW j)⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨Pi.single (⟨i,hij⟩ : Others j) v,box_single _ hv,row_single H j ⟨i,hij⟩ v⟩

/-- Given a transmit dimension x, all interference above r*x is automatic. -/
theorem automatic {x : Fin (M+1)} {y : Fin (N+1)} (hy : (K-1)*x.val ≤ y.val) :
    Attainable K M N (x,y) := by
  obtain ⟨S,_,hs⟩ := exists_larger_subspace (⊥ : Submodule ℂ (Vec M))
    (q:=x.val) (by simp [finrank_bot]) (by simpa [Vec] using Nat.le_of_lt_succ x.isLt)
  apply of_row_feasible
  intro H
  refine ⟨fun _ => S,fun _ => hs,fun j => ?_⟩
  have hh := image_rank (row H j) (box j (fun _ => S))
  rw [box_rank _ _ (fun _ => hs)] at hh
  omega

open Lean in
run_cmd do
  for d in #[``others_card,``block_rank,``box_mem,``box_rank,``row_single,``box_single,
    ``row_feasible,``of_row_feasible,``automatic] do
    let extra := (← Lean.collectAxioms d).filter (· ∉ [``propext,``Classical.choice,``Quot.sound])
    unless extra.isEmpty do throwError "{d} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
