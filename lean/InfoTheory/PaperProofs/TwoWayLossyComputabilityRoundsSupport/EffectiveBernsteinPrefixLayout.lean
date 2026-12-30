import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldBank
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshRegisters

/-! # Mesh aliases into the shared Bernstein matrix bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix

open BernsteinMeshRegisters (Cell)

variable {k l : ℕ} {R : Type}

structure Layout (k l : ℕ) (R : Type) where
  core : Register k l ↪ R
  meshScratch : Cell ↪ R
  separate : ∀ c r, meshScratch c ≠ core r

private def meshSlot (k l : ℕ) : Cell → Register k l ⊕ Cell
  | .slope => .inl (.persistent .slope)
  | .reward => .inl (.persistent .rewardUpper)
  | .tolerance => .inl (.persistent .tolerance)
  | .one => .inl (.persistent .one)
  | .degree => .inl (.persistent .degree)
  | .grid => .inl (.persistent .grid)
  | .directions => .inl (.persistent .directions)
  | .eta => .inl (.persistent .eta)
  | .alpha => .inl (.persistent .alpha)
  | r => .inr r

private def meshAddress (k l : ℕ) : Cell ↪ Register k l ⊕ Cell :=
  ⟨meshSlot k l, by
    intro x y h
    cases x <;> cases y <;> first | rfl | cases h⟩

private def Layout.join (L : Layout k l R) : Register k l ⊕ Cell ↪ R where
  toFun
    | .inl c => L.core c
    | .inr c => L.meshScratch c
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (L.core.injective h)
    · exact ((L.separate b a) h.symm).elim
    · exact ((L.separate a b) h).elim
    · exact congrArg Sum.inr (L.meshScratch.injective h)

def Layout.mesh (L : Layout k l R) : Cell ↪ R := (meshAddress k l).trans L.join

/-- Extend any already chosen finite core bank with independent mesh registers. -/
def padded (k l : ℕ) (Extra : Type) : Layout k l (Register k l ⊕ (Cell ⊕ Extra)) where
  core := pad k l _
  meshScratch := ⟨fun r => .inr (.inl r), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  separate := fun _ _ => Sum.inr_ne_inl

@[simp] theorem mesh_slope (L : Layout k l R) : L.mesh .slope = persistent L.core .slope := rfl
@[simp] theorem mesh_reward (L : Layout k l R) : L.mesh .reward = persistent L.core .rewardUpper := rfl
@[simp] theorem mesh_tolerance (L : Layout k l R) : L.mesh .tolerance = persistent L.core .tolerance := rfl
@[simp] theorem mesh_one (L : Layout k l R) : L.mesh .one = persistent L.core .one := rfl
@[simp] theorem mesh_degree (L : Layout k l R) : L.mesh .degree = persistent L.core .degree := rfl
@[simp] theorem mesh_grid (L : Layout k l R) : L.mesh .grid = persistent L.core .grid := rfl
@[simp] theorem mesh_directions (L : Layout k l R) : L.mesh .directions = persistent L.core .directions := rfl
@[simp] theorem mesh_eta (L : Layout k l R) : L.mesh .eta = persistent L.core .eta := rfl
@[simp] theorem mesh_alpha (L : Layout k l R) : L.mesh .alpha = persistent L.core .alpha := rfl

theorem Layout.other (L : Layout k l R) {r : R} (hCore : r ∉ Set.range L.core)
    (hMesh : r ∉ Set.range L.meshScratch) : r ∉ Set.range L.mesh := by
  rintro ⟨c, he⟩
  change L.join (meshSlot k l c) = r at he
  generalize meshSlot k l c = address at he
  rcases address with key | key
  · exact hCore ⟨key, he⟩
  · exact hMesh ⟨key, he⟩

theorem mesh_ne_core (L : Layout k l R) {r : Register k l}
    (h : r ∉ ([.slope, .rewardUpper, .tolerance, .one, .degree, .grid, .directions, .eta, .alpha] : List Persistent).map Register.persistent) :
    L.core r ∉ Set.range L.mesh := by
  rintro ⟨c, he⟩
  cases c
  all_goals first
    | exact L.separate _ _ he
    | apply h
      have eq := L.core.injective he
      rw [← eq]
      exact List.mem_map.mpr ⟨_, by decide, rfl⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix
