import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellSpread

/-! The only nonzero spread moments come from sets in a single
residue class. The realizing offset is unique for every nonempty set. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {T n : ℕ} {s : Finset (Fin T)}

def SameResidue (L : ℕ) (s : Finset (Fin T)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i.val ≡ j.val [MOD L]

lemma start_phase_unique (hs : s.Nonempty) (θ φ : Fin (n+1))
    (ht : ∀ i ∈ s, (θ.val+i.val)%(n+1) = 0)
    (hp : ∀ i ∈ s, (φ.val+i.val)%(n+1) = 0) : θ = φ := by
  obtain ⟨i,hi⟩ := hs
  have he : θ.val ≡ φ.val [MOD n+1] :=
    Nat.ModEq.add_right_cancel' i.val ((ht i hi).trans (hp i hi).symm)
  apply Fin.ext
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt θ.isLt,Nat.mod_eq_of_lt φ.isLt] using he

lemma start_phase_exists (hs : s.Nonempty) :
    (∃ θ : Fin (n+1), ∀ i ∈ s, (θ.val+i.val)%(n+1) = 0) ↔ SameResidue (n+1) s := by
  constructor
  · rintro ⟨θ,hθ⟩ i hi j hj
    exact Nat.ModEq.add_left_cancel' θ.val ((hθ i hi).trans (hθ j hj).symm)
  intro h
  obtain ⟨i,hi⟩ := hs
  let a := (n+1 - i.val%(n+1))%(n+1)
  refine ⟨⟨a,Nat.mod_lt _ (Nat.succ_pos n)⟩,?_⟩
  intro j hj
  have hji := (h j hj i hi).add_left a
  change (a+j.val)%(n+1) = 0
  apply Eq.trans (show (a+j.val)%(n+1) = (a+i.val)%(n+1) from hji)
  unfold a
  have hi' : i.val%(n+1) ≤ n+1 := (Nat.mod_lt i.val (Nat.succ_pos n)).le
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.sub_add_cancel hi', Nat.mod_self]

open scoped Classical in
theorem spread_moment (hs : s.Nonempty) (hp : Spread (n+1) s) :
    cellMoment n s =
      if SameResidue (n+1) s then ((n:ℝ)+1)⁻¹ * (1/2:ℝ)^s.card else 0 := by
  unfold cellMoment
  rw [av_cellLaw]
  by_cases h : SameResidue (n+1) s
  · obtain ⟨θ,hθ⟩ := (start_phase_exists hs).mpr h
    rw [ite_eq_left h, sum_eq_single θ]
    · rw [spread_conditional θ s hp,ite_eq_left hθ,Fintype.card_fin,Nat.cast_succ]
    · intro φ _ hne
      have hn := fun hf => hne (start_phase_unique hs φ θ hf hθ)
      rw [spread_conditional φ s hp,ite_eq_right hn,mul_zero]
    · simp
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro θ _
  have hn := fun hθ => h ((start_phase_exists hs).mp ⟨θ,hθ⟩)
  rw [spread_conditional θ s hp,ite_eq_right hn,mul_zero]

end
run_cmd do
  for result in #[``start_phase_unique, ``start_phase_exists, ``spread_moment] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
