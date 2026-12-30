import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.TypeLimits
import Mathlib.GroupTheory.Index

/-! The subgroup of permutations preserving a marginal has index equal
to the size of its type class. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace Cutoff
open InfoTheory.Bridge Finset
variable {A : Type} [Fintype A] {d n : ℕ}

def preserve (x : Fin d → A) : Subgroup (Equiv.Perm (Fin d)) where
  carrier := {σ | ∀ i, x (σ i) = x i}
  one_mem' := fun _ => rfl
  mul_mem' := fun {σ τ} h k i => (h (τ i)).trans (k i)
  inv_mem' := by
    intro σ h i
    change x (σ.symm i) = x i
    exact (h (σ.symm i)).symm.trans (by simp)

theorem empirical_iff_perm (hd : 0 < d) (x y : Fin d → A) :
    empiricalType hd y = empiricalType hd x ↔ ∃ σ : Equiv.Perm (Fin d), y = x ∘ σ := by
  classical
  have hn : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  constructor
  · intro h
    have hf (a : A) : Fintype.card {i // y i = a} = Fintype.card {i // x i = a} := by
      have hp := congrArg (fun P : ProbDist A => P.pmf a) h
      change (typeCount y a : ℝ) / d = (typeCount x a : ℝ) / d at hp
      rw [div_left_inj₀ hn] at hp
      have he : typeCount y a = typeCount x a := by exact_mod_cast hp
      simpa [Fintype.card_subtype,typeCount] using he
    let f (a : A) := Fintype.equivOfCardEq (hf a)
    exact ⟨Equiv.ofFiberEquiv f, funext fun i => (Equiv.ofFiberEquiv_map f i).symm⟩
  · rintro ⟨σ,rfl⟩
    letI : NeZero d := ⟨hd.ne'⟩
    rw [empirical_uniform,empirical_uniform]
    unfold ProbDist.map
    congr
    funext a
    exact Equiv.sum_comp σ (fun i => if x i = a then (1:ℝ) / Fintype.card (Fin d) else 0)

theorem preserve_index (hd : 0 < d) (x : Fin d → A) : (preserve x).index = classSize hd x := by
  classical
  let G := Equiv.Perm (Fin d)
  let T := typeClass hd (empiricalType hd x)
  let r (σ : Equiv.Perm (Fin d)) : ↥T :=
    ⟨x ∘ σ.symm,mem_filter.mpr ⟨mem_univ _,(empirical_iff_perm hd x _).mpr ⟨σ.symm,rfl⟩⟩⟩
  have hr (σ τ : Equiv.Perm (Fin d)) :
      (σ : Equiv.Perm (Fin d) ⧸ preserve x) = τ ↔ r σ = r τ := by
    rw [QuotientGroup.eq,Subtype.ext_iff]
    change (∀ i, x (σ.symm (τ i)) = x i) ↔ x ∘ σ.symm = x ∘ τ.symm
    exact ⟨fun h => funext fun i => by simpa using h (τ.symm i),
      fun h i => by simpa using congrFun h (τ i)⟩
  let f (q : Equiv.Perm (Fin d) ⧸ preserve x) := r q.out
  have he (σ : Equiv.Perm (Fin d)) : f σ = r σ := (hr _ _).mp (Quotient.out_eq _)
  have hb : Function.Bijective f := by
    constructor
    · intro u v
      obtain ⟨σ,rfl⟩ := QuotientGroup.mk_surjective u
      obtain ⟨τ,rfl⟩ := QuotientGroup.mk_surjective v
      rw [he,he,hr]
      exact id
    · rintro ⟨y,hy⟩
      obtain ⟨σ,rfl⟩ := (empirical_iff_perm hd x y).mp (mem_filter.mp hy).2
      exact ⟨σ.symm,(he σ.symm).trans (Subtype.ext rfl)⟩
  rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (Equiv.ofBijective f hb)).trans (Fintype.card_coe _)

end Cutoff

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.empirical_iff_perm,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.preserve_index] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
