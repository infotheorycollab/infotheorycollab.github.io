import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationSwappingProcess
import Mathlib.GroupTheory.Perm.Fin

/-! Uniform initial permutations from successively bounded label choices. -/

noncomputable section

open scoped Classical ENNReal

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Draw one label from `n` choices, one from `n-1` choices, down to one. -/
def PermutationDraws : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin (n + 1) × PermutationDraws n

instance permutationDrawsFintype (n : ℕ) : Fintype (PermutationDraws n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Fin (n + 1) × PermutationDraws n))

instance permutationDrawsNonempty (n : ℕ) : Nonempty (PermutationDraws n) := by
  induction n with
  | zero => exact ⟨()⟩
  | succ n ih =>
    obtain ⟨x⟩ := ih
    exact ⟨(0, x)⟩

/-- Apply the swaps specified by the successive label choices. The
decomposition of finite permutations makes the correspondence bijective. -/
def permutationFromDraws : (n : ℕ) → PermutationDraws n ≃ Equiv.Perm (Fin n)
  | 0 =>
    { toFun := fun _ => Equiv.refl _
      invFun := fun _ => ()
      left_inv := fun x => by cases x; rfl
      right_inv := fun _ => Subsingleton.elim _ _ }
  | n + 1 => (Equiv.prodCongr (Equiv.refl _) (permutationFromDraws n)).trans Equiv.Perm.decomposeFin.symm

private theorem uniformFiniteSample_univ_map {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (e : X ≃ Y) :
    (uniformFiniteSample Finset.univ Finset.univ_nonempty).map e =
      uniformFiniteSample Finset.univ Finset.univ_nonempty := by
  apply PMF.ext
  intro y
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp [uniformFiniteSample, Fintype.card_congr e]
  · intro x hx
    apply ite_eq_right
    intro he
    apply hx
    apply e.injective
    simpa only [e.apply_symm_apply] using he.symm

/-- The initialized tuple in the swapping law is the pushforward of the
finite uniform sample of the independent label choices in each coordinate. -/
theorem permutationSwapLaw_zero_from_draws {n k : ℕ} {ι : Type*} (P : ι → Finset (Fin k × Fin n × Fin n))
    (select : (Fin k → Equiv.Perm (Fin n)) → Option ι) :
    (uniformFiniteSample Finset.univ Finset.univ_nonempty).map
        (Equiv.piCongrRight (fun _i : Fin k => permutationFromDraws n)) = permutationSwapLaw P select 0 := by
  exact uniformFiniteSample_univ_map (Equiv.piCongrRight (fun _i : Fin k => permutationFromDraws n))

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
