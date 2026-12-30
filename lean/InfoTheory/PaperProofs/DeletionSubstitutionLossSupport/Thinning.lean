import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Extract

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open InfoTheory InfoTheory.Bridge

variable {ρ q r : ℝ} {m n : ℕ}
variable (hr : ρ ∈ Interior) (hq : q ∈ Interior) (hs : r ∈ Interior)
    (hp : r/q ∈ Interior)

theorem thinning (x : Word n) (g : List Bool → ℝ) :
    observe hr hs x g = ∑ u, (masks hp n).pmf u * observe hr hq (extract u x) g := by
  induction n generalizing g with
  | zero =>
    have h0 (u : Word 0) : observe hr hq (extract u x) g = g [] := by
      have hx : List.ofFn (extract u x) = List.ofFn x := by
        rw [ofFn_extract]; simp [survivors]
      exact (observe_ext hr hq hx g).trans (observe_empty hr hq x g)
    simp_rw [h0, ← Finset.sum_mul, ProbDist.sum_one, one_mul, observe_empty]
  | succ n ih =>
    obtain ⟨⟨y,z⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) n 1).surjective x
    obtain ⟨b,rfl⟩ : ∃ b, bit b = z := ⟨z 0, by funext i; rw [Subsingleton.elim i 0]; rfl⟩
    change observe hr hs (Fin.append y (bit b)) g = _
    rw [observe_append, ih, mask_expectation]
    apply Finset.sum_congr rfl
    intro u _
    have h0 : List.ofFn (extract (Fin.append u (bit false)) (Fin.append y (bit b))) =
        List.ofFn (extract u y) := by
      rw [ofFn_extract,ofFn_extract,survivors_append,
        show survivors (bit b) (bit false) = [] by rfl, List.append_nil]
    have h1 : List.ofFn (extract (Fin.append u (bit true)) (Fin.append y (bit b))) =
        List.ofFn (Fin.append (extract u y) (bit b)) := by
      rw [ofFn_extract, ofFn_append, ofFn_extract, survivors_append]
      rfl
    rw [show Fin.appendEquiv n 1 (y,bit b) = Fin.append y (bit b) by rfl]
    rw [observe_ext hr hq h0, observe_ext hr hq h1, observe_append]
    congr 1
    unfold observe
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have hh := observe_mix hr hq hs b (fun v => g (unpack a ++ v))
    unfold observe at hh
    simp only [List.append_nil] at hh
    dsimp only
    rw [hh]
    ring

run_cmd do
  let axs ← Lean.collectAxioms ``thinning
  let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "thinning depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
