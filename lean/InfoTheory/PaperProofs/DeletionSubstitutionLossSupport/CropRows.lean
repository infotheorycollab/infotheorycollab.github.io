import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Segments
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FairOutputs
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Stairs
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
variable {n a m : ℕ} {ρ : ℝ}

def parse (m : ℕ) (l : List Bool) : Word m := fun i => digit l i.val

theorem parse_ofFn (x : Word n) : parse n (List.ofFn x) = x := by
  funext i
  simp [parse,digit_ofFn,bit]

theorem parse_segment (x : Word n) :
    parse m (((List.ofFn x).drop a).take m) = segment a m x := by
  funext i
  simp [parse,digit,i.isLt,segment,bit]
  split <;> rfl

theorem segment_full {r : ℕ} (x : Word a) (y : Word m) (z : Word r) :
    segment a m (Fin.append x (Fin.append y z)) = y := by
  rw [← parse_segment,ofFn_append,ofFn_append]
  simpa using parse_ofFn y

theorem segment_uniform (ha : m = 0 ∨ a+m ≤ n) (g : Word m → ℝ) :
    ∑ y : Word n, ProbDist.uniform.pmf y * g (segment a m y) =
      ∑ y : Word m, ProbDist.uniform.pmf y * g y := by
  rcases ha with h|h
  · subst m
    have he (w : Word 0) : g w = g (fun _ => false) :=
      congrArg g (Subsingleton.elim _ _)
    simp only [he,← Finset.sum_mul,ProbDist.sum_one]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc,word_sum]
  simp_rw [word_sum (m := m) (n := r)]
  simp only [fair_append,segment_full,mul_assoc,← Finset.sum_mul,← Finset.mul_sum,
    ProbDist.sum_one,one_mul]

theorem segment_row (hr : ρ ∈ Interior) (ha : m = 0 ∨ a+m ≤ n) (x : Word n) (g : Word m → ℝ) :
    ∑ y, (row hr x).pmf y * g (segment a m y) =
      ∑ y, (row hr (segment a m x)).pmf y * g y := by
  rcases ha with h|h
  · subst m
    have he (w : Word 0) : g w = g (fun _ => false) :=
      congrArg g (Subsingleton.elim _ _)
    simp only [he,← Finset.sum_mul,ProbDist.sum_one]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  revert x
  rw [Nat.add_assoc]
  intro x
  obtain ⟨⟨v,w⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) a (m+r)).surjective x
  obtain ⟨⟨y,z⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) m r).surjective w
  let f (l : List Bool) := g (parse m ((l.drop a).take m))
  have he := flipped_append hr v (Fin.append y z) f
  simp_rw [flipped_append hr y z] at he
  change (∑ w, (row hr (Fin.append v (Fin.append y z))).pmf w * g (segment a m w)) =
    ∑ w, (row hr (segment a m (Fin.append v (Fin.append y z)))).pmf w * g w
  rw [segment_full]
  simp only [flipped,f,parse_segment] at he
  simpa only [← ofFn_append,parse_segment,segment_full,← Finset.sum_mul,ProbDist.sum_one,one_mul]
    using he

run_cmd do
  for result in #[``parse_ofFn, ``parse_segment, ``segment_full, ``segment_uniform, ``segment_row] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
