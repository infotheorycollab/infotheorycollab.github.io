import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Grid
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Flips
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Channel
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open Real InfoTheory
open Quadratic (sign)
variable {m b : ℕ}

/-- All tests of the prefix and suffix agree, including all point indicators. -/
def stationary (p : Word (m+1) → ℝ) :=
  ∀ g : Word m → ℝ,
    ∑ x, p x * g (fun i => x i.castSucc) = ∑ x, p x * g (fun i => x i.succ)

def laws (m : ℕ) : Set (Word (m+1) → ℝ) :=
  Set.Icc 0 1 ∩ ({p | ∑ x, p x = 1} ∩ {p | stationary p})

abbrev Cell (m : ℕ) := ↥(laws m)
abbrev Space (b m : ℕ) := Fin b → Cell m

theorem laws_compact (m : ℕ) : IsCompact (laws m) := by
  apply isCompact_Icc.inter_right
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) continuous_const
  unfold stationary
  rw [Set.setOf_forall]
  exact isClosed_iInter fun g => isClosed_eq (by fun_prop) (by fun_prop)

instance compactCell : CompactSpace (Cell m) := isCompact_iff_compactSpace.mp (laws_compact m)

def fixedLaw (m : ℕ) : Cell m :=
  ⟨fun x => if x = fun _ => false then 1 else 0, by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro x; simp only [Pi.zero_apply]; split <;> norm_num
    · intro x; simp only [Pi.one_apply]; split <;> norm_num
    · simp
    intro g
    simp⟩

instance inhabitedCell : Inhabited (Cell m) := ⟨fixedLaw m⟩

def prob (P : Cell m) : ProbDist (Word (m+1)) where
  pmf := P.val
  nonneg := P.property.1.1
  sum_one := P.property.2.1

noncomputable def pair (P : Cell m) (i j : Fin (m+1)) :=
  ∑ x, P.val x * (sign (x i) * sign (x j))

theorem pair_continuous (i j : Fin (m+1)) : Continuous (fun P : Cell m => pair P i j) := by
  unfold pair
  exact continuous_finsetSum _ fun x _ =>
    ((continuous_apply x).comp continuous_subtype_val).mul continuous_const

theorem pair_shift (P : Cell m) (i j : Fin m) :
    pair P i.castSucc j.castSucc = pair P i.succ j.succ :=
  P.property.2.2 (fun x => sign (x i) * sign (x j))

theorem pair_lag (P : Cell m) (i j : ℕ) (h : i+j < m+1) :
    pair P ⟨i,by omega⟩ ⟨i+j,h⟩ = pair P 0 ⟨j,by omega⟩ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show (⟨i+1,by omega⟩ : Fin (m+1)) = (⟨i,by omega⟩ : Fin m).succ by rfl,
      show (⟨i+1+j,h⟩ : Fin (m+1)) = (⟨i+j,by omega⟩ : Fin m).succ by ext; simp; omega,
      ← pair_shift]
    exact ih (by omega)

theorem pair_bound (P : Cell m) (i j : Fin (m+1)) : |pair P i j| ≤ 1 := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have h (x : Word (m+1)) : |P.val x * (sign (x i) * sign (x j))| = P.val x := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ P.val x from (prob P).nonneg x)]
    cases hi : x i <;> cases hj : x j <;> simp [sign]
  simp only [h]
  exact (prob P).sum_one.le

theorem pair_self (P : Cell m) (i : Fin (m+1)) : pair P i i = 1 := by
  have h (x : Bool) : sign x * sign x = 1 := by cases x <;> simp [sign]
  simp only [pair,h,mul_one]
  exact (prob P).sum_one

run_cmd do
  for result in #[``laws_compact, ``pair_continuous, ``pair_shift, ``pair_lag, ``pair_bound, ``pair_self] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
