import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Ranks
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Penalty

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {n m : ℕ} {q : ℝ} (hq : q ∈ Interior)

abbrev one := InfoTheory.PaperProofs.DeletionSubstitutionLoss.bit

def joinSite (u : Word n) (b : Bool) (v : Word m) :=
  Fin.append (Fin.append u (one b)) v

def center (n m : ℕ) : Fin (n+1+m) := ⟨n,by omega⟩

theorem at_center (u : Word n) (b : Bool) (v : Word m) :
    joinSite u b v (center n m) = b := by
  have h := Fin.append_left (Fin.append u (one b)) v (Fin.natAdd n (0 : Fin 1))
  rw [Fin.append_right] at h
  exact h

theorem rank_center (u : Word n) (b : Bool) (v : Word m) :
    rank (joinSite u b v) (center n m).val = count u := by
  unfold joinSite center
  rw [rank_left _ v (by simp),rank_left _ (one b) (by simp),rank_end]

theorem site_expectation (g : Word (n+1+m) → ℝ) :
    ∑ w, (masks hq (n+1+m)).pmf w * g w =
      ∑ u, (masks hq n).pmf u * ∑ v, (masks hq m).pmf v *
        ((1-q)*g (joinSite u false v) + q*g (joinSite u true v)) := by
  rw [word_sum]
  simp only [append_masks,mul_assoc,← Finset.mul_sum]
  rw [mask_expectation]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  simp only [joinSite,one,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro v _ <;> ring

theorem survivors_site (x u : Word n) (b a : Bool) (z v : Word m) :
    survivors (joinSite x b z) (joinSite u a v) =
      survivors x u ++ (if a then b :: survivors z v else survivors z v) := by
  unfold joinSite
  rw [survivors_append,survivors_append,List.append_assoc]
  cases a <;> rfl

run_cmd do
  for result in #[``at_center, ``rank_center, ``site_expectation, ``survivors_site] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
