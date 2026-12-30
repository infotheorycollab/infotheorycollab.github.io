import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceProb
import Mathlib.Data.List.OfFn

/-! Sum over the variable-length sigma type used by deletionChannelMI. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

abbrev Out (n : ℕ) := Σ k : Fin (n+1), Fin k.val → Bool
variable {n : ℕ} {d : ℝ}

def wordOf (y : Out n) := List.ofFn y.2

theorem wordOf_inj : Function.Injective (wordOf (n := n)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have he : i = j := Fin.ext (by simpa [wordOf] using congrArg List.length h)
  subst j
  simp only [wordOf,List.ofFn_inj] at h
  rw [h]

theorem traces_sum {ι : Type*} [Fintype ι] (x : List Bool) (f : ι → List Bool → ℝ) :
    traces d x (fun y => ∑ i, f i y) = ∑ i, traces d x (f i) := by
  induction x generalizing f with
  | nil => simp [traces]
  | cons a x ih =>
    simp only [traces,ih f,ih (fun i y => f i (a::y)),sum_add_distrib,mul_sum]

theorem trace_eq_sum (hd : 0 ≤ d) (hu : d ≤ 1) (x : List Bool) (hn : x.length ≤ n)
    (f : List Bool → ℝ) :
    traces d x f = ∑ y : Out n, deletionProb d x (wordOf y) * f (wordOf y) := by
  let g (y : Out n) (z : List Bool) := if z = wordOf y then f (wordOf y) else 0
  have he (z : List Bool) (hz : 0 < subseqCount x z) : (∑ y, g y z) = f z := by
    have ht : z.length ≤ n := by
      by_contra! h
      rw [longer_zero (hn.trans_lt h)] at hz
      omega
    let y : Out n := ⟨⟨z.length, Nat.lt_succ_of_le ht⟩,z.get⟩
    have hy : wordOf y = z := List.ofFn_get _
    rw [sum_eq_single_of_mem y (mem_univ _)]
    · simp [g,hy]
    · intro w _ hw
      exact ite_eq_right fun he => hw (wordOf_inj (he.symm.trans hy.symm))
  have hh : traces d x f = traces d x (fun z => ∑ y, g y z) :=
    le_antisymm (traces_mono hd hu x fun z hz => (he z hz).ge)
      (traces_mono hd hu x fun z hz => (he z hz).le)
  rw [hh,traces_sum]
  exact sum_congr rfl (fun y _ => traces_at _ _ _)

open Lean in
run_cmd do
  for nm in #[``wordOf_inj,``traces_sum,``trace_eq_sum] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
