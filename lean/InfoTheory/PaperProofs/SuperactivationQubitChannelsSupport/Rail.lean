import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Simulation
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Damping
import Mathlib.Tactic.Push
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {m : ℕ}

lemma rail_column (b e : Word m) (j : Fin m) :
    (damping.power m).V (b,e) (rail j) =
      (if b = rail j ∧ e = 0 then halfAmp else 0) +
      (if e = rail j ∧ b = 0 then halfAmp else 0) := by
  by_cases h : ∀ i, i ≠ j → b i = 0 ∧ e i = 0
  · have hb : b = rail j ↔ b j = 1 := by
      constructor
      · rintro rfl; simp [rail]
      intro hx
      funext i
      by_cases hi : i = j
      · simp [hi,rail,hx]
      simp [rail, hi, (h _ hi).1]
    have he : e = rail j ↔ e j = 1 := by
      constructor
      · rintro rfl; simp [rail]
      intro hx
      funext i
      by_cases hi : i = j
      · simp [hi,rail,hx]
      simp [rail,hi,(h _ hi).2]
    have hz : b = 0 ↔ b j = 0 := by
      constructor
      · rintro rfl; rfl
      intro hx
      funext i
      by_cases hi : i = j
      · simpa [hi] using hx
      exact (h _ hi).1
    have hw : e = 0 ↔ e j = 0 := by
      constructor
      · rintro rfl; rfl
      intro hx
      funext i
      by_cases hi : i = j
      · simpa [hi] using hx
      exact (h _ hi).2
    simp only [Chan.power, Matrix.of_apply,hb,he,hz,hw]
    rw [Finset.prod_eq_single j]
    · simp only [rail,ite_true,damping,Matrix.of_apply,halfEntry]
      generalize b j = x
      generalize e j = y
      fin_cases x <;> fin_cases y <;> simp
    · intro i _ hi
      simp [damping,halfEntry,rail,hi,h i hi]
    simp
  push Not at h
  obtain ⟨i,hi,k⟩ := h
  have hn : ¬ (b = rail j ∧ e = 0) := by
    rintro ⟨rfl,rfl⟩
    exact k (by simp [rail,hi]) rfl
  have hp : ¬ (e = rail j ∧ b = 0) := by
    rintro ⟨rfl,rfl⟩
    exact k rfl (by simp [rail,hi])
  simp only [Chan.power, Matrix.of_apply,ite_eq_right hn,ite_eq_right hp,zero_add]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have hx : ¬ (b i = 0 ∧ e i = 0) := fun z => k z.1 z.2
  simp [damping,halfEntry,rail,hi,hx]

theorem dualRail (m : ℕ) :
    Simulation (erase (Fin m)) (damping.power m) (basisMap rail)
      (basisMap railOpt) (basisMap railOpt) := by
  refine ⟨basisMap_iso (rail_inj m),basisMap_iso (railOpt_inj m),
    basisMap_iso (railOpt_inj m),?_⟩
  ext ⟨b,e⟩ j
  rw [basisMap_right,rail_column,Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Fintype.sum_option, kronecker_apply, erase,Matrix.of_apply,
    eraseEntry, basisMap,railOpt]
  simp [mul_ite]
  rw [add_comm]
  congr 1
  · by_cases hb : b = 0 <;> by_cases he : e = rail j <;> simp [hb,he,eq_comm]
  · by_cases hb : b = rail j <;> by_cases he : e = 0 <;> simp [hb,he,eq_comm]


open Lean in
run_cmd do
  for n in #[``rail_column, ``dualRail] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
