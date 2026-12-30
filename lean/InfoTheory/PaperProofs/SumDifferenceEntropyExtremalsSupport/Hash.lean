import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

abbrev Seed (ι : Type) (q : ℕ) := (ι → ZMod q) × ZMod q

def linearHash (x : ι → ℤ) : (ι → ZMod q) →+ ZMod q where
  toFun a := ∑ i, a i * (x i : ZMod q)
  map_zero' := by simp
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]

def test (x : ι → ℤ) : Seed ι q →+ ZMod q where
  toFun a := linearHash x a.1 - a.2
  map_zero' := by simp
  map_add' a b := by simp [map_add]; abel

theorem test_surj (x : ι → ℤ) : Function.Surjective (test (q := q) x) := by
  intro b
  exact ⟨(0,-b),by simp [test]⟩

def spikeAt (i : ι) (a : ZMod q) : ι → ZMod q := fun j => if i = j then a else 0

theorem apply_spike (x : ι → ℤ) (i : ι) (a : ZMod q) :
    linearHash x (spikeAt i a) = a * x i := by
  simp [linearHash,spikeAt,ite_mul]

theorem cast_ne {a : ℤ} (ha : a ≠ 0) (h : |a| < (q:ℤ)) : (a : ZMod q) ≠ 0 := by
  intro e
  have hd := (CharP.intCast_eq_zero_iff (ZMod q) q a).mp e
  rw [← Int.natCast_natAbs] at h
  exact ha (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))

theorem pair_surj (x y : ι → ℤ) (i : ι) (hi : (y i : ZMod q) - x i ≠ 0) :
    Function.Surjective ((test (q := q) x).prod (test y)) := by
  rintro ⟨u,v⟩
  let a := spikeAt i ((v-u)/((y i : ZMod q) - (x i : ZMod q)))
  refine ⟨(a,linearHash x a - u),?_⟩
  change (linearHash x a - (linearHash x a - u),linearHash y a - (linearHash x a - u)) = _
  rw [sub_sub_cancel]
  congr 1
  unfold a
  rw [apply_spike,apply_spike]
  field_simp
  ring

open Lean in
run_cmd do
  for n in #[``linearHash, ``test, ``test_surj, ``spikeAt, ``apply_spike, ``cast_ne, ``pair_surj] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
