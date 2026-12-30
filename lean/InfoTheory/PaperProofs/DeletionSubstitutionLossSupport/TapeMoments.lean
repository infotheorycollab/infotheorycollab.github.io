import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.WordAddress
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

variable [NeZero R]

theorem fixed_phase (P : Cell m) (a : Phase m R) (x y : Fin n) {d : ℕ} (hd : x.val+d=y.val) :
    ∑ z : Address n m R → Oriented m, (arrayLaw (fun _ => orientedLaw P)).pmf z *
      (sign (tapeAt (a,z) x) * sign (tapeAt (a,z) y)) =
    phaseScore R P d ((x.val+a.val)%((m+1)*R)) := by
  let L := fun _ : Address n m R => orientedLaw P
  let f (i : Fin n) (z : Oriented m) := sign (read z (offset a i))
  by_cases h : addr a x = addr a y
  · change (∑ z, (arrayLaw L).pmf z * (f x (z (addr a x)) * f y (z (addr a y)))) = _
    rw [h,array_single L (addr a y) (fun v => f x v * f y v)]
    change (∑ z, (orientedLaw P).pmf z *
      (sign (read z (offset a x))*sign (read z (offset a y)))) = _
    rw [oriented_pair,phaseScore,within]
    have he := offset_eq a x y hd h
    have ht := (offset a y).isLt
    rw [he] at ht
    simp only [offset] at ht
    rw [dif_pos ht]
    exact congrArg (pair P (offset a x)) (Fin.ext he)
  rw [offset_off P a x y hd h]
  exact (array_pair L h (f x) (f y)).trans (by
    change (∑ z, (orientedLaw P).pmf z * sign (read z (offset a x)))*_ = 0
    rw [oriented_mean,zero_mul])

theorem tape_pair (P : Cell m) (x y : Fin n) {d : ℕ} (hd : x.val+d=y.val) :
    ∑ t, (tapeLaw n R P).pmf t * (sign (tapeAt t x) * sign (tapeAt t y)) = corr R P d := by
  rw [Fintype.sum_prod_type]
  simp only [tapeLaw,ProbDist.prod,mul_assoc (ProbDist.uniform.pmf _),← Finset.mul_sum,
    fixed_phase P _ x y hd]
  exact phase_shift P x.val d

def turn (t : Tape n m R) : Tape n m R :=
  (t.1,fun i => ((t.2 i).1,!(t.2 i).2))

theorem turn_involutive : Function.Involutive (turn (n := n) (m := m) (R := R)) := by
  intro t
  ext i <;> simp [turn]

theorem turn_prob (P : Cell m) (t : Tape n m R) :
    (tapeLaw n R P).pmf (turn t) = (tapeLaw n R P).pmf t := rfl

theorem turn_read (t : Tape n m R) (x : Fin n) : tapeAt (turn t) x = !(tapeAt t x) := by
  simp [tapeAt,turn,read]

end

run_cmd do
  for result in #[``fixed_phase, ``tape_pair, ``turn_involutive, ``turn_prob, ``turn_read] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
