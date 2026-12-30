import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileSimplexGrid
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileGridBins
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalMacEvaluation

/-! Rational evaluation of the finite profile sums. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]

/-- The exact rational mass function associated with integer simplex counts. -/
def SimplexCounts.rationalMass {X : Type*} [Fintype X] {k : ℕ}
    (c : SimplexCounts X k) (x : X) : ℚ :=
  ((c.val x).val : ℚ) / k

@[simp] theorem SimplexCounts.rationalMass_cast {X : Type*} [Fintype X] {k : ℕ}
    (c : SimplexCounts X k) (hk : 0 < k) (x : X) :
    (c.rationalMass x : ℝ) = (c.toProbDist hk).pmf x := by
  simp [SimplexCounts.rationalMass, SimplexCounts.toProbDist]

private lemma rationalSum_error {ι : Type*} (s : Finset ι) (f : ι → ℚ) (g : ι → ℝ) {ε : ℝ}
    (h : ∀ i ∈ s, |(f i : ℝ) - g i| ≤ ε) :
    |((∑ i ∈ s, f i : ℚ) : ℝ) - ∑ i ∈ s, g i| ≤ (s.card : ℝ) * ε := by
  rw [Rat.cast_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa [nsmul_eq_mul] using Finset.sum_le_sum h)

/-- Rational evaluation of the grid objective at one aligned integer delay. -/
def rationalProfileGridDelay (n : ℕ) (S : SubsetId) (w : (X₁ × X₂) → Y → ℚ)
    {m k : ℕ} (hm : 0 < m) (p : Fin m → SimplexCounts X₁ k) (q : Fin m → SimplexCounts X₂ k)
    (s : ℤ) : ℚ :=
  (1 / (m : ℚ)) * ∑ j,
    rationalMacFApprox n S (p j).rationalMass (q (profileGridShift hm j s)).rationalMass w

theorem rationalProfileGridDelay_error (W : MACChannel X₁ X₂ Y) {w : (X₁ × X₂) → Y → ℚ}
    (hw : ∀ xy y, (w xy y : ℝ) = W.trans xy y) (S : SubsetId)
    {m k n : ℕ} (hm : 0 < m) (hk : 0 < k) (hn : 0 < n)
    (p : Fin m → SimplexCounts X₁ k) (q : Fin m → SimplexCounts X₂ k) (s : ℤ) :
    |(rationalProfileGridDelay n S w hm p q s : ℝ) -
        profileGridDelay hm W S (fun j => (p j).toProbDist hk) (fun j => (q j).toProbDist hk) s| ≤
      4 * (1 / (n : ℝ)) := by
  let f := fun j : Fin m => rationalMacFApprox n S (p j).rationalMass
    (q (profileGridShift hm j s)).rationalMass w
  let g := fun j : Fin m => macF_S W S ((p j).toProbDist hk)
    ((q (profileGridShift hm j s)).toProbDist hk)
  have herr : ∀ j ∈ (Finset.univ : Finset (Fin m)), |(f j : ℝ) - g j| ≤ 4 * (1 / (n : ℝ)) :=
    fun j _ => rationalMacFApprox_error W _ _ (SimplexCounts.rationalMass_cast (p j) hk)
      (SimplexCounts.rationalMass_cast (q (profileGridShift hm j s)) hk) hw S hn
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  unfold rationalProfileGridDelay profileGridDelay
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (m : ℝ))]
  calc
    _ ≤ (1 / (m : ℝ)) * ((Finset.univ : Finset (Fin m)).card * (4 * (1 / (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left (rationalSum_error _ f g herr) (by positivity)
    _ = _ := by simp only [Finset.card_univ, Fintype.card_fin]; field_simp

/-- Rational evaluation of the normalized trapezoidal sum within one upper bin. -/
def rationalProfileGridBin (n : ℕ) (S : SubsetId) (w : (X₁ × X₂) → Y → ℚ)
    {t k : ℕ} (ht : 0 < t) (p : Fin (t * t) → SimplexCounts X₁ k)
    (q : Fin (t * t) → SimplexCounts X₂ k) (j : ℤ) : ℚ :=
  let hm := Nat.mul_pos ht ht
  (1 / (2 * (t : ℚ))) * ∑ s ∈ Finset.Ico (j * (t : ℤ)) ((j + 1) * (t : ℤ)),
    (rationalProfileGridDelay n S w hm p q s + rationalProfileGridDelay n S w hm p q (s + 1))

theorem rationalProfileGridBin_error (W : MACChannel X₁ X₂ Y) {w : (X₁ × X₂) → Y → ℚ}
    (hw : ∀ xy y, (w xy y : ℝ) = W.trans xy y) (S : SubsetId)
    {t k n : ℕ} (ht : 0 < t) (hk : 0 < k) (hn : 0 < n)
    (p : Fin (t * t) → SimplexCounts X₁ k) (q : Fin (t * t) → SimplexCounts X₂ k) (j : ℤ) :
    |(rationalProfileGridBin n S w ht p q j : ℝ) -
        profileGridBin ht W S (fun i => (p i).toProbDist hk) (fun i => (q i).toProbDist hk) j| ≤
      4 * (1 / (n : ℝ)) := by
  let hm := Nat.mul_pos ht ht
  let f := rationalProfileGridDelay n S w hm p q
  let g := profileGridDelay hm W S (fun i => (p i).toProbDist hk) (fun i => (q i).toProbDist hk)
  let e : ℝ := 4 * (1 / (n : ℝ))
  let I := Finset.Ico (j * (t : ℤ)) ((j + 1) * (t : ℤ))
  have hbound (s : ℤ) : |(f s : ℝ) - g s| ≤ e := rationalProfileGridDelay_error W hw S hm hk hn p q s
  have herr : ∀ s ∈ I, |((f s + f (s + 1) : ℚ) : ℝ) - (g s + g (s + 1))| ≤ 2 * e := by
    intro s _
    rw [Rat.cast_add, show (f s : ℝ) + f (s + 1) - (g s + g (s + 1)) =
      ((f s : ℝ) - g s) + ((f (s + 1) : ℝ) - g (s + 1)) by ring]
    exact (abs_add_le _ _).trans (by linarith [hbound s, hbound (s + 1)])
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  unfold rationalProfileGridBin profileGridBin
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * (t : ℝ)))]
  calc
    _ ≤ (1 / (2 * (t : ℝ))) * (I.card * (2 * e)) :=
      mul_le_mul_of_nonneg_left (rationalSum_error _ _ _ herr) (by positivity)
    _ = e := by
      rw [show I.card = t from profileGridBin_card j t]
      field_simp

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.SimplexCounts.rationalMass_cast,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.rationalProfileGridDelay_error,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.rationalProfileGridBin_error] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
