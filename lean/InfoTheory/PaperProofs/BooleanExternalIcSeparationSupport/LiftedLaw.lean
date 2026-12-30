import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Likelihood
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.PlantedLaw

/-! The planted input law of the lift and the lifted total Boolean function. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

open InfoTheory

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A table with one gadget symbol per candidate answer. -/
abbrev Table (n ι : Type*) := n → GadgetInput ι

theorem sum_tables (g : (n → Cell ι) → ℝ) :
    (∑ U : Table n ι, ∑ W : Table n ι, g (fun i => (U i, W i))) = ∑ w, g w := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow n _ _).symm _ _ fun p => rfl

theorem sum_inputs {T : Type*} [Fintype T] (g : (X × T) × (Y × T) → ℝ) :
    (∑ p, g p) = ∑ xy : X × Y, ∑ U, ∑ W, g ((xy.1, U), (xy.2, W)) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Finset.sum_comm

/-- The planted input law `μ_{η,V,q}`: draw `(x,y) ~ η` and a uniform bit `z`, then independent
cells, uniform on `{g = z}` at valid coordinates and uniform elsewhere. -/
def plantedLaw (η : ProbDist (X × Y)) (V : X → Y → Finset n) :
    ProbDist ((X × Table n ι) × (Y × Table n ι)) where
  pmf p := η.pmf (p.1.1, p.2.1) * ∑ z : ZMod 2,
    1 / 2 * (plantedTable (V p.1.1 p.2.1) z).pmf (fun i => (p.1.2 i, p.2.2 i))
  nonneg p := mul_nonneg (η.nonneg _) (Finset.sum_nonneg fun z _ =>
    mul_nonneg (by norm_num) ((plantedTable _ z).nonneg _))
  sum_one := by
    rw [sum_inputs]
    have h (xy : X × Y) : (∑ U : Table n ι, ∑ W : Table n ι, η.pmf (xy.1, xy.2) *
        ∑ z : ZMod 2, 1 / 2 * (plantedTable (V xy.1 xy.2) z).pmf (fun i => (U i, W i))) =
        η.pmf xy := by
      simp only [sum_binary_field, ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [sum_tables (plantedTable (V xy.1 xy.2) 0).pmf,
        sum_tables (plantedTable (V xy.1 xy.2) 1).pmf, ProbDist.sum_one, ProbDist.sum_one]
      norm_num
    simp only [h, η.sum_one]

theorem nullMean_eq_sum (φ : Table n ι → Table n ι → ℝ) :
    nullMean φ = ∑ U, ∑ W, (∏ _i : n, (1 : ℝ) / (Fintype.card (Cell ι) : ℝ)) * φ U W := by
  have hc : (∏ _i : n, (1 : ℝ) / (Fintype.card (Cell ι) : ℝ)) =
      ((Fintype.card (Table n ι) : ℝ) * (Fintype.card (Table n ι) : ℝ))⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, one_div, inv_pow, Fintype.card_prod,
      Fintype.card_fun]
    push_cast
    rw [mul_pow]
  rw [hc]
  simp only [nullMean, mean, ← Finset.mul_sum, ← Finset.sum_div]
  rw [div_div, div_eq_inv_mul]

/-- Expectations under the planted law as reweighted null expectations. -/
theorem plantedLaw_sum (η : ProbDist (X × Y)) (V : X → Y → Finset n)
    (φ : (X × Table n ι) × (Y × Table n ι) → ℝ) :
    (∑ p, (plantedLaw η V).pmf p * φ p) =
      ∑ xy : X × Y, η.pmf xy * ∑ z : ZMod 2, 1 / 2 *
        nullMean (fun U W => plantedLikelihood (V xy.1 xy.2) U W z *
          φ ((xy.1, U), (xy.2, W))) := by
  rw [sum_inputs]
  refine Finset.sum_congr rfl fun xy _ => ?_
  simp only [plantedLaw, nullMean_eq_sum, plantedTable_pmf_eq_null_mul, sum_binary_field]
  rw [mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun W _ => ?_
  ring

/-- The lifted total Boolean function: the gadget bit at the least valid index. -/
def liftedFunction [LinearOrder n] (V : X → Y → Finset n) (hV : ∀ x y, (V x y).Nonempty)
    (p : (X × Table n ι) × (Y × Table n ι)) : Bool :=
  decide (gadgetBit (p.1.2 ((V p.1.1 p.2.1).min' (hV p.1.1 p.2.1)))
    (p.2.2 ((V p.1.1 p.2.1).min' (hV p.1.1 p.2.1))) = 1)

/-- Every valid coordinate carries the planted bit wherever the likelihood is nonzero. -/
theorem gadgetBit_of_likelihood_ne_zero {V : Finset n} {U W : Table n ι} {z : ZMod 2}
    (h : plantedLikelihood V U W z ≠ 0) {i : n} (hi : i ∈ V) : gadgetBit (U i) (W i) = z := by
  by_contra hne
  apply h
  rw [plantedLikelihood_factor]
  exact Finset.prod_eq_zero hi (by simp [hne])

theorem liftedFunction_of_likelihood_ne_zero [LinearOrder n] (V : X → Y → Finset n)
    (hV : ∀ x y, (V x y).Nonempty) (x : X) (y : Y) {U W : Table n ι} {z : ZMod 2}
    (h : plantedLikelihood (V x y) U W z ≠ 0) :
    liftedFunction V hV ((x, U), (y, W)) = decide (z = 1) := by
  unfold liftedFunction
  rw [gadgetBit_of_likelihood_ne_zero h (Finset.min'_mem _ _)]

theorem plantedLikelihood_nonneg (V : Finset n) (U W : Table n ι) (z : ZMod 2) :
    0 ≤ plantedLikelihood V U W z := by
  rw [plantedLikelihood_factor]
  exact Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num

/-- On the support of the planted law the lifted function equals the gadget bit at every valid
coordinate. -/
theorem liftedFunction_eq_of_support [LinearOrder n] (η : ProbDist (X × Y))
    (V : X → Y → Finset n) (hV : ∀ x y, (V x y).Nonempty)
    (p : (X × Table n ι) × (Y × Table n ι)) (hp : 0 < (plantedLaw η V).pmf p)
    {i : n} (hi : i ∈ V p.1.1 p.2.1) :
    decide (gadgetBit (p.1.2 i) (p.2.2 i) = 1) = liftedFunction V hV p := by
  have h1 : 0 < ∑ z : ZMod 2, 1 / 2 * (plantedTable (V p.1.1 p.2.1) z).pmf
      (fun i => (p.1.2 i, p.2.2 i)) := pos_of_mul_pos_right hp (η.nonneg _)
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
  rw [plantedTable_pmf_eq_null_mul] at hz
  have hL : plantedLikelihood (V p.1.1 p.2.1) p.1.2 p.2.2 z ≠ 0 := by
    intro h0
    apply hz
    rw [h0]
    ring
  have h2 := liftedFunction_of_likelihood_ne_zero V hV p.1.1 p.2.1 hL
  rw [gadgetBit_of_likelihood_ne_zero hL hi]
  exact h2.symm

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
