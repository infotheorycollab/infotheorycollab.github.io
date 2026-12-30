import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceKL

/-! Restrict binary channels to the positive support of their innocent row
under the paper's actual absolute-continuity hypotheses. -/

open InfoTheory InfoTheory.Bridge Finset
open scoped Classical

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {A : Type*} [Fintype A]

abbrev InnocentOutput (W : DMC Bool A) := {x : A // 0 < W.trans false x}

private theorem sum_on_support {S : Type*} [Fintype S] (p : S → Prop)
    [Fintype {x : S // p x}]
    (f : S → ℝ) (hf : ∀ x, ¬p x → f x = 0) :
    (∑ x : {x : S // p x}, f x) = ∑ x : S, f x := by
  rw [← Finset.sum_subtype (univ.filter p) (fun x => by simp) f]
  refine Finset.sum_subset (Finset.filter_subset p univ) fun x _ hx => hf x ?_
  simpa using hx

theorem dmc_row_zero_outside_innocent (W : DMC Bool A)
    (hW : AbsCont (dmcRow W true) (dmcRow W false)) (b : Bool) (z : A)
    (hz : ¬ 0 < W.trans false z) : W.trans b z = 0 := by
  have hf := le_antisymm (le_of_not_gt hz) (W.nonneg false z)
  cases b
  · exact hf
  · exact hW z hf

/-- The same channel with zero-probability output symbols removed. -/
def restrictInnocentOutput (W : DMC Bool A)
    (hW : AbsCont (dmcRow W true) (dmcRow W false)) :
    DMC Bool (InnocentOutput W) where
  trans b z := W.trans b z
  nonneg b z := W.nonneg b z
  sum_one b := (sum_on_support _ _ (dmc_row_zero_outside_innocent W hW b)).trans (W.sum_one b)

theorem restrictInnocentOutput_kl (W : DMC Bool A)
    (hW : AbsCont (dmcRow W true) (dmcRow W false)) :
    klNats (dmcRow (restrictInnocentOutput W hW) true)
      (dmcRow (restrictInnocentOutput W hW) false) = klNats (dmcRow W true) (dmcRow W false) := by
  rw [klNats_eq_sum, klNats_eq_sum]
  let f (z : A) := if W.trans true z ≤ 0 then 0 else
    W.trans true z * Real.log (W.trans true z / W.trans false z)
  change (∑ z : InnocentOutput W, f z) = ∑ z, f z
  refine sum_on_support (fun z => 0 < W.trans false z) f fun z hz => ?_
  unfold f
  rw [dmc_row_zero_outside_innocent W hW true z hz]
  simp

theorem restrictInnocentOutput_chi (W : DMC Bool A)
    (hW : AbsCont (dmcRow W true) (dmcRow W false)) :
    chiSqDivergence (dmcRow (restrictInnocentOutput W hW) true)
      (dmcRow (restrictInnocentOutput W hW) false) =
    chiSqDivergence (dmcRow W true) (dmcRow W false) := by
  unfold chiSqDivergence
  let f (z : A) := if W.trans false z ≤ 0 then 0 else
    (W.trans true z - W.trans false z)^2 / W.trans false z
  change (∑ z : InnocentOutput W, f z) = ∑ z, f z
  exact sum_on_support (fun z => 0 < W.trans false z) f
    (fun z hz => if_pos (le_of_not_gt hz))

/-- A word outside the innocent product support has transition probability
zero for every input word. -/
theorem power_zero_outside_innocent (W : DMC Bool A)
    (hW : AbsCont (dmcRow W true) (dmcRow W false)) {n : ℕ}
    (x : Fin n → Bool) (z : Fin n → A) (hz : ¬ ∀ i, 0 < W.trans false (z i)) :
    (W.power n).trans x z = 0 := by
  push_neg at hz
  obtain ⟨i,hi⟩ := hz
  change (∏ j, W.trans (x j) (z j)) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (dmc_row_zero_outside_innocent W hW (x i) (z i) (not_lt_of_ge hi))

/-- A finite sum vanishing off the innocent product support can be computed
over the shortened output alphabet. -/
theorem sum_supported_words (W : DMC Bool A) {n : ℕ} (f : (Fin n → A) → ℝ)
    (hf : ∀ z, (¬ ∀ i, 0 < W.trans false (z i)) → f z = 0) :
    (∑ z : Fin n → InnocentOutput W, f (fun i => z i)) = ∑ z : Fin n → A, f z := by
  let p := fun z : Fin n → A => ∀ i, 0 < W.trans false (z i)
  let e : {z : Fin n → A // p z} ≃ (Fin n → InnocentOutput W) :=
    Equiv.subtypePiEquivPi (p := fun (_ : Fin n) z => 0 < W.trans false z)
  have he : (∑ z : {z : Fin n → A // p z}, f z) =
      ∑ z : Fin n → InnocentOutput W, f (fun i => z i) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [← he]
  exact sum_on_support p f hf

open Lean in
run_cmd do
  for result in #[``dmc_row_zero_outside_innocent, ``restrictInnocentOutput_kl,
      ``restrictInnocentOutput_chi, ``power_zero_outside_innocent, ``sum_supported_words] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
