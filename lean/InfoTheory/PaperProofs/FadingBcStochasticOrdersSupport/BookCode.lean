import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BookSelection
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.DeterministicCode

/-! From a selected book to a deterministic power-constrained broadcast code. -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {U : Type} [MeasurableSpace U] [Fintype U] [StandardBorelSpace U]
    {C S n A B : ℕ}

local notation "Books" => Fin n → FadingBook U C S
local notation "Seeds" => Fin n → ℂ × ℂ
local notation "Obs" => Fin n → CoherentOutput
local notation "Label" => Fin C × Fin S
local notation "Msg" => Fin A × Fin B

/-- The strong receiver recovers the original first message from both
labels. The weak receiver needs only the cloud index. -/
theorem fading_split_labels [NeZero A] {D : ℕ} (h : A ≤ D*S) :
    ∃ (f : Msg → Fin (D*B) × Fin S) (g : Fin (D*B) × Fin S → Fin A)
      (k : Fin (D*B) → Fin B), (∀ m, g (f m) = m.1) ∧ (∀ m, k (f m).1 = m.2) := by
  let j : Fin A → Fin D × Fin S := fun a => finProdFinEquiv.symm (Fin.castLE h a)
  have hj : Function.Injective j := fun a b hab =>
    Fin.ext (congrArg (fun i : Fin (D*S) => i.val) (finProdFinEquiv.symm.injective hab))
  let u : Fin D × Fin B ≃ Fin (D*B) := finProdFinEquiv
  refine ⟨fun m => (u ((j m.1).1,m.2),(j m.1).2),
    fun l => Function.invFun j ((u.symm l.1).1,l.2), fun c => (u.symm c).2, ?_, ?_⟩
  · intro m
    simp only [Equiv.symm_apply_apply, Prod.mk.eta]
    exact Function.leftInverse_invFun hj _
  · intro m
    simp only [Equiv.symm_apply_apply]

noncomputable def fadingBookCode (f : Msg → Label) (g : Label → Fin A) (k : Fin C → Fin B)
    (b : Books) (d : Books × Obs → Label) (e : Books × Obs → Fin C)
    (hd : Measurable d) (he : Measurable e) : FadingBroadcastCode n A B where
  encode m := fadingBookWord (f m).1 (f m).2 b
  decode₁ y := g (d (b,y))
  decode₂ y := k (e (b,y))
  measurable_decode₁ := (measurable_of_countable g).comp (hd.comp measurable_prodMk_left)
  measurable_decode₂ := (measurable_of_countable k).comp (he.comp measurable_prodMk_left)

theorem fadingBookCode_error (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (f : Msg → Label) (g : Label → Fin A) (k : Fin C → Fin B)
    (hg : ∀ m, g (f m) = m.1) (hk : ∀ m, k (f m).1 = m.2)
    (b : Books) (d : Books × Obs → Label) (e : Books × Obs → Fin C)
    (hd : Measurable d) (he : Measurable e) (p : ℝ) :
    let Z := fun μ : Measure ℂ => Measure.pi fun _ : Fin n => μ.prod circularNoise
    let D := fadingBookCode f g k b d e hd he
    (D.enforcePower p).averageError μ₁ μ₂ ≤
      (∑ m : Msg, ((Z μ₁).prod (Z μ₂)).real
        (Prod.mk b ⁻¹' fadingBookFailure p d e (f m))) / ((A * B : ℕ) : ℝ) := by
  intro Z D
  unfold FadingBroadcastCode.averageError
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro m _
  let T : Set (Obs × Obs) := {y | D.decode₁ y.1 ≠ m.1 ∨ D.decode₂ y.2 ≠ m.2}
  have hT : MeasurableSet T :=
    (measurableSet_eq_fun (D.measurable_decode₁.comp measurable_fst) measurable_const).compl.union
      (measurableSet_eq_fun (D.measurable_decode₂.comp measurable_snd) measurable_const).compl
  change (fadingBroadcastBlockLaw μ₁ μ₂ ((D.enforcePower p).encode m)).real T ≤ _
  by_cases h : fadingWordEnergy (D.encode m) ≤ (n : ℝ)*p
  · have hw : (D.enforcePower p).encode m = fadingBookWord (f m).1 (f m).2 b := by
      simp only [FadingBroadcastCode.enforcePower, ite_eq_left h]
      rfl
    have ht := fadingBookWord_physical μ₁ μ₂ (f m).1 (f m).2 b
    rw [hw, measureReal_def, ← ht.map_eq, Measure.map_apply ht.measurable hT]
    refine measureReal_mono ?_ (by finiteness)
    intro z hz
    rcases hz with h₁ | h₂
    · exact Or.inr (Or.inl (fun ht => h₁ ((congrArg g ht).trans (hg m))))
    · exact Or.inr (Or.inr (fun ht => h₂ ((congrArg k ht).trans (hk m))))
  · have hall : Prod.mk b ⁻¹' fadingBookFailure p d e (f m) = univ := by
      apply eq_univ_of_forall
      intro z
      exact Or.inl (lt_of_not_ge h)
    rw [hall, probReal_univ]
    exact (measureReal_mono (subset_univ T)).trans_eq probReal_univ

open Lean in
run_cmd do
  for result in #[``fading_split_labels, ``fadingBookCode, ``fadingBookCode_error] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
