import Mathlib.MeasureTheory.Function.Floor
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LocalSum
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Tiles

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory MeasureTheory
variable {n : ℕ} {q : ℝ}

noncomputable def stair (q : ℝ) (f : Fin n → ℝ) (t : ℝ) :=
  ∑ i, (Set.Ico (i.val*q) (((i.val:ℝ)+1)*q)).indicator (fun _ => f i) t

theorem stair_value (hq : 0 < q) (f : Fin n → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ico 0 (n*q)) :
    ∃ i : Fin n, i.val = ⌊t/q⌋₊ ∧ stair q f t = f i := by
  have ht' := div_nonneg ht.1 hq.le
  let i : Fin n := ⟨⌊t/q⌋₊,(Nat.floor_lt ht').mpr ((div_lt_iff₀ hq).mpr ht.2)⟩
  refine ⟨i,rfl,?_⟩
  have h (j : Fin n) : t ∈ Set.Ico (j.val*q) (((j.val:ℝ)+1)*q) ↔ j = i := by
    rw [Set.mem_Ico,← le_div_iff₀ hq,← div_lt_iff₀ hq,← Nat.floor_eq_iff ht',Fin.ext_iff]
    exact eq_comm
  simp [stair,Set.indicator,h]

theorem stair_integral (hq : 0 < q) (f : Fin n → ℝ) :
    Integrable (stair q f) ∧ (∫ t, stair q f t) = q * ∑ i, f i := by
  have hi (i : Fin n) : Integrable
      ((Set.Ico (i.val*q) (((i.val:ℝ)+1)*q)).indicator (fun _ => f i)) :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  unfold stair
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator_const _ measurableSet_Ico,
    Real.volume_real_Ico_of_le (by nlinarith),smul_eq_mul]
  ring

theorem stair_nonneg {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) (t : ℝ) : 0 ≤ stair q f t := by
  apply Finset.sum_nonneg
  intro i _
  rw [Set.indicator]
  split
  · exact hf _
  exact le_rfl

theorem floor_error (hq : q ∈ Interior) {t : ℝ} (ht : 0 ≤ t) :
    |(⌊t⌋₊:ℝ) - ⌊t/q⌋₊ * q| ≤ 1 := by
  have h1 := (le_div_iff₀ hq.1).mp (Nat.floor_le (div_nonneg ht hq.1.le))
  have h2 := (div_lt_iff₀ hq.1).mp (Nat.lt_floor_add_one (t/q))
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one t],by linarith [Nat.floor_le ht,hq.2]⟩

noncomputable def input (q : ℝ) (x : Word n) (t : ℝ) := bit x ⌊t/q⌋₊
noncomputable def sample (x u : Word n) (t : ℝ) := digit (survivors x u) ⌊t⌋₊
noncomputable def discord (q : ℝ) (x u : Word n) :=
  (Set.Ico 0 (n*q)).indicator (fun t => gap (input q x t) (sample x u t))

theorem gap_meas {f g : ℝ → Bool} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun t => gap (f t) (g t)) := by
  exact (measurable_of_finite (fun u : Bool × Bool => gap u.1 u.2)).comp (hf.prodMk hg)

theorem input_meas (q : ℝ) (x : Word n) : Measurable (input q x) :=
  (measurable_of_countable (bit x)).comp ((measurable_id.div_const q).nat_floor)

theorem sample_meas (x u : Word n) : Measurable (sample x u) :=
  (measurable_of_countable (digit (survivors x u))).comp measurable_id.nat_floor

theorem discord_integrable (q : ℝ) (x u : Word n) : Integrable (discord q x u) := by
  rw [discord,integrable_indicator_iff measurableSet_Ico]
  apply (integrableOn_const (C := (1:ℝ)) measure_Ico_lt_top.ne).mono'
    (gap_meas (input_meas q x) (sample_meas x u)).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (gap_bound _ _).1]
  exact (gap_bound _ _).2

run_cmd do
  for result in #[``stair_value, ``stair_integral, ``stair_nonneg, ``floor_error, ``gap_meas, ``input_meas, ``sample_meas, ``discord_integrable] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
