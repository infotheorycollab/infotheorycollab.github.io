import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Average
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Lift

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Position := Set.Ico (0:ℝ) 1
abbrev Points (n : ℕ) := Fin n → Position
abbrev Sample (n : ℕ) := Word n × Points n

variable {n : ℕ}

noncomputable def before (z : Sample n) (v : ℝ) :=
  ∑ i, if (i.val:ℝ) + (z.2 i).val < v*n then indicatorOf z.1 i else 0

theorem before_bounds (z : Sample n) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (∑ i ∈ prefixSet n v, indicatorOf z.1 i) ≤ before z v ∧
    before z v ≤ (∑ i ∈ prefixSet n v, indicatorOf z.1 i)+1 := by
  let b := ⌊v*n⌋₊
  let f := fun i : Fin n => if i.val < b then indicatorOf z.1 i else 0
  have hf : ∑ i ∈ prefixSet n v, indicatorOf z.1 i = ∑ i, f i := by
    simp [prefixSet,initial,Finset.sum_filter,f,b]
  have hi (i : Fin n) : indicatorOf z.1 i ∈ Set.Icc (0:ℝ) 1 := by
    unfold indicatorOf
    split <;> simp
  rw [hf]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    unfold f
    split
    next h =>
      have h' : (i.val:ℝ)+1 ≤ b := by exact_mod_cast h
      have hb : (b:ℝ) ≤ v*n := Nat.floor_le (mul_nonneg hv.1 (by positivity))
      rw [if_pos (show (i.val:ℝ)+(z.2 i).val < v*n by linarith [(z.2 i).property.2])]
    next => split <;> simp [(hi i).1]
  · have hb : ∑ i : Fin n, (if i.val = b then (1:ℝ) else 0) ≤ 1 := by
      by_cases h : b < n
      · simp_rw [show ∀ i : Fin n, i.val = b ↔ i = ⟨b,h⟩ from fun i => by constructor; intro he; exact Fin.ext he; intro he; exact congrArg Fin.val he]
        simp
      · simp [show ∀ i : Fin n, i.val ≠ b from fun i => by omega]
    apply le_trans _ (add_le_add_right hb (∑ i, f i))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    unfold f
    rcases lt_trichotomy i.val b with h|h|h
    · simp [h,h.ne]; split <;> simp [(hi i).1]
    · simp [h]; split <;> simp [(hi i).2]
    · have h' : (b:ℝ)+1 ≤ i.val := by exact_mod_cast h
      have hb' : v*n < (b:ℝ)+1 := Nat.lt_floor_add_one _
      have hh : ¬ (i.val:ℝ) + (z.2 i).val < v*n := by linarith [(z.2 i).property.1]
      simp [hh,h.not_gt,h.ne']

noncomputable def pointVector (z : Sample n) (T w : ℝ) (u : ι → ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => (before z (u i/T) - count z.1*(u i/T))/w)

theorem point_bound (z : Sample n) (hn : 0 < n) {T w : ℝ} (hT : 0 < T) (hw : 0 < w)
    {u : ι → ℝ} (hu : ∀ i, u i ∈ Set.Icc 0 T) :
    maxError (pointVector z T w u,roundedVector z.1 T w u) ≤ 1/w := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hv : u i/T ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (hu i).1 hT.le,(div_le_one hT).mpr (hu i).2⟩
  rw [Real.norm_eq_abs]
  exact boundary_error z.1 hn hw hv (before_bounds z hv).1 (before_bounds z hv).2

theorem before_measurable (v : ℝ) : Measurable (fun z : Sample n => before z v) := by
  unfold before
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
  · exact (measurable_of_finite (fun m : Word n => indicatorOf m i)).comp measurable_fst
  · exact measurable_const

theorem point_measurable (T w : ℝ) (u : ι → ℝ) :
    Measurable (fun z : Sample n => pointVector z T w u) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_lambda
  intro i
  have h : Measurable (fun z : Sample n => (count z.1 : ℝ)) :=
    (measurable_of_finite (fun m : Word n => (count m:ℝ))).comp measurable_fst
  exact ((before_measurable _).sub (h.mul measurable_const)).div_const _

run_cmd do
  for result in #[``before_bounds, ``point_bound, ``before_measurable, ``point_measurable] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
