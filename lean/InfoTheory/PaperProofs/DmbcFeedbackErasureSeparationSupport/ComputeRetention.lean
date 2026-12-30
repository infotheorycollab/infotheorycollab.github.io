import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Compute

/-! Exact retention probability, including the cost-zero convention in Lemma 3. -/
namespace InfoTheory.PaperProofs.Dmbc
open Finset
noncomputable section

def phi (c r : ℝ) : ℝ := if c = 0 then 0 else if r ≤ c then 1 else c/r

theorem phi_eq {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    phi c r = retain c r := by
  unfold phi retain
  split
  · subst c; simp [min_eq_right hr.le]
  split
  · rename_i h; rw [min_eq_left h,div_self hr.ne']
  rename_i h; rw [min_eq_right (le_of_not_ge h)]

theorem phi_bounds {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    0 ≤ phi c r ∧ phi c r ≤ 1 := by
  rcases hr.eq_or_lt with h|h
  · rw [← h]; unfold phi; split_ifs <;> norm_num
  rw [phi_eq hc h]
  exact ⟨retain_nonneg hc hr,retain_le_one c r hr⟩

theorem phi_gain {c r g : ℝ} (hc : 0 ≤ c) (hg : 0 ≤ g) (hgr : g ≤ r) :
    phi c r * g = retain c r * g := by
  rcases (hg.trans hgr).eq_or_lt with h|h
  · have : g = 0 := by linarith
    simp [this]
  rw [phi_eq hc h]

variable {I U Z X : Type} [Fintype Z] [Fintype X] [Fintype U]
  {Y : I → Type} [∀ i, Fintype (Y i)]

def eraseKernel (K : Z → X → U → ℝ) (a : ℝ) (z : Z) (x : X) : U ⊕ Unit → ℝ :=
  Sum.elim (fun u => a * K z x u) (fun _ => 1-a)

theorem erase_gains (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i)
    (K : Z → X → U → ℝ) (hK : Valid K) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    Valid (eraseKernel K a) ∧ gains μ f (eraseKernel K a) = a • gains μ f K := by
  constructor
  · intro z x
    constructor
    · rintro (u|u)
      · exact mul_nonneg ha ((hK z x).1 u)
      exact sub_nonneg.mpr hb
    simp [eraseKernel,Fintype.sum_sum_type,← mul_sum,(hK z x).2]
  have hscale (z : Z) (u : U) :
      entVec f (fun x => μ.pmf (z,x) * (a * K z x u)) =
      a • entVec f (fun x => μ.pmf (z,x) * K z x u) := by
    have e : (fun x => μ.pmf (z,x) * (a * K z x u)) =
        a • (fun x => μ.pmf (z,x) * K z x u) := by funext x; exact mul_left_comm _ _ _
    rw [e, entVec_smul f a ha _ (fun x => mul_nonneg (μ.nonneg _) ((hK z x).1 u))]
  have herase (z : Z) : entVec f (fun x => μ.pmf (z,x) * (1-a)) =
      (1-a) • entVec f (fun x => μ.pmf (z,x)) := by
    have e : (fun x => μ.pmf (z,x) * (1-a)) = (1-a) • (fun x => μ.pmf (z,x)) := by
      funext x; exact mul_comm _ _
    rw [e,entVec_smul f (1-a) (sub_nonneg.mpr hb) _ (fun x => μ.nonneg _)]
  have he : residual μ f (eraseKernel K a) = a • residual μ f K + (1-a) • base μ f := by
    simp [residual,base,eraseKernel,Fintype.sum_sum_type,hscale,herase,sum_add_distrib,smul_sum]
  rw [gains,he,gains,sub_smul,one_smul,smul_sub]
  abel

/-- The erasure auxiliary keeps every label with the paper's exact probability.
The division-only formula used by the rational algorithm has the same gains
even when positive capacity meets a zero-cost auxiliary. -/
theorem thinning_kernel (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i)
    (K : Z → X → U → ℝ) (hK : Valid K) {c : ℝ} (hc : 0 ≤ c) :
    let v := gains μ f K
    let a := phi c v.1
    Valid (eraseKernel K a) ∧ gains μ f (eraseKernel K a) = thin c v ∧
      a * v.1 = min v.1 c ∧ ∀ i, a * v.2 i = (thin c v).2 i := by
  intro v a
  have hr : 0 ≤ v.1 := gains_nonneg μ f K hK
  obtain ⟨ha,hb⟩ := phi_bounds hc hr
  obtain ⟨h,e⟩ := erase_gains μ f K hK a ha hb
  have ec : a * v.1 = min v.1 c := (phi_gain hc hr le_rfl).trans (retain_cost hc hr)
  have eg (i : I) : a * v.2 i = (thin c v).2 i :=
    phi_gain hc (gains_bounds μ f K hK i).1 (gains_bounds μ f K hK i).2
  exact ⟨h,e.trans (Prod.ext ec (funext eg)),ec,eg⟩

end

run_cmd do
  for result in #[``thinning_kernel, ``phi_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dmbc

