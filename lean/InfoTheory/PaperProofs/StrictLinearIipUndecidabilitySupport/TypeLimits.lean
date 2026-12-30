import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Cone
import InfoTheory.Bridge.MethodOfTypes
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Approximate a finite joint law by empirical types, with convergence
simultaneously on all projected entropies. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace Cutoff
open InfoTheory.Bridge Finset Filter Topology

variable {A B : Type} [Fintype A] [Fintype B]

theorem empirical_limit (P : ProbDist A) :
    ∃ (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) (rows : (i : ℕ) → Fin (d i) → A),
      Tendsto d atTop atTop ∧ ∀ a,
        Tendsto (fun i => (empiricalType (hd i) (rows i)).pmf a) atTop (𝓝 (P.pmf a)) := by
  classical
  choose N h using fun i : ℕ => exists_empiricalType_approx P
    (by positivity : 0 < 1 / ((i:ℝ)+1))
  let d (i : ℕ) := N i + i + 1
  have hd (i) : 0 < d i := Nat.succ_pos _
  have ht (i) : ∃ x : Fin (d i) → A, ∀ a, |(empiricalType (hd i) x).pmf a - P.pmf a|
      < 1 / ((i:ℝ)+1) := by
    obtain ⟨Q,hQ,_,hb⟩ := h i (d i) (hd i) (by unfold d; omega)
    obtain ⟨x,_,rfl⟩ := mem_image.mp hQ
    exact ⟨x,hb⟩
  choose rows hr using ht
  refine ⟨d,hd,rows,tendsto_atTop_mono (fun i => ?_) tendsto_id, fun a => ?_⟩
  · change i ≤ N i + i + 1
    omega
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)] with i hi
    rw [Real.dist_eq]
    exact (hr i a).trans hi

theorem mapped_limit {Q : ℕ → ProbDist A} {P : ProbDist A}
    (h : ∀ a, Tendsto (fun i => (Q i).pmf a) atTop (𝓝 (P.pmf a))) (f : A → B) :
    Tendsto (fun i => shannonEntropy ((Q i).map f)) atTop (𝓝 (shannonEntropy (P.map f))) := by
  classical
  have hm (b : B) : Tendsto (fun i => ((Q i).map f).pmf b) atTop (𝓝 ((P.map f).pmf b)) := by
    change Tendsto (fun i => ∑ a, if f a = b then (Q i).pmf a else 0)
      atTop (𝓝 (∑ a, if f a = b then P.pmf a else 0))
    refine tendsto_finsetSum _ fun a _ => ?_
    by_cases he : f a = b
    · simpa [he] using h a
    · simp [he]
  have he (R : ProbDist B) :
      shannonEntropy R = ∑ b, Real.negMulLog (R.pmf b) / Real.log 2 := by
    apply sum_congr rfl
    intro b _
    unfold negPLogP Real.negMulLog log2
    split_ifs with hx
    · simp [le_antisymm hx (R.nonneg _)]
    · ring
  simp only [he]
  exact tendsto_finsetSum _ fun b _ =>
    ((Real.continuous_negMulLog.tendsto _).comp (hm b)).div_const _


theorem empirical_uniform {d : ℕ} (hd : 0 < d) (x : Fin d → A) :
    letI : NeZero d := ⟨hd.ne'⟩
    empiricalType hd x = ProbDist.uniform.map x := by
  classical
  letI : NeZero d := ⟨hd.ne'⟩
  unfold empiricalType ProbDist.map
  congr
  funext a
  rw [← Finset.sum_filter]
  simp [typeCount,ProbDist.uniform,div_eq_mul_inv]

theorem empirical_project {d : ℕ} (hd : 0 < d) (x : Fin d → A) (f : A → B) :
    empiricalType hd (f ∘ x) = (empiricalType hd x).map f := by
  letI : NeZero d := ⟨hd.ne'⟩
  rw [empirical_uniform,empirical_uniform,map_comp_eq]

noncomputable def classSize {d : ℕ} (hd : 0 < d) (x : Fin d → A) : ℕ :=
  (typeClass hd (empiricalType hd x)).card

theorem type_bounds {d : ℕ} (hd : 0 < d) (x : Fin d → A) :
    let h := shannonEntropy (empiricalType hd x) * Real.log 2
    h - Fintype.card A * (Real.log ((d:ℝ)+1) / (d:ℝ)) ≤ Real.log (classSize hd x) / d ∧
    Real.log (classSize hd x) / d ≤ h := by
  classical
  have hP : empiricalType hd x ∈ typesSet A hd := mem_image.mpr ⟨x,mem_univ _,rfl⟩
  have hl := typeClass_card_ge hd hP
  have hu := typeClass_card_le hd (empiricalType hd x)
  have hp : (0:ℝ) < (typeClass hd (empiricalType hd x)).card := lt_of_lt_of_le (by positivity) hl
  have h₁ := Real.log_le_log (by positivity) hl
  have h₂ := Real.log_le_log hp hu
  rw [Real.log_mul (by positivity) (by positivity),Real.log_inv,Real.log_pow,
    Real.log_rpow (by norm_num)] at h₁
  rw [Real.log_rpow (by norm_num)] at h₂
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  dsimp [classSize]
  constructor <;> field_simp <;> linarith only [h₁,h₂]

theorem type_limit {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (ht : Tendsto d atTop atTop)
    (x : (i : ℕ) → Fin (d i) → A) {h : ℝ}
    (he : Tendsto (fun i => shannonEntropy (empiricalType (hd i) (x i))) atTop (𝓝 h)) :
    Tendsto (fun i => Real.log (classSize (hd i) (x i)) / d i) atTop (𝓝 (h * Real.log 2)) := by
  have hlog : Tendsto (fun i => Real.log ((d i:ℝ) + 1) / (d i:ℝ)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun i => (d i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp ht)
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp h₁
  have hh := he.mul_const (Real.log 2)
  have hlow := hh.sub (hlog.const_mul (Fintype.card A : ℝ))
  rw [mul_zero,sub_zero] at hlow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hh
    (fun i => (type_bounds (hd i) (x i)).1) (fun i => (type_bounds (hd i) (x i)).2)

end Cutoff

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.empirical_limit,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.mapped_limit,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.empirical_uniform,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.empirical_project,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.type_bounds,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.type_limit] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
