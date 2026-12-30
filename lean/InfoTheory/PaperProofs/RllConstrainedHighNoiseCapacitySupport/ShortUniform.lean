import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortBudget
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortOptimization

/-! Compactness of the scaled bias. A continuous constraint G on
its limiting value accommodates both unrestricted and prescribed bias. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {F : ℝ → ℝ} {J C : ℝ}

lemma scaled_bias_bounded {x Δ : ℝ} {S : StationaryInput} (hx : 0 < x)
    (hl : S.Legal) (hw : PairWitness S F (x^3) Δ) (hC : Δ < C*x^5) :
    0 ≤ C ∧ x⁻¹*S.bias ∈ Set.Icc (0:ℝ) (2*C+1) := by
  have hd := (stationary_lags S hl).1
  have he : (x⁻¹*S.bias)^2/2*x^5 = x^3*S.bias^2/2 := by field_simp
  have hu : (x⁻¹*S.bias)^2/2 ≤ C := le_of_mul_le_mul_right
    (he.trans_le (hw.bias.trans hC.le)) (by positivity : 0 < x^5)
  exact ⟨by nlinarith [sq_nonneg (x⁻¹*S.bias)],by positivity,
    by nlinarith [sq_nonneg (x⁻¹*S.bias-1)]⟩

def ShortLower (F : ℝ → ℝ) (C : ℝ) (G : ℝ → ℝ) (η : ℝ) : Prop :=
  ∀ (x Δ : ℝ) (m : ℕ) (μ : ProbabilityMeasure Paths) (hs : ShiftStationary μ),
    0 < x → x ≤ η → m*x ≤ η → LegalPaths μ → MarkovOrder μ (m+1) →
    PairWitness (fromPaths μ hs) F (x^3) Δ →
    |G (x⁻¹*(fromPaths μ hs).bias)| ≤ η → C*x^5 ≤ Δ

theorem short_uniform (hF : ShortProfile F J) (G : ℝ → ℝ) (hG : Continuous G)
    (hC : ∀ a : ℝ, 0 ≤ a → G a = 0 → 2*a*(C-a^2/2) < J) :
    ∃ η : ℝ, 0 < η ∧ ShortLower F C G η := by
  unfold ShortLower
  by_contra! h
  let e := fun n : ℕ => (1:ℝ)/(n+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < e n := by unfold e; positivity
  choose x Δ m μ hs ht using fun n : ℕ => h (e n) (hp n)
  let A := fun i => (x i)⁻¹*(fromPaths (μ i) (hs i)).bias
  have hA (i : ℕ) : 0 ≤ C ∧ A i ∈ Set.Icc (0:ℝ) (2*C+1) := by
    obtain ⟨hx,_,_,hl,_,hw,_,hc⟩ := ht i
    exact scaled_bias_bounded hx (fromPaths_legal _ _ hl) hw hc
  obtain ⟨a,ha,φ,hφ,ha'⟩ := isCompact_Icc.tendsto_subseq (fun n => (hA n).2)
  have hg : Tendsto (fun n => |G (A n)|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => abs_nonneg _) (fun i => (ht i).2.2.2.2.2.2.1)
  have hga : G a = 0 := abs_eq_zero.mp
    (tendsto_nhds_unique ((hG.continuousAt.tendsto.comp ha').abs) (hg.comp hφ.tendsto_atTop))
  have hx : Tendsto x atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun i => (ht i).1.le) (fun i => (ht i).2.1)
  have hm : Tendsto (fun i => (m i:ℝ)*x i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun i => mul_nonneg (by positivity) (ht i).1.le) (fun i => (ht i).2.2.1)
  apply (hC a ha.1 hga).not_ge
  apply short_area_limit ha.1
  intro c B δ hc hc' hb hd
  exact short_budget (μ := μ ∘ φ) (x := x ∘ φ) (m := m ∘ φ) (Δ := Δ ∘ φ)
    (fun i => hs (φ i)) hF (hx.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun i => (ht (φ i)).1) (hm.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun i => ⟨(ht (φ i)).2.2.2.1,(ht (φ i)).2.2.2.2.1⟩)
    ha' (Eventually.of_forall fun i => (ht (φ i)).2.2.2.2.2.1) (hA 0).1
    (Eventually.of_forall fun i => (ht (φ i)).2.2.2.2.2.2.2.le) hc hc' hb hd

end
run_cmd do
  for result in #[``scaled_bias_bounded, ``short_uniform] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
