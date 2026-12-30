import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DefectLimit

/-! Theorem 2(b), including the maximum over all lags up to Bs. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset Filter
open scoped Topology
noncomputable section

def idealLength (J t : ℝ) := corrScale t/(2*biasOpt J)

def idealLag (J t : ℝ) (k : ℕ) := max (1-k/idealLength J t) 0

def maxLagDeviation (S : StationaryInput) (J t B : ℝ) :=
  (range (⌊B*corrScale t⌋₊+1)).sup' (by exact ⟨0,mem_range.mpr (by omega)⟩)
    (fun k => |S.r k-idealLag J t k|)

lemma corrScale_pos {t : ℝ} (ht : 0 < t) : 0 < corrScale t :=
  Real.rpow_pos_of_pos ht _

lemma idealLength_pos {F : ℝ → ℝ} {J t : ℝ} (hF : StableProfile F J) (ht : 0 < t) :
    0 < idealLength J t := by
  have ha := (biasOpt_bounds J hF.lower hF.upper).1
  exact div_pos (corrScale_pos ht) (by linarith)

lemma ramp_to_ideal {J t B d : ℝ} (ht : 0 < t)
    (k : ℕ) (hk : (k:ℝ) ≤ B*corrScale t) :
    |ramp d k - idealLag J t k| ≤ 2*B*|corrScale t*d-biasOpt J| := by
  have hp := corrScale_pos ht
  unfold ramp idealLag idealLength
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [div_div_eq_mul_div,show 1-2*d*k - (1-k*(2*biasOpt J)/corrScale t) =
      -(2*k/corrScale t)*(corrScale t*d-biasOpt J) by field_simp; ring,
    abs_mul,abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*k/corrScale t)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr (by linarith only [hk])) (abs_nonneg _)

variable {α : Type*} {l : Filter α} {t Δ : α → ℝ} {S : α → StationaryInput}
    {F : ℝ → ℝ} {J : ℝ}

theorem triangle_uniform (hF : StableProfile F J) (hne : NearOptimal l t Δ J)
    (h : ∀ᶠ i in l, (S i).Legal ∧ PairWitness (S i) F (t i) (Δ i))
    (B : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in l, ∀ k : ℕ, (k:ℝ) ≤ B*corrScale (t i) →
      |(S i).r k-idealLag J (t i) k| < δ := by
  let M := max B 1
  have hm : 1 ≤ M := le_max_right _ _
  let ε := min (δ/2) 1
  have hε : 0 < ε := by unfold ε; positivity
  have ha := (bias_limit hF hne h).sub_const (biasOpt J)
  have hlim : Tendsto (fun i => 2*M*|corrScale (t i)*(S i).bias-biasOpt J|) l (𝓝 0) := by
    simpa using ha.abs.const_mul (2*M)
  filter_upwards [hne.positive,h,stability_small hF hne h (by linarith : 2 ≤ M+1)
    (by positivity : 0 < ε^3/128),hlim.eventually (gt_mem_nhds (by positivity : 0 < δ/2))]
    with i ht hi hc hu
  intro k hk
  have hk' := hk.trans (mul_le_mul_of_nonneg_right (le_max_left B 1) (corrScale_pos ht).le)
  have hl := uniform_lag_control hi.1 (Real.rpow_pos_of_pos ht _) (corrScale_mul ht)
    hc.1 hε (min_le_right _ _) hc.2 k hk'
  unfold lagError at hl
  have hr := (ramp_to_ideal (J := J) (d := (S i).bias) ht k hk').trans_lt hu
  refine (abs_sub_le _ (ramp (S i).bias k) _).trans_lt ?_
  linarith only [hr,hl,show ε ≤ δ/2 from min_le_left _ _]

theorem triangle_limit (hF : StableProfile F J) (hne : NearOptimal l t Δ J)
    (h : ∀ᶠ i in l, (S i).Legal ∧ PairWitness (S i) F (t i) (Δ i))
    (B : ℝ) (hb : 0 ≤ B) :
    Tendsto (fun i => maxLagDeviation (S i) J (t i) B) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [hne.positive,triangle_uniform hF hne h B hd] with i ht hi
  have hm : (range (⌊B*corrScale (t i)⌋₊+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨j,hj,hjmax⟩ := Finset.exists_mem_eq_sup' hm (fun k => |(S i).r k-idealLag J (t i) k|)
  have hm' : maxLagDeviation (S i) J (t i) B = |(S i).r j-idealLag J (t i) j| := hjmax
  rw [Real.dist_eq,sub_zero,hm',abs_abs]
  have hj' : j ≤ ⌊B*corrScale (t i)⌋₊ := Nat.le_of_lt_succ (mem_range.mp hj)
  exact hi j ((Nat.cast_le.mpr hj').trans (Nat.floor_le (mul_nonneg hb (corrScale_pos ht).le)))

end
run_cmd do
  for result in #[``corrScale_pos, ``idealLength_pos, ``ramp_to_ideal, ``triangle_uniform,
      ``triangle_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
