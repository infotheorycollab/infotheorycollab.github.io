import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.LagControl

/-! Theorem 2(a). Families may follow any parameter filter.
Near-optimality is measured against the leading coefficient in nats. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset Filter
open scoped Topology
noncomputable section

def defectProbability (S : StationaryInput) :=
  av (S.law 2) (fun x => if bitAt 0 x = false ∧ bitAt 1 x = false then 1 else 0)

theorem defect_probability {S : StationaryInput} (hL : S.Legal) :
    defectProbability S = S.bias := by
  have h : 2*defectProbability S =
      av (S.law 2) (fun x => spin (bitAt 0 x)) +
      av (S.law 2) (fun x => spin (bitAt 1 x)) := by
    unfold defectProbability av
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases ((S.law 2).nonneg x).eq_or_lt with hz|hp
    · rw [← hz]; ring
    have hl := hL 2 x hp 0 (by omega)
    cases h1 : bitAt 0 x <;> cases h2 : bitAt 1 x <;>
      simp [h1,h2,spin] at hl ⊢ <;> ring
  rw [av_sign _ (bitAt 0),av_sign _ (bitAt 1),S.moments.single 2 0 (by omega),
    S.moments.single 2 1 (by omega)] at h
  linarith

def corrScale (t : ℝ) := t^(-(1/3:ℝ))

lemma corrScale_mul {t : ℝ} (ht : 0 < t) : corrScale t*t^(1/3:ℝ) = 1 := by
  unfold corrScale
  rw [Real.rpow_neg ht.le]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos ht _).ne'

variable {α : Type*} {l : Filter α} {t Δ : α → ℝ} {S : α → StationaryInput}
    {F : ℝ → ℝ} {J : ℝ}

structure NearOptimal (l : Filter α) (t Δ : α → ℝ) (J : ℝ) : Prop where
  limit : Tendsto t l (𝓝 0)
  positive : ∀ᶠ i in l, 0 < t i
  loss : ∃ e : α → ℝ, Tendsto e l (𝓝 0) ∧
    ∀ᶠ i in l, Δ i ≤ profileC J*(t i)^(5/3:ℝ)*(1+e i)

theorem stability_small (hF : StableProfile F J) (hne : NearOptimal l t Δ J)
    (h : ∀ᶠ i in l, (S i).Legal ∧ PairWitness (S i) F (t i) (Δ i))
    {B δ : ℝ} (hb : 2 ≤ B) (hd : 0 < δ) :
    ∀ᶠ i in l, corrScale (t i)*(S i).bias ≤ 2 ∧
      stabilityCost (S i) J (corrScale (t i)) ((t i)^(1/3:ℝ)) B < δ := by
  let x := fun i => (t i)^(1/3:ℝ)
  have hx : Tendsto x l (𝓝 0) := hne.limit.rpow_const_nhds_zero (by norm_num)
  obtain ⟨e,he,hΔ⟩ := hne.loss
  have hc : Tendsto (fun i => profileC J*e i) l (𝓝 0) := by simpa using he.const_mul (profileC J)
  have hh : Tendsto (fun i => B*(x i)^2) l (𝓝 0) := by simpa using (hx.pow 2).const_mul B
  have hh' : Tendsto (fun i => profileC J*e i+x i+(2*B+B^2)*(x i)^2) l (𝓝 0) := by
    simpa using (hc.add hx).add ((hx.pow 2).const_mul (2*B+B^2))
  filter_upwards [hne.positive,h,hΔ,hx.eventually (gt_mem_nhds zero_lt_one),
    hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hh'.eventually (gt_mem_nhds hd)] with i ht ⟨hl,hp⟩ hd' hu he' hb' hδ
  have hxi : 0 < x i := Real.rpow_pos_of_pos ht _
  have h3 : x i ^ 3 = t i := by
    unfold x
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have h5 : x i ^ 5 = (t i)^(5/3:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  rw [← h3] at hp
  have hne' : Δ i ≤ (profileC J+profileC J*e i)*(x i)^5 := by
    rw [h5]
    exact hd'.trans_eq (by ring)
  obtain ⟨ha,hb''⟩ := stability_budget hl hF hp hxi (le_of_lt hu) (corrScale_mul ht)
    hb (le_of_lt hb') (le_of_lt he') hne'
  exact ⟨ha,hb''.trans_lt hδ⟩

theorem bias_limit (hF : StableProfile F J) (hne : NearOptimal l t Δ J)
    (h : ∀ᶠ i in l, (S i).Legal ∧ PairWitness (S i) F (t i) (Δ i)) :
    Tendsto (fun i => corrScale (t i)*(S i).bias) l (𝓝 (biasOpt J)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [hne.positive,stability_small hF hne h (le_refl 2)
    (by positivity : 0 < δ^2/8)] with i ht hc
  rw [Real.dist_eq]
  have hh := (stabilityCost_bias (S i) J (corrScale (t i)) ((t i)^(1/3:ℝ)) 2
    (Real.rpow_nonneg ht.le _)).trans_lt hc.2
  exact abs_lt.mpr ⟨by nlinarith,by nlinarith⟩

theorem defect_limit (hF : StableProfile F J) (hne : NearOptimal l t Δ J)
    (h : ∀ᶠ i in l, (S i).Legal ∧ PairWitness (S i) F (t i) (Δ i)) :
    Tendsto (fun i => corrScale (t i)*defectProbability (S i)) l (𝓝 (biasOpt J)) := by
  refine (bias_limit hF hne h).congr' ?_
  filter_upwards [h] with i hi
  rw [defect_probability hi.1]

end
run_cmd do
  for result in #[``defect_probability, ``corrScale_mul, ``stability_small, ``bias_limit,
      ``defect_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
