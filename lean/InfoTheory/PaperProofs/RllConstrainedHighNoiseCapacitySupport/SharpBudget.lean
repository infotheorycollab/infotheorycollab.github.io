import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SharpLag

/-! A necessary inequality for every joint subsequential limit of the
scaled bias and hazard, including arbitrarily small positive loss slack. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter MeasureTheory Finset
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} [l.NeBot] {x Δ : ι → ℝ} {m : ι → ℕ}
  {μ : ι → ProbabilityMeasure Paths} (hs : ∀ i, ShiftStationary (μ i))
  {a b C J : ℝ} {F : ℝ → ℝ}

include hs in
lemma sharp_budget (hF : ShortProfile F J)
    (hx : Tendsto x l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < x i)
    (hm : Tendsto (fun i => (m i:ℝ)*x i) l (𝓝 0))
    (hleg : ∀ᶠ i in l, LegalPaths (μ i) ∧ MarkovOrder (μ i) (m i+1))
    (ha : Tendsto (fun i => (x i)⁻¹*(fromPaths (μ i) (hs i)).bias) l (𝓝 a))
    (hQ : Tendsto (fun i => (x i)⁻¹*contextQ (hs i) (m i)) l (𝓝 b))
    (hw : ∀ᶠ i in l, PairWitness (fromPaths (μ i) (hs i)) F ((x i)^3) (Δ i))
    (hC : 0 ≤ C) (hl : ∀ᶠ i in l, Δ i ≤ C*(x i)^5)
    {c B δ : ℝ} (hc : 0 < c) (hc' : b < c) (hb : 0 < B) (hd : 0 < δ) :
    J ≤ 1/(B*c)+c*(C-a^2/2+(B+1)*δ) := by
  obtain ⟨η,hη,hmod⟩ := hF.modulus hd
  let D := 2*(B+1)*C+(B+1)^2
  have ht := ((((hx.add ((((ha.pow 2).div_const 2).const_sub C).add
    ((hx.pow 2).const_mul D))).add_const ((B+1)*δ)).const_mul c).const_add (1/(B*c)))
  simp only [show (0:ℝ)^2 = 0 by norm_num,mul_zero,add_zero,zero_add] at ht
  apply ge_of_tendsto ht
  filter_upwards [hp,hleg,hw,hl,sharp_lag_limit hs hx hp hm hleg ha hQ hc hc' hη (B+1),
    hx.eventually (gt_mem_nhds zero_lt_one),
    (hx.const_mul c).eventually (gt_mem_nhds (by norm_num : c*0 < 1)),
    ((hx.pow 2).const_mul (B+1)).eventually (gt_mem_nhds
      (by norm_num : (B+1)*0^2 < 1/2))] with i hi hi' hw' hl' hr hu hcx hbx
  let K := ⌈B/x i⌉₊
  let S := fromPaths (μ i) (hs i)
  obtain ⟨hk,hk',hk''⟩ := short_cutoff hi (le_of_lt hu) hb
  have he (j : ℕ) (hj : j ∈ range K) : F ((1-c*x i)^(j+1)) ≤ F (S.r (j+1))+δ := by
    have h1 : 0 < 1-c*x i := sub_pos.mpr hcx
    apply hmod _ _ ⟨pow_nonneg h1.le _,pow_le_one₀ h1.le (by nlinarith)⟩
      ((stationary_lags S (fromPaths_legal _ (hs i) hi'.1)).2.2 _)
    apply hr
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show j+1 ≤ K from mem_range.mp hj))
      hi.le).trans hk''
  have h1 := hF.compare_sum hc hb hi hcx hk' S.r he
  have h2 := short_pair_bound hi hC hk hk'' (le_of_lt hbx) hw' hl'
  refine h1.trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact add_le_add (add_le_add le_rfl h2) (mul_le_mul_of_nonneg_right hk'' hd.le)


include hs in
theorem sharp_necessary (hF : ShortProfile F J)
    (hx : Tendsto x l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < x i)
    (hm : Tendsto (fun i => (m i:ℝ)*x i) l (𝓝 0))
    (hleg : ∀ᶠ i in l, LegalPaths (μ i) ∧ MarkovOrder (μ i) (m i+1))
    (ha : Tendsto (fun i => (x i)⁻¹*(fromPaths (μ i) (hs i)).bias) l (𝓝 a))
    (hQ : Tendsto (fun i => (x i)⁻¹*contextQ (hs i) (m i)) l (𝓝 b))
    (hw : ∀ᶠ i in l, PairWitness (fromPaths (μ i) (hs i)) F ((x i)^3) (Δ i))
    (hC : 0 ≤ C) (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Δ i ≤ (C+ε)*(x i)^5) :
    0 ≤ a ∧ 0 ≤ b ∧ b ≤ 2*a ∧ J ≤ b*(C-a^2/2) := by
  have ha' := ge_of_tendsto ha (show ∀ᶠ i in l, 0 ≤ (x i)⁻¹*(fromPaths (μ i) (hs i)).bias by
    filter_upwards [hleg,hp] with i hi hxi
    exact mul_nonneg (by positivity) (stationary_lags _ (fromPaths_legal _ (hs i) hi.1)).1)
  have hb' := ge_of_tendsto hQ (show ∀ᶠ i in l, 0 ≤ (x i)⁻¹*contextQ (hs i) (m i) by
    filter_upwards [hp] with i hi
    exact mul_nonneg (by positivity) ((historyRow (hs i) (altWord false (m i))).nonneg _))
  refine ⟨ha',hb',?_,?_⟩
  · have hz := hm.mul ha
    rw [zero_mul] at hz
    have hh := hQ.mul (hz.const_sub (1/2))
    rw [sub_zero] at hh
    suffices b*(1/2) ≤ a by linarith
    apply le_of_tendsto_of_tendsto hh ha
    filter_upwards [hp,hleg] with i hxi hi
    let S := fromPaths (μ i) (hs i)
    have he : m i*x i*((x i)⁻¹*S.bias) = m i*S.bias := by field_simp
    have hl' := (alternating_bounds (hs i) hi.1 (m i)).1
    unfold alternatingMass at hl'
    have hd := (stationary_lags S (fromPaths_legal _ (hs i) hi.1)).1
    have hA : 1/2-m i*S.bias ≤ (windowLaw (μ i) (m i+1)).pmf (altWord false (m i)) := by
      unfold S at *
      linarith only [hl',hd,context_one_mass (hs i) (m i)]
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hA
      ((historyRow (hs i) (altWord false (m i))).nonneg false)).trans
      (context_defect_mass (hs i) hi.1 (m i))) (by positivity)
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (((ht.const_add C).sub_const (a^2/2)).const_mul b)
  rw [add_zero] at hh
  apply ge_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with ε he
  have he' : 0 < ε := he
  have h := short_area_limit (a := b/2) (J := J) (C := C+ε-a^2/2+(b/2)^2/2)
    (by positivity) (by
      intro c B δ hc hc' hB hd
      rw [add_sub_cancel_right]
      exact sharp_budget hs hF hx hp hm hleg ha hQ hw (by positivity) (hl ε he') hc
        (by linarith) hB hd)
  rw [add_sub_cancel_right] at h
  linarith only [h]

end
run_cmd do
  for result in #[``sharp_budget, ``sharp_necessary] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
