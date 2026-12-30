import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortWindow
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortLagLimit

/-! A necessary inequality for any normalized loss upper bound
along a short-memory subfamily of converging scaled bias. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter MeasureTheory Finset
open scoped Topology
noncomputable section

lemma short_cutoff {x B : ℝ} (hx : 0 < x) (hu : x ≤ 1) (hb : 0 < B) :
    1 ≤ ⌈B/x⌉₊ ∧ B ≤ (⌈B/x⌉₊:ℝ)*x ∧ (⌈B/x⌉₊:ℝ)*x ≤ B+1 := by
  have h := (div_le_iff₀ hx).mp (Nat.le_ceil (B/x))
  have h' := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ B/x)).le hx.le
  rw [add_mul,div_mul_cancel₀ _ hx.ne',one_mul] at h'
  exact ⟨Nat.ceil_pos.mpr (by positivity),h,by linarith⟩

variable {ι : Type*} {l : Filter ι} [l.NeBot] {x Δ : ι → ℝ} {m : ι → ℕ}
  {μ : ι → ProbabilityMeasure Paths} (hs : ∀ i, ShiftStationary (μ i))
  {a C J : ℝ} {F : ℝ → ℝ}

include hs in
theorem short_budget (hF : ShortProfile F J)
    (hx : Tendsto x l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < x i)
    (hm : Tendsto (fun i => (m i:ℝ)*x i) l (𝓝 0))
    (hleg : ∀ᶠ i in l, LegalPaths (μ i) ∧ MarkovOrder (μ i) (m i+1))
    (ha : Tendsto (fun i => (x i)⁻¹*(fromPaths (μ i) (hs i)).bias) l (𝓝 a))
    (hw : ∀ᶠ i in l, PairWitness (fromPaths (μ i) (hs i)) F ((x i)^3) (Δ i))
    (hC : 0 ≤ C) (hl : ∀ᶠ i in l, Δ i ≤ C*(x i)^5)
    {c B δ : ℝ} (hc : 0 < c) (hc' : 2*a < c) (hb : 0 < B) (hd : 0 < δ) :
    J ≤ 1/(B*c)+c*(C-a^2/2+(B+1)*δ) := by
  obtain ⟨η,hη,hmod⟩ := hF.modulus hd
  let D := 2*(B+1)*C+(B+1)^2
  have ht := ((((hx.add ((((ha.pow 2).div_const 2).const_sub C).add
    ((hx.pow 2).const_mul D))).add_const ((B+1)*δ)).const_mul c).const_add (1/(B*c)))
  simp only [show (0:ℝ)^2 = 0 by norm_num,mul_zero,add_zero,zero_add] at ht
  apply ge_of_tendsto ht
  filter_upwards [hp,hleg,hw,hl,short_lag_limit hs hx hp hm hleg ha hc hc' hη (B+1),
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
      ((stationary_lags S (fromPaths_legal _ _ hi'.1)).2.2 _)
    apply hr
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show j+1 ≤ K from mem_range.mp hj))
      hi.le).trans hk''
  have h1 := hF.compare_sum hc hb hi hcx hk' S.r he
  have h2 := short_pair_bound hi hC hk hk'' (le_of_lt hbx) hw' hl'
  refine h1.trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact add_le_add (add_le_add le_rfl h2) (mul_le_mul_of_nonneg_right hk'' hd.le)

end
run_cmd do
  for result in #[``short_cutoff, ``short_budget] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
