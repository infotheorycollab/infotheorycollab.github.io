import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.RegionLimitAsymptotic
import InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Set Structure Global Filter Topology
open InfoTheory.Problems.MultiterminalSourceCoding

/-- The cited Zhang–Berger coding theorem for the fair binary source
(El Gamal–Kim, Lecture 14, Thm. 4, p. 14–27, with the closure taken).
This is an explicit premise, separate from the local rate calculation. -/
def ZBCoding : Prop :=
  ∀ u v d a b, caps u v d a b ∈ raw dHam Global.fair false →
    0 ≤ d ∧ 0 ≤ a ∧ 0 ≤ b ∧
    IsMDAchievable Global.fair binHamming binHamming binHamming u v d a b

def gains (d r : ℝ) : Set ℝ :=
  {x | ∃ u v a b, 0 ≤ d ∧ 0 ≤ a ∧ 0 ≤ b ∧
    IsMDAchievable Global.fair binHamming binHamming binHamming u v d a b ∧
    u+v ≤ 1-binaryEntropy d+r ∧ x = star d-(a+b)/2}

noncomputable def operationalGain (d r : ℝ) : ℝ := sSup (gains d r)

theorem gain_lower (hc : ZBCoding) {d r Δ : ℝ} {x : ℝ}
    (hx : x ∈ rates false d Δ) (h : x ≤ r) : Δ ≤ operationalGain d r := by
  obtain ⟨u,v,a,b,hc',ha,rfl⟩ := hx
  obtain ⟨hd,ha',hb',hmd⟩ := hc u v d a b hc'
  have hm : star d-(a+b)/2 ∈ gains d r :=
    ⟨u,v,a,b,hd,ha',hb',hmd,by linarith,rfl⟩
  have hbd : BddAbove (gains d r) := by
    refine ⟨star d,?_⟩
    rintro _ ⟨_,_,_,_,_,h₁,h₂,_,_,rfl⟩
    linarith
  exact le_trans (by linarith) (le_csSup hbd hm)

def LocalUpper (d : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ Δ in 𝓝[>] (0:ℝ), ∃ x ∈ rates false d Δ, x ≤ (K+ε)*Δ^2

theorem pos_local_upper {d : ℝ} (ha : Upper false d) : LocalUpper d := by
  intro ε hε
  filter_upwards [upper_mem ha hε] with Δ h
  exact ⟨_,h,by simp [gamma]⟩

/-- Operational bound in a form uniform in the multiplicative slack.
Only the size of the permitted neighborhood may depend on d. -/
theorem gain_square_root (hc : ZBCoding) {d : ℝ} (hu : LocalUpper d)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (1-ε)*Real.sqrt (r/K) ≤ operationalGain d r := by
  have hk := K_pos
  let η := ε*K
  have hη : 0 < η := mul_pos hε hk
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hu η hη)
  have hp := add_pos hk hη
  filter_upwards [Ioo_mem_nhdsGT (mul_pos (sq_pos_of_pos hδ) hp)] with r hr
  have hΔ := Real.sqrt_pos.mpr (div_pos hr.1 hp)
  have hΔ' : Real.sqrt (r/(K+η)) < δ := by
    rw [Real.sqrt_lt (div_nonneg hr.1.le hp.le) hδ.le]
    exact (div_lt_iff₀ hp).mpr hr.2
  obtain ⟨x,hx,h'⟩ := hh (show Real.sqrt (r/(K+η)) ∈ Ioo 0 δ from ⟨hΔ,hΔ'⟩)
  rw [Real.sq_sqrt (div_nonneg hr.1.le hp.le), mul_div_cancel₀ _ hp.ne'] at h'
  refine le_trans ?_ (gain_lower hc hx h')
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (div_nonneg hr.1.le hk.le), ← mul_div_assoc,
    div_le_div_iff₀ hk hp]
  have he : (1-ε)^2*(1+ε) ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hε'.le)]
  unfold η
  linarith [mul_le_mul_of_nonneg_right he (mul_nonneg hr.1.le hk.le)]

theorem gain_constant {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt (r/K) = q * Real.sqrt (Real.log 2*r) := by
  have hq := q_pos
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : r/K = q^2*(Real.log 2*r) := by unfold K; rw [one_div,div_inv_eq_mul]; ring
  rw [he, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.le]

run_cmd do
  for result in [``ZBCoding,``gains,``operationalGain,``gain_lower,``LocalUpper,``pos_local_upper,
      ``gain_square_root,``gain_constant] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
