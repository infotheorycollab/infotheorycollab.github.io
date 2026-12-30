import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameMesh
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge

/-- The sum of two finite costs per test block, before adding the length index. -/
def realizable (p : Path) (T η Z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior),
    ∃ (α : Type) (_ : Fintype α) (P : ProbDist α)
      (Q : ∀ k, Guess α (frameSize p η j*k-frameSize p η j)) (f : α → Word (sites p T j)),
      avgEnergy hr hq P f + avgPenalty hr hq P Q f ≤ T*Z + ε

theorem frame_upper (p : Path) {T η Z ε : ℝ} (hT : 0 < T) (hη : 0 < η)
    (h : realizable p T η Z) (he : 0 < ε) :
    ∀ᶠ j in atTop, loss p j ≤ Z + log (2*exp 1*(4+2*√T/η))/T + ε := by
  let a := log (2*exp 1*(4+2*√T/η))
  let r := T*ε/4
  have hr : 0 < r := by unfold r; positivity
  have hl := ((expected_length p hT).mul_const (Z+a/T+ε)).eventually
    (lt_mem_nhds (show T*Z+a+2*r < T*(Z+a/T+ε) by
      rw [mul_add,mul_add,mul_div_cancel₀ _ hT.ne']
      unfold r
      nlinarith))
  have hb := p.bias.mono_right nhdsWithin_le_nhds
  filter_upwards [h r hr,hl,p.survival,p.bias.eventually self_mem_nhdsWithin,
    hb.eventually (gt_mem_nhds zero_lt_one),(physical_scales p).1.eventually (eventually_gt_atTop 0),
    (physical_scales p).2.eventually (eventually_gt_atTop 0),(sites_top p hT).eventually
      (eventually_gt_atTop 0),crop_negligible p hη hr,(variance_scale p hT).eventually
      (gt_mem_nhds (show T < 4*T by linarith))] with j hj ht hq hρ hρ' hw hm hn hc hv
  have hp : 0 < p.ρ j := hρ
  have hir : p.ρ j ∈ Interior := ⟨hp,hρ'⟩
  obtain ⟨α,_,P,Q,f,hc'⟩ := hj hir hq
  have hR : 0 < 2*√T*w p j := by positivity
  have hvar : (sites p T j:ℝ)*p.q j*(1-p.q j) ≤ (2*√T*w p j)^2 := by
    rw [mul_pow,mul_pow,sq_sqrt hT.le]
    norm_num
    exact ((div_lt_iff₀ (sq_pos_of_pos hw)).mp hv).le
  have hsize : 0 < (frameSize p η j:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hμ : 2+2*√T*w p j/(frameSize p η j:ℝ) ≤ 3+2*√T/η := by
    have ha : η*w p j ≤ (frameSize p η j:ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
    have ha' : 2*√T*w p j/(frameSize p η j:ℝ) ≤ 2*√T/η := by
      rw [div_le_div_iff₀ hsize hη]
      nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*√T by positivity)]
    linarith
  have hu := frame_loss hir hq hn P Q f hR hvar hμ
  rw [show 1+(3+2*√T/η) = 4+2*√T/η by ring] at hu
  have hd := sub_pos.mpr hq.2
  have hs : 1/M p j = (1-p.q j)^(1/5:ℝ)*(p.ρ j)^(12/5:ℝ) := (scales_exact hd hp).2.2.2.2
  rw [loss,← hs,div_le_iff₀ (by positivity),← div_eq_mul_one_div]
  have hq' := hq.1
  apply (mul_le_mul_iff_right₀ (show 0 < (sites p T j:ℝ)*p.q j by positivity)).mp
  rw [div_mul_eq_mul_div,mul_div_assoc] at ht
  exact le_trans hu (le_trans (by linarith only [hc',hc] : _ ≤ T*Z+a+2*r) ht.le)

run_cmd do
  for result in #[``frame_upper] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
