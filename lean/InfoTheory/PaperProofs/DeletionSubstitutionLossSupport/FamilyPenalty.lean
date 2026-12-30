import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.SinglePenalty
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FamilyChanges
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ReplacementLimit
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real
noncomputable section

open MeasureTheory Topology Filter
open Bridge
open Observation (replacement_limit)
open Translation (avgPenalty bridgeGuess frameSize frame_ratio avgPenalty_info word_penalty knotError mask_coupling)
open Profile (Space)
variable {b m : ℕ} [NeZero b] {T δ s B η : ℝ}

theorem family_penalty (p : Path) (hT : 0 < T) (hδ : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (hB : ((m:ℝ)+1)*s = B) (hm : 1 ≤ m) (hη : 0 < η)
    (A : Space b m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior),
      let h := frameSize p η j
      avgPenalty hr hq (family p T s A j) (bridgeGuess (h:=h) hr hq id) id ≤
        Profile.alignment (Profile.bridge T (knotTime δ)) id δ s A +
        (η+2*√δ)*(T/s+T/(2*B)) + √T*T/B + ε := by
  have hB0 : 0 < B := by rw [← hB]; positivity
  let C := T/s + T/(2*B)
  let D := η+2*√δ
  let F (a : ℝ) := a+(D+5*a)*(C+a)+2*√T*(T/(2*B)+a)
  have hF : Continuous F := by unfold F; fun_prop
  have hf : F 0 = D*C + √T*T/B := by unfold F; ring
  have H : ∀ᶠ a : ℝ in 𝓝[>] 0, F a < D*C+√T*T/B+ε :=
    hF.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by rw [hf]; linarith))
  obtain ⟨a,hF',ha⟩ := (H.and self_mem_nhdsWithin).exists
  have hp : 0 < a := ha
  have hU (i : Fin b) : knotTime δ i ∈ Set.Icc 0 T :=
    ⟨by unfold knotTime; positivity, (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr i.isLt.le) hδ.le).trans_eq ht⟩
  filter_upwards [mask_coupling p hT (knotTime δ) hU hp,local_residual_eventually p hT ht hp,
    family_changes p hT hδ hs ht hB hm A hp,
    (frame_ratio p hη).eventually (gt_mem_nhds (lt_add_of_pos_right _ hp)),
    (replacement_limit p hT).eventually (gt_mem_nhds hp),
    (physical_scales p).1.eventually (eventually_gt_atTop 0), (jump_scale p).2,
    (p.bias.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with j hcou hloc hchg hrat hrep hw hc hh hr hq
  obtain ⟨M,hM,hE⟩ := hcou hq
  let L := family p T s A j
  let h := frameSize p η j
  let K := Profile.alignment (Profile.bridge T (knotTime δ)) id δ s A
  let c := jumpScale p j
  let X := fun x : Word (sites p T j) => c * (∑ i, changeAt x i)
  have he' : expectation L (excess c δ s A) ≤ T/(2*B)+a := hchg
  have hX : expectation L X ≤ C+a := by
    refine (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (total_changes c hδ hs ht A x) (L.nonneg x)).trans ?_
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,L.sum_one,one_mul]
    unfold expectation at he'
    unfold C
    linarith only [he']
  have hY (x) : 0 ≤ X x := mul_nonneg hc.1 (Finset.sum_nonneg fun i _ => (change_range x i).1)
  change avgPenalty hr hq L (bridgeGuess (h:=h) hr hq id) id ≤ K + D*C + √T*T/B + ε
  rw [avgPenalty_info]
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (word_penalty (A:=A) hr hh.le hq hw hT hδ.le hs ht hc.2 hU hM hE.le (hloc hq) x)
    (L.nonneg x)).trans ?_
  have hr' : (h:ℝ)/Bridge.w p j + 2*(a+(√δ+a)) ≤ D+5*a := by
    unfold h D
    linarith
  have hh' : 0 ≤ D + 5*a := by unfold D; positivity
  let N := (sites p T j:ℝ)*p.q j*(22*p.ρ j^4)
  let J := (h:ℝ)/Bridge.w p j+2*(a+(√δ+a))
  let err := fun x : Word (sites p T j) => excess c δ s A x
  have hJ : J * expectation L X ≤ (D+5*a)*(C+a) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hX hh')
    apply mul_le_mul_of_nonneg_right hr'
    exact Finset.sum_nonneg fun x _ => mul_nonneg (L.nonneg x) (hY x)
  have hN : N ≤ a := hrep.le
  change _ ≤ K + D*C + √T*T/B + ε
  have hsum :
      (∑ x, L.pmf x * (K+N+J*c*(∑ i, changeAt x i) + 2*√T * err x)) =
      K + N + J * expectation L X + (2*√T) * expectation L err := by
    simp_rw [mul_assoc J]
    change (∑ x, L.pmf x * (K+N+J*X x+(2*√T)*err x)) = _
    simp only [mul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,← Finset.sum_mul,L.sum_one,one_mul,one_mul]
    unfold expectation
    simp_rw [Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  change (∑ x, L.pmf x * (K+N+J*c*(∑ i, changeAt x i) + 2*√T * err x)) ≤ _
  rw [hsum]
  have hbound := mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 2*√T)
  change (2*√T) * expectation L err ≤ _ at hbound
  unfold F at hF'
  linarith only [hJ,hN,hbound,hF']

end

run_cmd do
  for result in #[``family_penalty] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
