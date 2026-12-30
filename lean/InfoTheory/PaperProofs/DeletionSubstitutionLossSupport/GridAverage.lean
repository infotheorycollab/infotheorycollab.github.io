import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GridCharge
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankControl
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RawModulus
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n b m k R L : ℕ} [NeZero R] {δ s T B q u : ℝ}
noncomputable section

theorem grid_mean (P : ProbDist (Word n)) (hq : q ∈ Interior)
    (hd : 0 < δ) (hs : 0 < s) (ht : (b:ℝ)*δ = T) (hB : ((m:ℝ)+1)*s = B)
    (hn : n*q ≤ 2*b*(R:ℝ))
    (hl : (L:ℝ) ≤ (u^2*b/(1+b*((m:ℝ)+1)))*R)
    (hv : rawVariation hq P L ≤ 40000*u^2*(n*q)) :
    ∑ i, (P.prod (masks hq n)).pmf i * gridCharge δ s b m R L (extract i.2 i.1)
      ≤ 400000*T*B*u^2 := by
  let Q := P.prod (masks hq n)
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (NeZero.pos R)
  have he : ∑ i, Q.pmf i * (variation L (extract i.2 i.1):ℝ) = rawVariation hq P L := by
    rw [Fintype.sum_prod_type]
    simp only [Q,ProbDist.prod,mul_assoc,← Finset.mul_sum,rawVariation,avgVariation]
  have hp : 0 < 1+(b:ℝ)*((m:ℝ)+1) := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at hl
  have hh := hv.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have hh' : ∑ i, Q.pmf i * discrepancy b m L (extract i.2 i.1)
      ≤ 100000*u^2*b*R := by
    simp only [discrepancy,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,Q.sum_one,one_mul,he]
    nlinarith [show 0 ≤ u^2*b*R by positivity]
  let c := 4*δ*s*((m:ℝ)+1)/R
  change (∑ i, Q.pmf i * (c * discrepancy b m L (extract i.2 i.1))) ≤ _
  simp only [mul_left_comm (Q.pmf _) c,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hh' (show 0 ≤ c by unfold c; positivity)).trans_eq ?_
  rw [← ht,← hB]
  unfold c
  field_simp
  ring

theorem grid_average (p : Path) (hT : 2 ≤ T) (hd : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (hB : ((m:ℝ)+1)*s = B)
    (hu : 0 < u) (hu' : u^2 ≤ 1/2) (he : u^5 = s) :
    ∀ᶠ j in atTop, 0 < rankLag p T δ s b j ∧
      ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior) (P : ProbDist (Word (sites p T j))),
      blockLoss hr hq P ≤ 100*T →
      ∑ i, (P.prod (masks hq (sites p T j))).pmf i *
        gridCharge δ s b m (rankSites p T b j) (rankLag p T δ s b j) (extract i.2 i.1)
      ≤ 400000*T*B*u^2 := by
  have ht' : 0 < T := by linarith
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h; subst b; simp at ht; linarith)
  have hh := rankLag_limit p ht' hb ht hd hs
  filter_upwards [rankSites_estimate p ht' hb,rank_controls p ht' hb ht hd hs
    (show 0 < u^2*b/(1+b*((m:ℝ)+1)) by positivity),raw_eventually p hu hu' hT,
    (Quadratic.meshes p ht').2.1.eventually (eventually_gt_atTop 0),
    hh.eventually (lt_mem_nhds hs),hh.eventually (gt_mem_nhds (show s < 2*s by linarith))]
    with j h₁ h₂ h₃ hm hp hl
  have hv := (lt_div_iff₀ hm).mp hp
  rw [zero_mul] at hv
  refine ⟨Nat.cast_pos.mp hv,fun hr hq P hg => grid_mean P hq hd hs ht hB h₁.2.2 h₂.1
    (h₃ hr hq P _ ?_ hg)⟩
  rw [he]
  exact (div_lt_iff₀ hm).mp hl |>.le

end

run_cmd do
  for result in #[``grid_mean, ``grid_average] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
