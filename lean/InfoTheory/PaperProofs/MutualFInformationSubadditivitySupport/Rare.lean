import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Pair
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.First

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


theorem Valid.rare {G : (X → ℝ) → ℝ} (hg : Valid p G) (ha : Column p A)
    {L : ℝ} (h0 : G (fun _ => 1) = 0)
    (hd : HasDerivAt (fun u => G (path (shift A) u)) L 0) : G A ≤ L := by
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin,(path_pos (shift A)).filter_mono nhdsWithin_le_nhds]
    with u hu hv
  have hn : u < 0 := hu
  have e := hg (rare_cols ha hn hv) (two_pos _ _)
  rw [two_E, div_le_iff₀ (add_pos (neg_pos.mpr hn) one_pos),zero_mul] at e
  change -u*G A+1*G (path (shift A) u) ≤ 0 at e
  simp only [zero_add,path_zero,h0,sub_zero,smul_eq_mul,← div_eq_inv_mul]
  rw [le_div_iff_of_neg hn]
  linarith

theorem Binary.step1 (h : Binary f) (hx : Fintype.card X ≤ 4)
    (hf : Smooth f) (h1 : f 1 = 0) (ha : Column p A) : Valid p (K f p A) := by
  intro r L hl hr
  let G := fun B => r.E fun z => F f p B (L z)
  have hg : Valid p G := fun hu hq => h.columns hx hu hl hq hr
  have h0 : G (fun _ => 1) = 0 := by
    unfold G
    simp_rw [fun z => F_sym f p (fun _ => 1) (L z),fun z => F_one h1 (hl.col z).2,r.const]
  have he := hg.rare ha (L := r.E (fun z => T f p (L z) A)) h0 (by
    apply r.derivative (fun u z => F f p (path (shift A) u) (L z))
    intro z
    simp_rw [fun u => F_sym f p (path (shift A) u) (L z)]
    simpa using F_deriv hf (hl.col z) (shift_mean ha.2))
  unfold K
  rw [r.sub]
  exact sub_nonpos.mpr he

open Lean in
run_cmd do
  for n in #[``Valid.rare, ``Binary.step1] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
