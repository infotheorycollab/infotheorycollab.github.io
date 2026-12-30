import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RegionLimit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open IC Filter Topology
namespace Region
variable {n : ℕ} (G : IndexCodingInstance n) {h : Space (n+1)}

open Real in
/-- Apply the coset construction to an almost-entropic point directly,
retaining the broadcast-coordinate limit instead of rounding it to an
integer budget. Density is the published Chan–Yeung input. -/
theorem achieved (hn : 0 < n) (d : InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density (n+1)) (hf : h ∈ free G) :
    indexCodingBroadcastRate G ≤ costY h := by
  obtain ⟨hh,hs,htot,hdec⟩ := hf
  let I := model G
  have hi : before h univ = ∑ i, before h {i} := by simp [hs,htot]
  have hd (p) (hp : p ∈ I.demands) : after h (insert p.1 p.2) = after h p.2 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact hdec i
  obtain ⟨T,a,hp,ha,ht⟩ := d h hh
  choose C hc hu using fun k => I.finite_code (T k)
  let x (k : ℕ) := ∑ i, before (T k).rank {i}
  let u := ∑ i, before h {i}
  have hx : Tendsto (fun k => a k*x k) atTop (𝓝 u) :=
    sum_limit (x:=fun k i => before (T k).rank {i}) _ (fun i _ => ht _)
  have hx' (k) : 0 ≤ x k := by
    apply sum_nonneg
    intro i _
    unfold before Cosets.rank bits log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)) (Real.log_pos one_lt_two).le
  have he := overhead_limit hp hx' ha hx
  have hf := hx.sub (ht (lift univ))
  have hz : h (lift univ) = u := hi
  rw [hz,sub_self] at hf
  let y (k : ℕ) (p : Fin n × Finset (Fin n)) :=
    after (T k).rank (insert p.1 p.2) - after (T k).rank p.2
  have hy : Tendsto (fun k => a k * ∑ p ∈ I.demands, y k p) atTop (𝓝 0) := by
    have ht' (A) : Tendsto (fun k => a k * after (T k).rank A) atTop (𝓝 (after h A)) := by
      simp only [after,contract_apply,mul_sub]
      exact (ht _).sub (ht _)
    have hl : ∀ p ∈ I.demands, Tendsto (fun k => a k * y k p) atTop (𝓝 0) := by
      intro p hq
      have hl := (ht' (insert p.1 p.2)).sub (ht' p.2)
      rw [hd p hq,sub_self] at hl
      simpa only [y,mul_sub] using hl
    simpa using sum_limit (x:=y) (u:=fun _ => 0) I.demands hl
  have hv := (hf.add he).add ((ht {Fin.last n}).add hy)
  rw [zero_add,zero_add,add_zero] at hv
  have hy0 : 0 ≤ costY h := by
    have hp' := Known.almostEntropic_isPolymatroid hh
    exact hp'.1.ge.trans (hp'.2.1 _ _ (empty_subset _))
  refine limit_bound G hn C hp ha ?_ ?_ hv hy0
  · intro i
    simp_rw [hc]
    rw [← hs i]
    exact ht _
  intro k
  refine (mul_le_mul_of_nonneg_left (hu k) (hp k).le).trans_eq ?_
  simp only [x,y,before,mul_add,mul_sub]

end Region

open Lean in
run_cmd do
  for n in #[``Region.achieved] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
