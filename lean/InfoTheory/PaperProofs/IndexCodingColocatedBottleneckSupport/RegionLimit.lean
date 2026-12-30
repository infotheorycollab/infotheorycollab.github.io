import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Region
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupLimit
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

/-- Binary restriction preserves the limiting normalized rate when all
message alphabets approach one bit and the scaling tends to zero. -/
theorem limit_bound (hn : 0 < n) (C : ℕ → (model G).Code) {a b : ℕ → ℝ}
    (hp : ∀ k, 0 < a k) (ha : Tendsto a atTop (𝓝 0))
    (hm : ∀ i, Tendsto (fun k => a k * bits ((C k).X i)) atTop (𝓝 1))
    (hb : ∀ k, a k * bits (C k).B ≤ b k)
    {v : ℝ} (hv : Tendsto b atTop (𝓝 v)) (hv0 : 0 ≤ v) :
    indexCodingBroadcastRate G ≤ v := by
  by_contra! hc
  have hβ : 0 < indexCodingBroadcastRate G := hv0.trans_lt hc
  obtain ⟨s,hs,hs'⟩ := exists_between ((div_lt_one hβ).mpr hc)
  have hs0 : 0 < s := (div_nonneg hv0 hβ.le).trans_lt hs
  have hw : ∀ᶠ k in atTop, ∀ i, s < a k * bits ((C k).X i) :=
    eventually_all.mpr (fun i => (hm i).eventually (Ioi_mem_nhds hs'))
  have hl : Tendsto (fun k => indexCodingBroadcastRate G * (s-a k))
      atTop (𝓝 (indexCodingBroadcastRate G*s)) := by
    simpa using (ha.const_sub s).const_mul (indexCodingBroadcastRate G)
  have hd : indexCodingBroadcastRate G*s ≤ v := by
    apply le_of_tendsto_of_tendsto hl hv
    filter_upwards [hw,ha.eventually (Iio_mem_nhds hs0)] with k hk hk'
    have he : 1 ≤ s/a k := (le_div_iff₀ (hp k)).mpr (by simpa using (le_of_lt hk'))
    have hx (i) : s/a k ≤ log2 (Fintype.card ((C k).X i)) :=
      (div_le_iff₀ (hp k)).mpr (by rw [mul_comm]; exact (hk i).le)
    have hu := unequal_rate (G:=G) hn (C k).X (C k).enc
      (fun i x y heq hxy => (C k).valid (i,known G i)
        (mem_image.mpr ⟨i,mem_univ _,rfl⟩) x y heq
        (fun j hj => hxy j (mem_filter.mp hj).2)) he hx
    apply le_trans _ (hb k)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu (hp k).le)
    field_simp [(hp k).ne']
    <;> ring
  exact (not_le.mpr (by rw [mul_comm]; exact (div_lt_iff₀ hβ).mp hs)) hd

end Region

open Lean in
run_cmd do
  for n in #[``Region.limit_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
