import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.LogPack
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Scaling
variable {V K : ℕ} {N : MultiSourceDAG V K}

/-- Common padded edge alphabet, independent uniform source alphabets,
positive scales, and asymptotic fitness in the sense of Chan–Grant.
The finitely many decoding errors can equivalently be pooled. -/
def Fit (N : MultiSourceDAG V K) (r : ℝ) : Prop := 0 ≤ r ∧
  ∃ (F : ℕ → Code N) (c : ℕ → ℝ), (∀ n, 0 < c n) ∧
    Tendsto (fun n => (F n).probability) atTop (𝓝 0) ∧
    (∃ b ≤ (1:ℝ), Tendsto (fun n => c n * logb 2 (F n).b) atTop (𝓝 b)) ∧
    ∀ i, ∃ a ≥ r,
      Tendsto (fun n => c n * logb 2 (Fintype.card ((F n).A i))) atTop (𝓝 a)

/-- The scale is bounded for positive rates, even when the edge alphabet
has size one. Pick any source and use its integrality. -/
lemma scale_bound {a : ℝ} {c : ℕ → ℝ} {M : ℕ → ℕ} (ha : 0 < a)
    (hc : ∀ n, 0 < c n) (hm : ∀ n, 0 < M n)
    (h : Tendsto (fun n => c n * logb 2 (M n)) atTop (𝓝 a)) :
    ∀ᶠ n in atTop, c n ≤ a + 1 := by
  filter_upwards [h.eventually (lt_mem_nhds ha),
    h.eventually (gt_mem_nhds (lt_add_one a))] with n hp hq
  have hn : 2 ≤ M n := by
    by_contra! he
    have he' := hm n
    have : M n = 1 := by omega
    simp [this] at hp
  have h1 : 1 ≤ logb 2 (M n) := by
    rw [le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hm n),Real.rpow_one]
    exact_mod_cast hn
  exact (le_mul_of_one_le_right (hc n).le h1).trans hq.le

theorem fit_uniform [Nonempty (Fin K)] {r : ℝ} (h : Fit N r) (hr : 0 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ ξ > (0:ℝ), ∀ ε > (0:ℝ), ∃ (C : Code N) (c : ℝ),
      0 < c ∧ c ≤ B ∧ C.probability ≤ ε ∧ c * logb 2 C.b ≤ 1+ξ ∧
      ∀ i, r-ξ ≤ c * logb 2 (Fintype.card (C.A i)) := by
  obtain ⟨_,F,c,hc,hp,⟨b,hb,he⟩,hs⟩ := h
  obtain ⟨i⟩ := ‹Nonempty (Fin K)›
  obtain ⟨a,ha,hi⟩ := hs i
  have ha' := hr.trans_le ha
  have hbound := scale_bound (M:=fun n => Fintype.card ((F n).A i))
    ha' hc (fun _ => Fintype.card_pos) hi
  refine ⟨a+1,by positivity,fun ξ hξ ε hε => ?_⟩
  have hall : ∀ᶠ n in atTop, ∀ j, r-ξ ≤ c n * logb 2 (Fintype.card ((F n).A j)) := by
    apply eventually_all.mpr
    intro j
    obtain ⟨z,hz,hj⟩ := hs j
    exact (hj.eventually (lt_mem_nhds (show r-ξ < z by linarith))).mono fun _ ht => ht.le
  obtain ⟨n,hn,hpn,hen,hsn⟩ := (hbound.and ((hp.eventually (gt_mem_nhds hε)).and
    ((he.eventually (gt_mem_nhds (show b < 1+ξ by linarith))).and hall))).exists
  exact ⟨F n,c n,hc n,hn,hpn.le,hen.le,hsn⟩
end Scaling

open Lean in
run_cmd do
  for n in #[``Scaling.Fit, ``Scaling.scale_bound, ``Scaling.fit_uniform] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
