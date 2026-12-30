import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedWindowRates

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


lemma split_point {p r : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (hr : 0 ≤ r) :
    ∃ x ∈ Ioc (0:ℝ) (1/2), ∃ β ∈ Ioc (0:ℝ) 1,
      β*x = p ∧ (1-β)*r + β*c x = envelope r p := by
  by_cases h : p < corner r
  · have hx : corner r ∈ Ioc (0:ℝ) (1/2) := ⟨hp.1.trans h,corner_half hr⟩
    refine ⟨corner r,hx,p/corner r,⟨div_pos hp.1 hx.1,(div_le_one hx.1).mpr h.le⟩,
      div_mul_cancel₀ p hx.1.ne',?_⟩
    rw [← tangent_self (corner r),tangent,threshold_corner,envelope,ite_eq_left h]
    have := hx.1
    field_simp
    ring
  · exact ⟨p,⟨hp.1,hp.2.le⟩,1,⟨zero_lt_one,le_rfl⟩,one_mul _,
      by simp [envelope,h]⟩

/-- Uniform tradeoff, even if the inner rate is large on some subsequence. -/
theorem tradeoff (D : ∀ N, Concat N) {p r : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (D N).inner ≤ r+ε/2 → ∀ L, 0 < L → (D N).listed p L →
      (D N).binary - (D N).listRate L ≤ envelope r p + ε := by
  obtain ⟨x,hx,β,hb,he,hE⟩ := split_point hp hr
  filter_upwards [window_asymptotic D hx hb he (r+ε/2) (half_pos hε)] with N hN
  intro hi L hl hh
  have h := hN hi L hl hh
  rw [← hE]
  nlinarith [mul_pos hb.1 hε]

/-- A fixed excess forces exponentially large worst-case lists. -/
theorem exponential (D : ∀ N, Concat N) {p r : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (hr : 0 ≤ r) (ht : Tendsto (fun N => (D N).inner) atTop (𝓝 r))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, envelope r p + ε ≤ (D N).binary →
      ∀ L, 0 < L → (D N).listed p L →
      exp ((ε/2)*(N*((D N).m*log 2))) ≤ (L:ℝ) := by
  filter_upwards [tradeoff D hp hr (half_pos hε),ht.eventually
    (gt_mem_nhds (show r < r+ε/2/2 by linarith)),eventually_gt_atTop 0] with N hh hi hn
  intro h L hl hb
  have hm := (D N).hm
  have := ln2
  rw [← le_log_iff_exp_le (by positivity),← le_div_iff₀ (by positivity)]
  change ε/2 ≤ (D N).listRate L
  linarith [hh hi.le L hl hb]

theorem threshold_necessary (D : ∀ N, Concat N) {p : ℝ}
    (hp : p ∈ Ioo (0:ℝ) (1/2)) {L : ℕ → ℕ} (hL : ∀ N, 0 < L N)
    (hl : ∀ N, (D N).listed p (L N))
    (hc : Tendsto (fun N => (D N).binary) atTop (𝓝 (c p)))
    (hs : Tendsto (fun N => (D N).listRate (L N)) atTop (𝓝 0)) :
    ∀ r : ℝ, r < threshold p → ∀ᶠ N in atTop, r < (D N).inner := by
  intro r hr
  by_cases h : 0 ≤ r
  · have he := below_envelope hp h (lt_of_not_ge (fun ht =>
      hr.not_ge ((corner_le_iff ⟨hp.1,hp.2.le⟩).mp ht)))
    let δ := (c p-envelope r p)/2
    have hd : 0 < δ := by unfold δ; linarith
    have ht : envelope r p + δ < c p - 0 := by unfold δ; linarith
    filter_upwards [tradeoff D hp h hd,(hc.sub hs).eventually (lt_mem_nhds ht)] with N hh hN
    by_contra! hbad
    exact hN.not_ge (hh (by linarith) (L N) (hL N) (hl N))
  · filter_upwards with N
    have := ln2
    exact (lt_of_not_ge h).trans_le (div_nonneg
      (log_nonneg (by exact_mod_cast (D N).hq)) (by positivity))


open Lean in
run_cmd do
  for n in #[``split_point, ``tradeoff, ``exponential, ``threshold_necessary] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
