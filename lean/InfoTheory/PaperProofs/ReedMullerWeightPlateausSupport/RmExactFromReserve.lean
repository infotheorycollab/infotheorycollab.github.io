import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.RmAnnular
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReservePrefixes

/-! The asymptotic lower bound supplied by an exact-weight reserve injection. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set ReedMullerGeneralDmc
open scoped Topology

/-- Number of words in the annulus on a fixed-codimension main block. -/
noncomputable def prefixAnnularCount (m r t : ℕ) (x y : ℝ) : ℕ :=
  rmLowWeightCount (m-t) (r-t) ⌊y*(2:ℝ)^(m-t)⌋₊ -
    rmLowWeightCount (m-t) (r-t) ⌊x*(2:ℝ)^(m-t)⌋₊

theorem binaryLog_mono_natCount {a b : ℕ} (h : a ≤ b) :
    binaryLog (a:ℝ) ≤ binaryLog (b:ℝ) := by
  by_cases ha : a = 0
  · subst a
    unfold binaryLog
    rw [Nat.cast_zero,Real.log_zero,zero_div]
    exact div_nonneg (Real.log_natCast_nonneg b) (Real.log_nonneg (by norm_num))
  · exact binaryLog_mono (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast h)

private theorem fixed_prefix_product_exponent
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {r : ℕ → ℕ} {R x y : ℝ} (hR : R ∈ Ioo 0 1)
    (hr : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R))
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1/2) (t L : ℕ) :
    Tendsto (fun m => binaryLog (((prefixAnnularCount m (r m) t x y)^L:ℕ):ℝ)/(2:ℝ)^m)
      atTop (𝓝 ((L:ℝ)/(2:ℝ)^t*spectrumProfile R y)) := by
  have h := (reedMuller_prefix_annular_count_limit hQ2 hPublished hR hr hx hxy hy t).const_mul
    ((L:ℝ)/(2:ℝ)^t)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop t] with m hm
  let C := prefixAnnularCount m (r m) t x y
  change (L:ℝ)/(2:ℝ)^t*(binaryLog (C:ℝ)/(2:ℝ)^(m-t)) =
    binaryLog ((C^L:ℕ):ℝ)/(2:ℝ)^m
  have hlog : binaryLog ((C^L:ℕ):ℝ) = (L:ℝ)*binaryLog (C:ℝ) := by
    rw [Nat.cast_pow]
    unfold binaryLog
    rw [Real.log_pow,mul_div_assoc]
  rw [hlog, ← show (2:ℝ)^t*(2:ℝ)^(m-t) = (2:ℝ)^m by rw [← pow_add,Nat.add_comm t,Nat.sub_add_cancel hm]]
  field_simp

/-- If the prefix construction injects all its independent annular
choices into the target shell for each fixed reserve size, then the
exact-shell exponent has the required asymptotic lower bound. -/
theorem reedMuller_exact_exponent_eventually_ge_of_annular_injection
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {r w : ℕ → ℕ} {R x : ℝ} (hR : R ∈ Ioo 0 1) (hx : x ∈ Ioc 0 (1/2))
    (hr : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R))
    (hfinite : ∀ s ≥ 4, 1/(2:ℝ)^s < x →
      ∃ L : ℕ, L+9*2^s=(2^s-1)^2 ∧ ∀ᶠ m in atTop,
        (prefixAnnularCount m (r m) (s+s) (x-1/(2:ℝ)^s) x)^L ≤
          weightCount (indexedReedMuller m (r m)) (w m)) :
    ∀ δ > 0, ∀ᶠ m in atTop, spectrumProfile R x - δ <
      binaryLog (weightCount (indexedReedMuller m (r m)) (w m))/(2:ℝ)^m := by
  intro δ hδ
  let ε (s : ℕ) := 1/(2:ℝ)^s
  let P := spectrumProfile R x
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hc : Continuous mainBlockFraction := by
    unfold mainBlockFraction
    fun_prop
  have hP : Tendsto (fun s => mainBlockFraction (ε s)*P) atTop (𝓝 P) := by
    simpa [mainBlockFraction,Function.comp_apply] using
      (((hc.continuousAt (x := (0:ℝ))).tendsto.comp hε).mul_const P)
  have hchoose : ∀ᶠ s : ℕ in atTop, 4 ≤ s ∧ ε s < x ∧ P-δ < mainBlockFraction (ε s)*P := by
    filter_upwards [eventually_ge_atTop (4:ℕ),hε.eventually (eventually_lt_nhds hx.1),
      hP.eventually (eventually_gt_nhds (sub_lt_self P hδ))] with s hs he hp
    exact ⟨hs,he,hp⟩
  obtain ⟨s,hs,hεx,hPB⟩ := hchoose.exists
  obtain ⟨L,hL,hF⟩ := hfinite s hs hεx
  have hε₀ : 0 < ε s := by dsimp [ε]; positivity
  have hprod := fixed_prefix_product_exponent hQ2 hPublished hR hr (sub_pos.2 hεx)
    (sub_lt_self x hε₀) hx.2 (s+s) L
  have hB : (L:ℝ)/(2:ℝ)^(s+s) = mainBlockFraction (ε s) := by
    rw [pow_add, ← pow_two]
    exact mainBlockFraction_eq_card_ratio hL
  rw [hB] at hprod
  filter_upwards [hF,hprod.eventually (eventually_gt_nhds hPB)] with m hm hml
  exact hml.trans_le (div_le_div_of_nonneg_right (binaryLog_mono_natCount hm) (by positivity))

open Lean in
run_cmd do
  for name in #[``binaryLog_mono_natCount, ``reedMuller_exact_exponent_eventually_ge_of_annular_injection] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
