import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ShrinkingPrefixRates
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ShrinkingShellAdjustment
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ShrinkingWeightScale
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.SpectrumProfile

/-! Inner shells for the square-root shrinking-radius argument. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set ReedMullerGeneralDmc
open scoped Topology

/-- Localize to a prefix subcube at the contact radius of the shifted
rate. Match inner four-weight layers to the ambient ball, or to the
ambient layer itself for a lattice-compatible target. -/
theorem reedMuller_shrinking_prefix_inner_shells {Φ : ℝ → ℝ}
    (hΦ : StrictMono Φ) {d r w : ℕ → ℕ} {q c : ℝ}
    (hCLT : ∀ a, Tendsto (fun m => standardizedBinomialCdf m a) atTop (𝓝 (Φ a)))
    (hcdf : ContinuousAt Φ (q-c)) (hR : Φ q ∈ Ioo 0 1) (hRc : Φ (q-c) ∈ Ioo 0 1)
    (hd : Tendsto d atTop atTop) (hr : ∀ᶠ i in atTop, r i ≤ d i)
    (hRate : Tendsto (fun i => binomialRate (d i) (r i)) atTop (𝓝 (Φ q)))
    (hw : ∀ i, 0 < w i) (hsmall : Tendsto (fun i => (w i:ℝ)/(2:ℝ)^(d i)) atTop (𝓝 0))
    (hscale : Tendsto (fun i => binaryLog ((2:ℝ)^(d i)/w i)/Real.sqrt (d i)) atTop (𝓝 c)) :
    let a := contactWeight (Φ (q-c))
    let p (i : ℕ) := shrinkingPrefixLength a (d i) (w i)
    let n (i : ℕ) := d i-p i
    let t (i : ℕ) := r i-p i
    Tendsto n atTop atTop ∧ Tendsto (fun i => binomialRate (n i) (t i)) atTop (𝓝 (Φ (q-c))) ∧
      ∃ v out : ℕ → ℕ, Tendsto (fun i => (v i:ℝ)/w i) atTop (𝓝 1) ∧
        (∀ᶠ i in atTop, reedMullerLatticeStep (n i) (t i) ∣ v i) ∧
        (∀ᶠ i in atTop, (v i:ℝ)/(2:ℝ)^(n i) ∈ Icc (a/4) a) ∧
        (∀ᶠ i in atTop, out i ≤ w i ∧
          (reedMullerLatticeStep (d i) (r i) ∣ w i → out i = w i) ∧
          weightCount (indexedReedMuller (n i) (t i)) (v i) ≤
            weightCount (indexedReedMuller (d i) (r i)) (out i)) := by
  classical
  let a := contactWeight (Φ (q-c))
  let p (i : ℕ) := shrinkingPrefixLength a (d i) (w i)
  let n (i : ℕ) := d i-p i
  let t (i : ℕ) := r i-p i
  have ha : a ∈ Ioo (0:ℝ) (1/2) := contactWeight_range hRc
  have ha₁ : a ∈ Ioc (0:ℝ) 1 := ⟨ha.1,ha.2.le.trans (by norm_num)⟩
  have hP : Tendsto p atTop atTop := shrinking_prefix_length_tendsto ha.1 hw hsmall
  have hPscale := shrinking_prefix_scaled_tendsto ha₁ hd hw hsmall hscale
  obtain ⟨hPR,hn,hInner⟩ := reedMuller_shrinking_prefix_rate hΦ hd hcdf hCLT hr hRate hPscale hR
  have hLat := reedMuller_lattice_of_rate_limit hd hr hR hRate
  have hErr := shrinking_correction_fraction_tendsto hd hw (log_radius_sublinear_of_sqrt_scale hd hscale)
  let E (i : ℕ) := 4/(2:ℝ)^(d i)+3/(2:ℝ)^((d i:ℝ)/7)
  have hAdmit : ∀ᶠ i in atTop, 3/(2:ℝ)^((d i:ℝ)/7) < (w i:ℝ)/(2:ℝ)^(d i) := by
    filter_upwards [hErr.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))] with i hi
    have hw₀ : 0 < (w i:ℝ) := by exact_mod_cast hw i
    have hh := (div_lt_one (by positivity : 0 < (w i:ℝ)/(2:ℝ)^(d i))).1 hi
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ 4/(2:ℝ)^(d i))).trans_lt hh
  let good (i v out : ℕ) : Prop :=
    4 ∣ v ∧ v ≤ out ∧ out ≤ w i ∧
      (reedMullerLatticeStep (d i) (r i) ∣ w i → out = w i) ∧
      ((w i-v:ℕ):ℝ)/(2:ℝ)^(d i) ≤ E i ∧
      weightCount (indexedReedMuller (n i) (t i)) v ≤
        weightCount (indexedReedMuller (d i) (r i)) out
  have hEx : ∀ᶠ i in atTop, ∃ v out, good i v out := by
    filter_upwards [hP.eventually_ge_atTop 2,hd.eventually_ge_atTop 100,hr,hPR,hLat,hAdmit]
      with i hp hm hr' hpR hlat hA
    have hn' : p i+n i = d i := by dsimp only [n, p] at *; omega
    have ht' : t i+p i = r i := by dsimp only [t, p] at *; omega
    have h := shrinking_shell_four_adjustment (p := p i) (n := n i) (r := t i) (w := w i)
      hp (by rwa [hn']) (by rwa [hn',ht']) (by rwa [hn'])
    rw [hn', ht'] at h
    exact h
  have choose_good (i : ℕ) : ∃ vo : ℕ × ℕ, (∃ v out, good i v out) → good i vo.1 vo.2 := by
    by_cases h : ∃ v out, good i v out
    · obtain ⟨v,out,h⟩ := h
      exact ⟨(v,out),fun _ => h⟩
    · exact ⟨(0,0),fun he => (h he).elim⟩
  choose vo hvo using choose_good
  let v (i : ℕ) := (vo i).1
  let out (i : ℕ) := (vo i).2
  have hGood : ∀ᶠ i in atTop, good i (v i) (out i) := hEx.mono hvo
  have hLoss : Tendsto (fun i => ((w i-v i:ℕ):ℝ)/w i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hErr
    · exact Eventually.of_forall fun i => by positivity
    · filter_upwards [hGood] with i hi
      have hw₀ : 0 < (w i:ℝ) := by exact_mod_cast hw i
      have hN : 0 < (2:ℝ)^(d i) := by positivity
      calc
        _ = (((w i-v i:ℕ):ℝ)/(2:ℝ)^(d i))/((w i:ℝ)/(2:ℝ)^(d i)) := by
          field_simp [hw₀.ne',hN.ne']
        _ ≤ _ := div_le_div_of_nonneg_right hi.2.2.2.2.1 (div_nonneg hw₀.le hN.le)
  have hRatio : Tendsto (fun i => (v i:ℝ)/w i) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hLoss
    simp only [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hGood] with i hi
    have hw₀ : 0 < (w i:ℝ) := by exact_mod_cast hw i
    rw [Nat.cast_sub (hi.2.1.trans hi.2.2.1)]
    field_simp [hw₀.ne'] <;> ring
  have htN : ∀ᶠ i in atTop, t i ≤ n i := hr.mono (fun i h => Nat.sub_le_sub_right h (p i))
  have hInnerLat := reedMuller_lattice_of_rate_limit hn htN hRc hInner
  have hvD : ∀ᶠ i in atTop, reedMullerLatticeStep (n i) (t i) ∣ v i := by
    filter_upwards [hGood,hInnerLat] with i hi h
    rw [h]
    split
    · exact (by decide : 2 ∣ 4).trans hi.1
    · exact hi.1
  have hRadius : ∀ᶠ i in atTop, (v i:ℝ)/(2:ℝ)^(n i) ∈ Icc (a/4) a := by
    filter_upwards [hGood,hsmall.eventually (eventually_le_nhds ha.1),
      hRatio.eventually (eventually_ge_nhds (by norm_num : (1/2:ℝ)<1))] with i hi hSmall hV
    have hw₀ : 0 < (w i:ℝ) := by exact_mod_cast hw i
    have hN : 0 < (2:ℝ)^(d i) := by positivity
    have hWindow := (shrinking_prefix_window ha₁ (hw i) ((div_le_iff₀ hN).1 hSmall)).2
    have hW₀ : 0 ≤ (w i:ℝ)/(2:ℝ)^(n i) := by positivity
    have hV₀ : 0 ≤ (v i:ℝ)/w i := by positivity
    have hV₁ : (v i:ℝ)/w i ≤ 1 := (div_le_one hw₀).2 (by exact_mod_cast hi.2.1.trans hi.2.2.1)
    have hEq : (v i:ℝ)/(2:ℝ)^(n i) = ((v i:ℝ)/w i)*((w i:ℝ)/(2:ℝ)^(n i)) := by
      field_simp [hw₀.ne']
    rw [hEq]
    constructor
    · calc
        a/4 = (1/2)*(a/2) := by ring
        _ ≤ _ := mul_le_mul hV hWindow.1.le (half_pos ha.1).le hV₀
    · exact (mul_le_of_le_one_left hW₀ hV₁).trans hWindow.2
  refine ⟨hn,hInner,v,out,hRatio,hvD,hRadius,?_⟩
  exact hGood.mono fun _ hi => ⟨hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.2⟩

open Lean in
run_cmd do
  for ax in ← collectAxioms ``reedMuller_shrinking_prefix_inner_shells do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in shrinking prefix inner shells"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
