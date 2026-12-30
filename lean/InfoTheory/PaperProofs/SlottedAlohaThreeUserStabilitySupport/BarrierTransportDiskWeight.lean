import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierSmoothDiskWeight

/-! Transport the canonical weight from the closed disk to a symmetric
domain and record its positive scalar relation to the coefficient. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Metric Set

theorem barrier_transport_disk_weight {Ω : Set ℂ} {f g c : ℂ → ℂ} {a : ℝ}
    (hg : DifferentiableOn ℂ g Ω) (hgc : ContinuousOn g (closure Ω))
    (hgm : MapsTo g Ω (ball 0 1)) (hgC : MapsTo g (closure Ω) (closedBall 0 1))
    (hgb : MapsTo g (frontier Ω) (sphere 0 1))
    (hfb : MapsTo f (sphere 0 1) (frontier Ω)) (hInv : RightInvOn g f (closure Ω))
    (hfSym : ∀ w ∈ sphere (0 : ℂ) 1, f (starRingEnd ℂ w) = starRingEnd ℂ (f w))
    (hcSym : ∀ z ∈ frontier Ω, c (starRingEnd ℂ z) = starRingEnd ℂ (c z))
    (hcPos : ∀ z ∈ frontier Ω, 0 < (c z).re)
    (hgr : ∀ t : ℝ, (t : ℂ) ∈ closure Ω → (g t).im = 0)
    (ha : (a : ℂ) ∈ closure Ω)
    (hphase : ContDiff ℝ 2 (fun t : ℝ =>
      (Complex.arg (c (f (fourier 1 (t : AddCircle (1 : ℝ))))) : ℂ))) :
    ∃ W : ℂ → ℂ,
      DifferentiableOn ℂ W Ω ∧ ContinuousOn W (closure Ω) ∧
      (∀ z ∈ closure Ω, W z ≠ 0) ∧ W a = 1 ∧
      (∀ t : ℝ, (t : ℂ) ∈ closure Ω → ∃ s : ℝ, 0 < s ∧ W t = s) ∧
      (∀ z ∈ frontier Ω, ∃ s : ℝ, 0 < s ∧ W z = (s : ℂ) * c z) := by
  let β : ℂ → ℝ := fun w => Complex.arg (c (f w))
  have hβ (w : ℂ) (hw : ‖w‖ = 1) : β (starRingEnd ℂ w) = -β w := by
    have hws : w ∈ sphere (0 : ℂ) 1 := by simpa only [mem_sphere, dist_zero_right] using hw
    have hfw := hfb hws
    have hc := hcPos (f w) hfw
    have hp := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hc)
    have hnot : Complex.arg (c (f w)) ≠ Real.pi := by
      intro he
      rw [he, abs_of_pos Real.pi_pos] at hp
      linarith [Real.pi_pos]
    change Complex.arg (c (f (starRingEnd ℂ w))) = -Complex.arg (c (f w))
    rw [hfSym w hws, hcSym (f w) hfw, Complex.arg_conj, if_neg hnot]
  obtain ⟨w, hwc, hwd, hwne, hwa, hwr, hwb⟩ :=
    disk_barrier_weight_of_smooth_phase β hβ hphase (g a).re
  let W := fun z => w (g z)
  have hreal (t : ℝ) (ht : (t : ℂ) ∈ closure Ω) : g t = ((g t).re : ℂ) :=
    Complex.ext (by simp) (by simpa using hgr t ht)
  refine ⟨W, hwd.comp hg hgm, hwc.comp hgc hgC, fun z _ => hwne (g z), ?_, ?_, ?_⟩
  · exact (congrArg w (hreal a ha)).trans hwa
  · intro t ht
    obtain ⟨s, hs, he⟩ := hwr (g t).re
    exact ⟨s, hs, (congrArg w (hreal t ht)).trans he⟩
  · intro z hz
    have hzs := hgb hz
    have hzN : ‖g z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hzs
    have hfc : f (g z) = z := hInv (frontier_subset_closure hz)
    have hc0 : c z ≠ 0 := by
      intro h
      simpa [h] using hcPos z hz
    have hn : 0 < ‖c z‖ := norm_pos_iff.mpr hc0
    have hexp : Complex.exp (Complex.arg (c z) * Complex.I) = c z / (‖c z‖ : ℂ) :=
      (eq_div_iff (ofReal_ne_zero.mpr hn.ne')).2
        (by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I (c z))
    obtain ⟨s, hs, hsw⟩ := hwb (g z) hzN
    refine ⟨s / ‖c z‖, div_pos hs hn, ?_⟩
    change w (g z) = ((s / ‖c z‖ : ℝ) : ℂ) * c z
    rw [hsw]
    dsimp only [β]
    rw [hfc, hexp, ofReal_div]
    ring

open Lean Elab Command in
run_cmd do
  let n := ``barrier_transport_disk_weight
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
