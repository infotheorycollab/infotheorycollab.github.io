import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricSmoothBarrierWeight
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricObliqueComparison
import Mathlib.Topology.Order.IntermediateValue
import Lean.Util.CollectAxioms

/-! The generic symmetric oblique barrier with its smooth weight and
endpoint comparison proved from the smooth conformal chart input. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Metric Set
open scoped ContDiff

private theorem real_mem_closed_unit_disk {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ht

private theorem real_mem_open_unit_disk {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (t : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  exact abs_lt.mpr ht

/-- The real diameter of the symmetric chart covers the comparison
interval. The open interval lies in the open domain. -/
theorem symmetric_smooth_barrier_real_segment {Ω : Set ℂ}
    (C : SymmetricSmoothBarrierChart Ω) (h0 : (0 : ℂ) ∈ closure Ω) (h1 : (1 : ℂ) ∈ closure Ω) :
    (∀ t ∈ Ioo (0 : ℝ) 1, (t : ℂ) ∈ Ω) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ closure Ω) := by
  let X : ℝ → ℝ := fun t => (C.toDomain (t : ℂ)).re
  let a := (C.fromDomain 0).re
  let b := (C.fromDomain 1).re
  have hC : ContinuousOn X (Icc (-1 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      (C.toDomain_smooth.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun _ ht => real_mem_closed_unit_disk ht))
  have hcoord {z : ℂ} (hz : z ∈ closure Ω) : (C.fromDomain z).re ∈ Icc (-1 : ℝ) 1 := by
    have hw := mem_closedBall_zero_iff.mp (C.fromDomain_closed hz)
    exact abs_le.mp ((Complex.abs_re_le_norm _).trans hw)
  have ha := hcoord h0
  have hb := hcoord h1
  have haR : C.fromDomain 0 = (a : ℂ) := by
    have h := C.fromDomain_real (t := 0) (by simpa using h0)
    exact Complex.ext (by simp [a]) (by simpa using h)
  have hbR : C.fromDomain 1 = (b : ℂ) := by
    have h := C.fromDomain_real (t := 1) (by simpa using h1)
    exact Complex.ext (by simp [b]) (by simpa using h)
  have hXa : X a = 0 := by
    change (C.toDomain (a : ℂ)).re = 0
    rw [← haR, C.right_inverse h0, Complex.zero_re]
  have hXb : X b = 1 := by
    change (C.toDomain (b : ℂ)).re = 1
    rw [← hbR, C.right_inverse h1, Complex.one_re]
  have hOpen (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : (t : ℂ) ∈ Ω := by
    let l := min a b
    let r := max a b
    have habd : Icc l r ⊆ Icc (-1 : ℝ) 1 :=
      Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)
    have hC' := hC.mono habd
    have hex : t ∈ X '' Icc l r := by
      have hx : t ∈ uIcc (X a) (X b) := by
        rw [hXa,hXb,uIcc_of_le zero_le_one]
        exact ⟨ht.1.le,ht.2.le⟩
      exact intermediate_value_uIcc hC' hx
    obtain ⟨u,hu,huX⟩ := hex
    have hua : u ≠ a := by
      intro he
      rw [he,hXa] at huX
      exact ht.1.ne' huX.symm
    have hub : u ≠ b := by
      intro he
      rw [he,hXb] at huX
      exact ht.2.ne huX.symm
    have hul : l < u := lt_of_le_of_ne hu.1 (fun he => by
      rcases min_choice a b with hl | hl
      · exact hua (he.symm.trans hl)
      · exact hub (he.symm.trans hl))
    have hur : u < r := lt_of_le_of_ne hu.2 (fun he => by
      rcases max_choice a b with hr | hr
      · exact hua (he.trans hr)
      · exact hub (he.trans hr))
    have huI : u ∈ Ioo (-1 : ℝ) 1 :=
      ⟨(le_min ha.1 hb.1).trans_lt hul, hur.trans_le (max_le ha.2 hb.2)⟩
    have hUre := C.toDomain_real (real_mem_closed_unit_disk (habd hu))
    have hU : C.toDomain (u : ℂ) = (t : ℂ) := Complex.ext (by simpa using huX) (by simpa using hUre)
    exact hU ▸ C.toDomain_open (real_mem_open_unit_disk huI)
  refine ⟨hOpen, ?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with he | he
  · simpa [← he] using h0
  rcases eq_or_lt_of_le ht.2 with he' | he'
  · simpa [he'] using h1
  exact subset_closure (hOpen t ⟨he,he'⟩)

private theorem real_on_half_disk_closure {Ω : Set ℂ}
    (hsub : Ω ⊆ ball ((1/2 : ℝ) : ℂ) (1/2)) {z : ℂ} (hz : z ∈ closure Ω) :
    z.re ∈ Icc (0 : ℝ) 1 := by
  have hzC := closure_mono hsub hz
  rw [closure_ball _ (by norm_num : (1/2 : ℝ) ≠ 0)] at hzC
  have hAbs : |z.re-(1/2 : ℝ)| ≤ 1/2 := by
    have h := (Complex.abs_re_le_norm (z-((1/2 : ℝ) : ℂ))).trans
      (by simpa only [mem_closedBall, dist_eq_norm] using hzC)
    simpa only [Complex.sub_re, Complex.ofReal_re] using h
  obtain ⟨hlo,hhi⟩ := abs_le.mp hAbs
  exact ⟨by linarith, by linarith⟩

/-- The symmetric oblique analytic barrier on the half-disk domain.
The smooth disk chart and the smooth odd boundary coefficient are
explicit inputs. The canonical weight and every comparison are proved. -/
theorem symmetric_smooth_oblique_barrier {Ω : Set ℂ}
    (ho : IsOpen Ω) (C : SymmetricSmoothBarrierChart Ω)
    (hsub : Ω ⊆ ball ((1/2 : ℝ) : ℂ) (1/2) ∪ ({0,1} : Set ℂ))
    (h0 : (0 : ℂ) ∈ frontier Ω) (h1 : (1 : ℂ) ∈ frontier Ω)
    {p : ℝ} {κ : ℂ → ℝ} {H : ℂ → ℂ}
    (hκodd : ∀ z ∈ frontier Ω, κ (starRingEnd ℂ z) = -κ z)
    (hκsmooth : ContDiff ℝ ∞ (fun t : ℝ => κ (C.toDomain (fourier 1 (t : AddCircle (1 : ℝ))))))
    (hHd : DifferentiableOn ℂ H Ω) (hHc : ContinuousOn H (closure Ω)) (hH0 : H 0 = 0)
    (hHr : ∀ t ∈ Icc (0 : ℝ) 1, (H t).im = 0)
    (hH : ∀ z ∈ frontier Ω, 0 < z.im →
      (H z).im + (2*p-1)*κ z*(H z).re = (1-p)*κ z) :
    ∃ W : ℂ → ℂ,
      DifferentiableOn ℂ W Ω ∧ ContDiffOn ℝ ∞ W (closure Ω) ∧
      (∀ z ∈ closure Ω, W z ≠ 0) ∧ W 1 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (W (t : ℂ)).im = 0 ∧ 0 < (W (t : ℂ)).re) ∧
      (∀ z ∈ frontier Ω, Complex.arg (W z) = Real.arctan ((2*p-1)*κ z)) ∧
      ∀ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ Ω → ContinuousOn Ψ (closure Ω) → Ψ 0 = 0 →
        (∀ t ∈ Icc (0 : ℝ) 1, (Ψ t).im = 0) →
        (∀ z ∈ frontier Ω, 0 < z.im →
          (1-p)*κ z ≤ (Ψ z).im + (2*p-1)*κ z*(Ψ z).re) →
        (H 1).re ≤ (Ψ 1).re := by
  have h0C := frontier_subset_closure h0
  have h1C := frontier_subset_closure h1
  have hball : Ω ⊆ ball ((1/2 : ℝ) : ℂ) (1/2) := by
    rw [ho.frontier_eq] at h0 h1
    intro z hz
    rcases hsub hz with h | h
    · exact h
    · simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact (h0.2 hz).elim
      · exact (h1.2 hz).elim
  obtain ⟨hi,hc⟩ := symmetric_smooth_barrier_real_segment C h0C h1C
  obtain ⟨W,hWd,hWc,hWn,hW1,hWr,hWarg,hWb⟩ := symmetric_smooth_barrier_weight C h1C p κ hκodd hκsmooth
  refine ⟨W,hWd,hWc,hWn,hW1,fun t ht => hWr t (hc t ht),hWarg,?_⟩
  intro Ψ hΨd hΨc hΨ0 hΨr hΨ
  exact symmetric_oblique_compare ho (isBounded_ball.subset hball) hi hc
    (fun _ hz _ => real_on_half_disk_closure hball hz) hWd hWc.continuousOn hW1
    (fun t ht => (hWr t (hc t ht)).1) (fun z hz _ => hWb z hz)
    hHd hHc hH0 hHr hH hΨd hΨc hΨ0 hΨr hΨ

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_smooth_barrier_real_segment, ``symmetric_smooth_oblique_barrier] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
