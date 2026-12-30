import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Bands
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Parameters
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Projection
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Phase

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Metric Real
open scoped RealInnerProductSpace

variable {s : ℝ}

def Retains (n : ℕ) (s p : ℝ) :=
  ∃ S : Finset (E n), (∀ x ∈ S, ‖x‖ ≤ 1) ∧ Sep (shrink n*s) (S:Set (E n)) ∧
    p * M n s ≤ (S.card:ℝ)

theorem retain_middle (m : ℕ) (hs : 0 < s) (hu : s < 1) :
    Retains (m+2) s (middle (m+2) s) := by
  let n := m+2
  have hn : 2 ≤ n := by unfold n; omega
  obtain ⟨S,hS,hsep,hcard⟩ := count_max (isCompact_sphere (0:H n) 1) hs
  have hunit : ∀ p ∈ S, ‖p‖ = 1 := fun p h => by simpa using hS h
  obtain ⟨hw,hwu⟩ := width_range hn hs hu
  obtain ⟨u,hu',T,hT,hc,hall⟩ := choose_equator (m:=m) hw hwu S hunit
  obtain ⟨f,hf⟩ := align_unit u hu'
  have hp := mul_pos (shrink_pos hn) hs
  have he (x) (hx : x ∈ T) (y) (hy : y ∈ T) (hne : x ≠ y) :
      2*(shrink n*s) ≤ dist (f x).snd (f y).snd := by
    apply same_band (s:=s) _ hs _ (width_identity hn s).le
    · rw [f.isometry.dist_eq]
      exact hsep (hT hx) (hT hy) hne
    · rw [hf,hf]
      exact (abs_sub _ _).trans (by linarith [hall x hx,hall y hy])
  obtain ⟨Q,hQ,hq,heq⟩ := project_many T f hp (fun x hx => hunit x (hT hx)) he
  refine ⟨Q,hQ,hq,?_⟩
  rw [heq]
  rw [hcard] at hc
  simpa only [middle,show m+2-2=m by omega, M,n] using hc

theorem retain_bands (m : ℕ) (hs : 0 < s) (hu : s < 1) :
    Retains (m+2) s (bands (m+2)) := by
  let n := m+2
  have hn : 2 ≤ n := by unfold n; omega
  obtain ⟨S,hS,hsep,hcard⟩ := count_max (isCompact_sphere (0:H n) 1) hs
  have hunit : ∀ p ∈ S, ‖p‖ = 1 := fun p h => by simpa using hS h
  obtain ⟨hl,hlu,hz⟩ := latitude_range hn
  obtain ⟨u,hu',T,hT,hc,hall⟩ := choose_cap (m:=m) hl hlu S hunit
  have hq : (1:ℝ)/4 * S.card ≤ T.card := by
    apply le_trans _ hc
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hp : 0 < Z n := wallis_pos _
    apply (le_div_iff₀ hp).2
    change 4*latitude (m+2) < Z (m+2) at hz
    unfold n
    linarith [(body_bounds m hl hlu).1]
  let w := 2*width n s
  let a := shrink n*s
  have hw : 0 < w := mul_pos two_pos (width_range hn hs hu).1
  have ha : 0 < a := mul_pos (shrink_pos hn) hs
  let P := w + 2*a/latitude n
  have hP : w ≤ P := le_add_of_nonneg_right (by positivity)
  obtain ⟨f,hf⟩ := align_unit u hu'
  obtain ⟨V,hV,hv,hd⟩ := periodic_selection T (fun x => (f x).fst) (hw.trans_le hP) hw hP
  have hnorm (x) (hx : x ∈ V) : ‖f x‖ = 1 := (f.norm_map _).trans (hunit _ (hT (hV hx)))
  have hheight (x) (hx : x ∈ V) : latitude n ≤ (f x).fst := by
    rw [hf]; exact (hall x (hV hx)).le
  have he (x) (hx : x ∈ V) (y) (hy : y ∈ V) (hne : x ≠ y) :
      2*a ≤ dist (f x).snd (f y).snd := by
    rcases hd x hx y hy with h|h
    · apply same_band _ hs h (width_identity hn s).le
      rw [f.isometry.dist_eq]
      exact hsep (hT (hV hx)) (hT (hV hy)) hne
    · apply gap_separation (hnorm x hx) (hnorm y hy) (hheight _ hx) (hheight _ hy) hl
      rw [← div_le_iff₀' hl]
      unfold P at h
      linarith
  obtain ⟨Q,hQ,hqq,heq⟩ := project_many V f ha (fun x hx => hunit _ (hT (hV hx))) he
  refine ⟨Q,hQ,hqq,?_⟩
  have hh := (mul_le_mul_of_nonneg_left hq (div_pos hw (hw.trans_le hP)).le).trans hv
  rw [← mul_assoc, hcard] at hh
  have hid : w/P*(1/4) = bands n := band_fraction hn hs
  rw [hid, ← heq] at hh
  exact hh

theorem retain (m : ℕ) (hs : 0 < s) (hu : s < 1) :
    Retains (m+2) s (retention (m+2) s) := by
  unfold retention
  rcases le_total (bands (m+2)) (middle (m+2) s) with h|h
  · rw [max_eq_right h]; exact retain_middle m hs hu
  · rw [max_eq_left h]; exact retain_bands m hs hu

open Lean in
run_cmd do
  for result in [``retain_middle, ``retain_bands, ``retain] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
