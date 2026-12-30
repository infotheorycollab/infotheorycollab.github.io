import Mathlib.Analysis.Analytic.IsolatedZeros
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RegisterLift

/-! Identity of analytic pressure after suffix padding, by lifting the positive eigenvector on the real axis. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Context

variable {L : ℕ}

def paddedPressure (h : 7*L ≤ n) (z : ℂ) := blockPressure n z (defect (lifted h z))

theorem lift_energy (hl : 6 ≤ L) (h : 7*L ≤ n) {z : ℂ} (hz : ‖z‖ * n ≤ 7/100000000) :
    energy (defect (lifted h z)) ≤ (1/32:ℝ)^2 := by
  have hh := small_lift hl h hz
  have he := small_mix hh hh (by norm_num : ‖(0:ℂ)‖ < 2)
  have ht (v : Word n → ℂ) : mix v v 0 = v := by funext x; simp [mix]
  rw [ht] at he
  exact he

theorem lift_real (hl : 6 ≤ L) (h : 7*L ≤ n) {d : ℝ} (hd : 0 ≤ d)
    (hz : d * n ≤ 7/100000000) : paddedPressure h d = finitePressure L d := by
  have hm : 0 < 7*L := by omega
  have hp (i : Word (7*L)) (a : Bool) : 0 < base (V L d) i a := by unfold base; positivity
  obtain ⟨t,r,ht,hr,he⟩ := perron_positive _ (transition_nonneg shift hp) _ hm
    (positive_power (shift_memory hm) hp)
  have hn : (L:ℝ) ≤ n := by exact_mod_cast (show L ≤ n by omega)
  have hu : d ≤ (1/10000000:ℝ)/L := by
    rw [le_div_iff₀ (by positivity : 0 < (L:ℝ))]
    linarith [mul_le_mul_of_nonneg_left hn hd]
  have hh : lifted h d = fun x => ((V L d ∘ suffix h) x : ℂ) := by
    funext x
    simp only [lifted,V,Function.comp_apply,real_potential]
  have ha := lift_energy hl h (z := d) (by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd])
  rw [hh] at ha
  rw [paddedPressure,hh,real_match hl hd hu ht hr he]
  exact pressure_match (by omega) ha ht (fun i => hr (suffix h i)) (suffix_perron h he)

theorem lift_equiv (hl : 6 ≤ L) (h : 7*L ≤ n) {z : ℂ} (hz : ‖z‖ * n < 7/100000000) :
    paddedPressure h z = finitePressure L z := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let R : ℝ := (7/100000000)/n
  have hr : 0 < R := by unfold R; positivity
  let S := Metric.ball (0:ℂ) R
  have hs (w : ℂ) : w ∈ S ↔ ‖w‖ * n < 7/100000000 := by
    simp [S,R,lt_div_iff₀ hn]
  have ha : AnalyticOnNhd ℂ (paddedPressure h) S := by
    apply block_analytic (B := fun w => defect (lifted h w)) Metric.isOpen_ball
    · intro w hw i j
      have hw' : w ≠ 1 := by
        intro he
        have := (hs w).mp hw
        rw [he,norm_one] at this
        linarith [show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)]
      unfold defect sweep lifted
      exact (Finset.analyticAt_fun_sum univ (fun i _ =>
        analytic_potential L _ hw')).cexp'.sub analyticAt_const
    · exact fun w hw => lift_energy hl h ((hs w).mp hw).le
  have hb : AnalyticOnNhd ℂ (finitePressure L) S := by
    intro w hw
    apply (finite_holomorphic hl).1
    change ‖w‖ ≤ (1/20000000:ℝ)/L
    rw [le_div_iff₀ (by positivity : 0 < (L:ℝ))]
    have hh : 7*(L:ℝ) ≤ n := by exact_mod_cast h
    linarith [(hs w).mp hw,mul_le_mul_of_nonneg_left hh (norm_nonneg w)]
  refine ha.eqOn_of_preconnected_of_mem_closure hb (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hr) ?_ ((hs z).mpr hz)
  rw [Metric.mem_closure_iff]
  intro ε hε
  let d := min R ε / 2
  have hd : 0 < d := by unfold d; positivity
  have hu : d < R := by unfold d; linarith [min_le_left R ε]
  have hv : d < ε := by unfold d; linarith [min_le_right R ε]
  refine ⟨d,⟨lift_real hl h hd.le ((lt_div_iff₀ hn).mp hu).le,?_⟩,?_⟩
  · simpa using hd.ne'
  · simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] using hv

open Lean in
run_cmd do
  for nm in #[``lift_energy,``lift_real,``lift_equiv] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
