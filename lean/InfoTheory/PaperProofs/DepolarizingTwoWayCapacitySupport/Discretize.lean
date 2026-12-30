import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Dominate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory Metric Filter Topology Finset

variable {a b ε : ℝ}

theorem support_nu (h : Params a b) (hβ : beta a b < b) :
    ∀ᵐ c ∂nu a b, c ∈ Set.Icc (1:ℝ) 2 :=
  (law_mem h.al (primal_combo h hβ).meas).mono
    (fun _ hc => ⟨hc.1,hc.2.trans h.small.le⟩)

theorem uniformly_bounded (h : Params a b) (he : rootEq a = log 3)
    (hβ : beta a b < b) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
      penalty n w + (∫ c, F n w c ∂nu a b) ≤ ε := by
  haveI : IsFiniteMeasure (nu a b) := (primal_combo h hβ).finite a
  have hμ := support_nu h hβ
  by_contra! hh
  choose u hu hb using fun n => hh (n+1) (Nat.succ_pos _)
  obtain ⟨w,hw,j,hj,hz⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq
    (x := u) (fun n => by simpa [mem_closedBall] using hu n)
  let z := u ∘ j
  let k := fun n => j n+1
  have hk : Tendsto k atTop atTop := (show StrictMono k from fun _ _ h => Nat.succ_lt_succ (hj h)).tendsto_atTop
  have hn : ∀ n, ‖z n‖ ≤ 1 := fun n => hu _
  have hp (n : ℕ) : ε ≤ penalty (k n) (z n) := by
    have hi : (∫ c, F (k n) (z n) c ∂nu a b) ≤ 0 :=
      integral_nonpos_of_ae (hμ.mono fun _ hc => F_nonpos (hn n) hc _)
    exact (hb (j n)).le.trans (add_le_of_nonpos_right hi)
  have h₀ : ‖w‖ ≤ 1 := by simpa [mem_closedBall] using hw
  obtain ⟨h₁,h₂⟩ := edge_limit hε hk hz h₀ hn hp
  obtain ⟨x,hx,hw',he'⟩ := edge_param h₀ h₁ h₂
  have hi := (primal_value h hβ x).1
  have ht := upper_convergence hμ hi (law_avoid h.al (primal_combo h hβ).meas x)
    hk hz h₂ (zero_lt_one.trans_le hx.1) hw' hn
  have hl := (cut_tendsto hk ((mag_cont 4).continuousAt.tendsto.comp hz)
    (norm_nonneg _)).log (zero_lt_one.trans h₁).ne'
  have hg : ε ≤ log (mag 4 w) + (-(∫ c, kernel x c ∂nu a b)) := by
    apply ge_of_tendsto (hl.add ht)
    filter_upwards with n
    have hs := F_integrable hμ (k n) (z n)
    have hr := integral_mono hs (hs.sup hi.neg) (fun c => le_sup_left)
    have hy := cut_nonpos (mesh_pos (k n)) (mesh_le _) (mag_le (hn n) (c := 0) (by constructor <;> norm_num))
    exact (hb (j n)).le.trans (add_le_add
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hy)) hr)
  linarith only [hg,he',primal_fits h he hβ hx,hε]

theorem discrete_cost (h : Params a b) (he : rootEq a = log 3)
    (hβ : beta a b < b) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ range (n+1), weight (nu a b) n i * expense (node n i) ≤ objective a b*log 2 := by
  haveI : IsFiniteMeasure (nu a b) := (primal_combo h hβ).finite a
  have hμ := support_nu h hβ
  obtain ⟨hi,hi'⟩ := quadrature hμ n expense
  rw [← hi',← terminal_value h he,← (primal_value h hβ 4).2]
  apply integral_mono_ae hi (primal_cost h he hβ).1
  filter_upwards [hμ] with c hc
  have hx := quant_le hc.1 hn
  have hc' : c < 4 := by linarith [hc.2]
  change expense _ ≤ expense c
  rw [expense_eq (hx.trans_lt hc'),expense_eq hc']
  exact Real.log_le_log (div_pos (by norm_num) (by linarith))
    (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.support_nu, ``Carleman.uniformly_bounded, ``Carleman.discrete_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
