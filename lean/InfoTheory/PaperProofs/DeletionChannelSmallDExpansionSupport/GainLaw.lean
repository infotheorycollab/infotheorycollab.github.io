import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.QuadraticLaw

/-! Every admissible score yields a locally valid stationary alternating renewal process with the prescribed second-order perturbation and a common exponential tail. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Filter
open scoped Topology

variable {h : ℕ → ℝ}

theorem tilted_zero (h : ℕ → ℝ) : Matches (tiltScore h) 0 fairRun := by
  intro n
  simp [tiltScore]

theorem Admissible.total (hh : Admissible h) (d : ℝ) :
    HasSum (fun n => fairRun.mass n*(1+d*(centered center n+d*h n))) 1 := by
  have ht := (perturb_total d).add (hh.growth.sum.mul_left (d^2))
  rw [hh.mean,mul_zero,add_zero] at ht
  convert ht using 1
  funext n
  ring

theorem Admissible.lower_bound (hh : Admissible h) :
    ∀ᶠ d in 𝓝[≥] (0:ℝ), ∀ n, 1/2 ≤ 1+d*(centered center n+d*h n) := by
  obtain ⟨b,hb⟩ := hh.lower
  have ht : ContinuousAt (fun d => 1+d*(-exp (center-1)+d*b)) (0:ℝ) := by fun_prop
  have he : ∀ᶠ d in 𝓝 (0:ℝ), 1/2 ≤ 1+d*(-exp (center-1)+d*b) :=
    ht.eventually (le_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with d hd hu n
  exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (score_below n) (mul_le_mul_of_nonneg_left (hb n) hd)) hd) _)

theorem Admissible.exists_input (hh : Admissible h) :
    ∀ᶠ d in 𝓝[≥] (0:ℝ), ∃ X, Input h d X := by
  obtain ⟨τ,hτ,hv⟩ := tilted_envelope hh.growth
  filter_upwards [hh.lower_bound,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hτ)] with d hu hd ht
  change 0 ≤ d at hd
  have hk : ‖(d:ℂ)‖ < τ := by simpa [abs_of_nonneg hd] using (show d < τ from ht)
  let p : RunLaw := ⟨_,fun k => mul_nonneg (fairRun.nonneg k)
    (show 0 ≤ 1+d*(centered center k+d*h k) by linarith [hu k]),hh.total d⟩
  have hm : Matches (tiltScore h) d p := by
    intro k
    change _ = ((fairRun.mass k*(1+d*(centered center k+d*h k)):ℝ):ℂ)
    simp [tiltScore]
  have he (k) : p.tail k ≤ (3*ρ)*ρ^k := by
    have hy := hv.suffix.bound _ hk k
    rwa [suffix_real hm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.tail_unit k).1] at hy
  have hs := Summable.of_nonneg_of_le (fun k => (p.tail_unit k).1) he
    ((summable_geometric_of_lt_one rho_pos.le rho_lt).mul_left (3*ρ))
  have hp := lt_of_lt_of_le (by rw [p.tail_zero]; exact one_pos : 0 < p.tail 0)
    (hs.le_tsum 0 fun k _ => (p.tail_unit k).1)
  obtain ⟨X,hX⟩ := p.realize (p.mean_of_tail hs.hasSum) hp
  exact ⟨X,p,_,hm,⟨3*ρ,ρ,mul_pos (by norm_num) rho_pos,rho_pos.le,rho_lt,he⟩,hX⟩

theorem zero_input (d : ℝ) (X : StationaryLaw) :
    Input (fun _ => 0) d X ↔ Source d X := by
  have he : tiltScore (fun _ => 0) d = affine center d := by ext k; simp [tiltScore,affine]
  unfold Input Source Matches
  rw [he]

open Lean in
run_cmd do
  for nm in #[``tilted_zero,``Admissible.total,``Admissible.lower_bound,``Admissible.exists_input,``zero_input] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
