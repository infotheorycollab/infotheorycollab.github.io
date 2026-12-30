import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TrialEntropy
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TrialCompare

/-! Extend the potential expectation on the same disk used for the entropy terms, and control it uniformly in the length. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Gevrey Spectral

variable {W : ℂ → List Bool → ℂ} {τ c R d : ℝ} {L : ℕ} {z : ℂ}

def trialPotential (W : ℂ → List Bool → ℂ) (L : ℕ) (z : ℂ) :=
  ∑ x : Word (7*L), W z (List.ofFn x) * potential L (padded x) z

structure ProxyWindow (W : ℂ → List Bool → ℂ) (τ c R : ℝ) (L : ℕ) : Prop
    extends TrialDisk W τ c R (7*L+1) where
  large : 6 ≤ L
  radius : R ≤ (1/20000000:ℝ)/L

theorem ProxyWindow.tiny (h : ProxyWindow W τ c R L) : R < 1 := by
  have hp : (6:ℝ) ≤ L := by exact_mod_cast h.large
  exact h.radius.trans_lt ((div_lt_iff₀ (by linarith : (0:ℝ) < L)).mpr (by linarith))

theorem ProxyWindow.potential_disk (h : ProxyWindow W τ c R L) :
    DiskBound (trialPotential W L) R 2 := by
  refine ⟨h.scale,by norm_num,?_,?_⟩
  · intro z hz
    have hn : z ≠ 1 := by
      intro he
      have hh : ‖z‖ < 1 := lt_of_le_of_lt hz h.tiny
      simp [he] at hh
    exact Finset.analyticAt_fun_sum univ (fun x _ =>
      (h.analytic (List.ofFn x) (h.inside hz)).mul (analytic_potential L (padded x) hn))
  intro z hz
  have hp : (6:ℝ) ≤ L := by exact_mod_cast h.large
  have hl : (0:ℝ) < L := by linarith
  have ht : ‖z‖ ≤ (1/100:ℝ)/L := (hz.trans h.radius).trans
    (div_le_div_of_nonneg_right (by norm_num) hl.le)
  unfold trialPotential
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Word (7*L), ((2:ℝ)/2^(7*L)) := by
      refine sum_le_sum (fun (x : Word (7*L)) _ => ?_)
      have hu := (h.values (List.ofFn x) (by simp) hz).2.1
      have hv := (potential_bounds h.large ht (padded x)).1
      have he : ‖potential L (padded x) z‖ ≤ 1 := by
        linarith [(le_div_iff₀ hl).mp ht,
          mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hl) (norm_nonneg z),norm_nonneg z]
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) he).trans (show ‖W z (List.ofFn x)‖ ≤ 2/2^(7*L) by simpa using hu)
    _ = _ := by
      simp only [sum_const,card_univ,Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [mul_comm,div_mul_cancel₀ _ (by positivity)]

open Lean in
run_cmd do
  for nm in #[``ProxyWindow.tiny,``ProxyWindow.potential_disk] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
