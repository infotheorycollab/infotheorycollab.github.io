import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TrialDisk

/-! Finite normalized word divergence is bounded and holomorphic, with the exact real entropy interpretation on both sides of zero. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Gevrey

variable {W : ℂ → List Bool → ℂ} {τ c R d : ℝ} {z : ℂ} {m : ℕ}

def trialKL (W : ℂ → List Bool → ℂ) (n : ℕ) (z : ℂ) :=
  ∑ x : Word n, W z (List.ofFn x)*Complex.log (trialRatio W (List.ofFn x) z)

def trialH (P : Law) (n : ℕ) :=
  ∑ x : Word n, -(P (List.ofFn x)*log (P (List.ofFn x)))

theorem TrialDisk.inside (h : TrialDisk W τ c R m) (hz : ‖z‖ ≤ R) : ‖z‖ < τ := by
  linarith [h.narrow,h.pos]

theorem TrialDisk.kl_disk (h : TrialDisk W τ c R m) (hn : n ≤ m) :
    DiskBound (trialKL W n) R (4*(2+π)) := by
  refine ⟨h.scale,by positivity,?_,?_⟩
  · intro z hz
    unfold trialKL
    apply Finset.analyticAt_fun_sum
    intro x _
    have ha := h.analytic (List.ofFn x) (h.inside hz)
    have he := (h.values (List.ofFn x) (by simpa using hn) hz).1
    have hp : trialRatio W (List.ofFn x) z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (.inl (by linarith))
    exact ha.mul ((show AnalyticAt ℂ (trialRatio W (List.ofFn x)) z from
      ha.mul analyticAt_const).clog hp)
  intro z hz
  unfold trialKL
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Word n, (2/2^n)*((2+π)*2) := by
      apply sum_le_sum
      intro x _
      obtain ⟨_,hu,hv⟩ := h.values (List.ofFn x) (by simpa using hn) hz
      rw [List.length_ofFn] at hu
      rw [norm_mul]
      exact mul_le_mul hu hv (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [sum_const,card_univ,Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
      ring

theorem TrialDisk.positive (h : TrialDisk W τ c R m) (hd : |d| ≤ R)
    (w : List Bool) (hw : w.length ≤ m) : 0 < trialLaw W d w := by
  have he := (h.values w hw (z:=d) (by simpa using hd)).1
  have ht : |d| < τ := by linarith [h.narrow,h.pos]
  rw [trialRatio,(h.real_axis ht).2 w,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re] at he
  exact pos_of_mul_pos_left (by linarith : 0 < trialLaw W d w * 2^w.length) (by positivity)

theorem trial_total {P : Law} (h : Consistent P) (n : ℕ) :
    ∑ x : Word n, P (List.ofFn x) = 1 := by
  induction n with
  | zero => simp [Word,h.1]
  | succ n ih =>
    rw [sum_cons]
    simp only [fun w => (h.2 w).1]; exact ih

theorem TrialDisk.kl_real (h : TrialDisk W τ c R m) (hn : n ≤ m) (hd : |d| ≤ R) :
    trialKL W n d = ((n*log 2 - trialH (trialLaw W d) n:ℝ):ℂ) := by
  have ht : |d| < τ := by linarith [h.narrow,h.pos]
  obtain ⟨hc,hr⟩ := h.real_axis ht
  let P := trialLaw W d
  have he : (n:ℝ)*log 2 = ∑ x : Word n, P (List.ofFn x)*(n*log 2) := by
    rw [← sum_mul,trial_total hc,one_mul]
  rw [trialKL,he,trialH,← sum_sub_distrib,Complex.ofReal_sum]
  apply sum_congr rfl
  intro x _
  have hp := h.positive hd (List.ofFn x) (by simpa using hn)
  rw [trialRatio,hr,List.length_ofFn,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← Complex.ofReal_log (by positivity),log_mul hp.ne' (by positivity),log_pow,← Complex.ofReal_mul]
  unfold P
  congr 1
  ring

open Lean in
run_cmd do
  for nm in #[``TrialDisk.inside,``TrialDisk.kl_disk,``TrialDisk.positive,``trial_total,``TrialDisk.kl_real] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
