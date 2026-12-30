import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Endpoint

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open Real

theorem pair_entropy_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog a + negMulLog b ≤ negMulLog (a+b) + (a+b)*log 2 := by
  have h := concaveOn_negMulLog.2 (show a ∈ Set.Ici (0:ℝ) from ha)
    (show b ∈ Set.Ici (0:ℝ) from hb) (show (0:ℝ) ≤ 2⁻¹ by norm_num)
    (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  simp only [smul_eq_mul, ← mul_add, negMulLog_mul] at h
  rw [show negMulLog (2:ℝ)⁻¹ = 2⁻¹*log 2 by simp [negMulLog]] at h
  linarith

theorem parity_entropy_le {a b c d z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : a+b+c+d = 1) (hz : a+d-b-c = z) :
    negMulLog a + negMulLog b + negMulLog c + negMulLog d ≤
      2*log 2 - revealed |z| := by
  have he : binEntropy ((1-|z|)/2) = negMulLog (a+d) + negMulLog (b+c) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h, show (1-z)/2 = b+c by linarith, show 1-(b+c) = a+d by linarith,
        add_comm]
    · rw [abs_of_nonpos h, show (1- -z)/2 = a+d by linarith, show 1-(a+d) = b+c by linarith]
  unfold revealed
  rw [he]
  linarith [pair_entropy_le ha hd, pair_entropy_le hb hc, congrArg (· * log 2) hs]

/-- Two-site prior in lexicographic order 00, 01, 10, 11. -/
structure Prior where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  total : a+b+c+d = 1

/-- Output probabilities for independent bit flips, for the designated outcome
with mass a, its two Hamming neighbors b,c and its opposite d. -/
noncomputable def flipped (p a b c d : ℝ) :=
  a*(1-p)^2 + (b+c)*p*(1-p) + d*p^2

/-- Mutual information conditional on retaining both bits, in nats. -/
noncomputable def both (P : Prior) (p : ℝ) :=
  negMulLog (flipped p P.a P.b P.c P.d) + negMulLog (flipped p P.b P.a P.d P.c) +
  negMulLog (flipped p P.c P.a P.d P.b) + negMulLog (flipped p P.d P.b P.c P.a) -
  2*binEntropy p

/-- Information for retention probability one half, averaged over the visible
length. The expected length equals one. -/
noncomputable def twoInfo (P : Prior) (p : ℝ) :=
  (binEntropy (P.a*p + (P.b+P.c)/2 + P.d*(1-p)) -
    ((P.a+P.d)*binEntropy p + (P.b+P.c)*log 2))/2 + both P p/4

theorem both_le (P : Prior) {ρ : ℝ} (hp : 0 < ρ) (hl : ρ < 1) :
    both P ((1-ρ)/2) ≤ 2*revealed ρ - revealed |ρ^2*(1-2*(P.b+P.c))| := by
  have h1 := P.ha
  have h2 := P.hb
  have h3 := P.hc
  have h4 := P.hd
  have h5 : 0 < (1-ρ)/2 := by linarith
  have h6 : 0 < 1-(1-ρ)/2 := by linarith
  unfold both
  rw [sub_le_iff_le_add]
  apply le_trans (parity_entropy_le (z := ρ^2*(1-2*(P.b+P.c))) _ _ _ _ _ _)
  · unfold revealed
    linarith
  all_goals unfold flipped
  · positivity
  · positivity
  · positivity
  · positivity
  · linarith [P.total]
  · linarith [congrArg (· * ρ^2) P.total]

theorem strict_gap (P : Prior) {ρ : ℝ} (hp : 0 < ρ) (hl : ρ < 1) :
    0 < min (revealed ρ/8) (revealed (ρ^2/2)/4) ∧
    min (revealed ρ/8) (revealed (ρ^2/2)/4) ≤ revealed ρ - twoInfo P ((1-ρ)/2) := by
  apply two_site_gap (v := P.b+P.c) hp hl (add_nonneg P.hb P.hc)
    (by linarith [P.total, P.ha, P.hd])
  unfold twoInfo
  have hh := both_le P hp hl
  unfold revealed at hh ⊢
  have ho := binEntropy_le_log_two (p := P.a*((1-ρ)/2) + (P.b+P.c)/2 + P.d*(1-(1-ρ)/2))
  linarith [congrArg (· * binEntropy ((1-ρ)/2)) P.total]

run_cmd do
  for result in #[``pair_entropy_le, ``parity_entropy_le, ``both_le, ``strict_gap] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
