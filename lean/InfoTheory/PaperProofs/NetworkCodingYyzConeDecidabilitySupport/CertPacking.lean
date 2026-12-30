import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertBooks
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertFano
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open Set Filter Topology InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {V K t M n B : ℕ}

open Bridge

instance sizeNeZero (s : ℕ) (r : ℝ) : NeZero (size s r) := ⟨(size_pos s r).ne'⟩

lemma repeat_limit (ht : 0 < t) :
    Tendsto (fun s : ℕ => s/t) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k*t)] with s hs
  exact (Nat.le_div_iff_mul_le ht).mpr hs

lemma size_bound (ht : 0 < t) {r a : ℝ} (hr : 0 ≤ r) (ha : t*r < a) :
    ∀ᶠ s : ℕ in atTop, ((size s r - 1:ℕ):ℝ) ≤ (2:ℝ)^(((s/t : ℕ):ℝ)*a) := by
  have h := (tendsto_natCast_atTop_atTop.comp (repeat_limit ht)).atTop_mul_const
    (sub_pos.mpr ha)
  filter_upwards [h.eventually (eventually_ge_atTop ((t:ℝ)*r))] with s hs
  have he : (s:ℝ) ≤ ((s/t:ℕ):ℝ)*t+t := by exact_mod_cast (Nat.lt_div_mul_add ht).le
  change (t:ℝ)*r ≤ ((s/t:ℕ):ℝ)*(a-t*r) at hs
  have hsr : (s:ℝ)*r ≤ ((s/t:ℕ):ℝ)*a := by
    linarith [mul_le_mul_of_nonneg_right he hr]
  have hf : size s r - 1 ≤ Nat.floor ((2:ℝ)^((s:ℝ)*r)) := by
    apply Nat.sub_le_iff_le_add.mpr
    exact max_le (by omega) (by omega)
  exact (Nat.cast_le.mpr hf).trans ((Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsr))

variable [Nonempty X] [DecidableEq Y]

lemma ensemble (W : DMC X Y) {r δ : ℝ} (hr : 0 ≤ r)
    (ht : 0 < t) (h : t*r < W.mutualInfo ProbDist.uniform) (hδ : 0 < δ) :
    ∀ᶠ s : ℕ in atTop, ∃ d : Book X (size s r) (s/t) → (Fin (s/t) → Y) → Fin (size s r),
      avg (fun E => dmcAvgError W (s/t) (size s r) E (d E)) ≤ δ := by
  let P := W.joint ProbDist.uniform
  let ε := (W.mutualInfo ProbDist.uniform - t*r)/5
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨N,hN⟩ := joint_aep_prob_tendsto_one P he (half_pos hδ)
  have hn := repeat_limit ht
  have hpow : Tendsto (fun n : ℕ => (2:ℝ)^((n:ℝ)*(-ε))) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (neg_neg_of_pos he))
  filter_upwards [size_bound ht hr (show t*r < t*r+ε from lt_add_of_pos_right _ he),
    hn.eventually (eventually_ge_atTop N),
    (hpow.comp hn).eventually (gt_mem_nhds (half_pos hδ))] with s hs hn' hp
  let n := s/t
  let M := size s r
  let d := jointTypicalDec P n M (size_pos s r) ε
  refine ⟨d,?_⟩
  have hh := dmc_random_coding_expected_error_le W ProbDist.uniform n M (size_pos s r) ε
  have heq : avg (fun E => dmcAvgError W n M E (d E)) =
      ∑ E, codebookProb ProbDist.uniform n M E * dmcAvgError W n M E (d E) := by
    simp only [uniform_book,avg,Finset.mul_sum]
  rw [heq]
  refine (le_trans hh ?_)
  apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (jointTypicalSet_indep_prob_le P n ε) (Nat.cast_nonneg (M-1))))
  have h₁ := hN n hn'
  have h₂ := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ (2:ℝ)^(-((n:ℝ)*(W.mutualInfo ProbDist.uniform-3*ε))) by positivity)
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)] at h₂
  have e : (n:ℝ)*(t*r+ε) + -((n:ℝ)*(W.mutualInfo ProbDist.uniform-3*ε)) = n*(-ε) :=
    by unfold ε; ring
  rw [e] at h₂
  change (2:ℝ)^((n:ℝ)*(-ε)) < δ/2 at hp
  change 1 - (∑ xy ∈ jointTypicalSet P n ε, (jointIidDist P n).pmf xy) +
    ((M-1:ℕ):ℝ) * (2:ℝ)^(-((n:ℝ)*(W.mutualInfo ProbDist.uniform-3*ε))) ≤ δ
  linarith only [h₁,h₂,hp]

open Lean in
run_cmd do
  for n in #[``sizeNeZero, ``repeat_limit, ``size_bound, ``ensemble] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
end
