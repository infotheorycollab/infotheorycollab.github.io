import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ExpurgateRows
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.WordOverlap
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.AchievableLimit
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ZeroRateConverse
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ExponentComparison

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
variable {m n l : ℕ} {p q : ℝ}

theorem code_continuous (p : ℝ) (E : FeedbackEncoder m n) (D : Decoder m n) :
    Continuous (fun q => noisyAvgError p q E D) := by
  unfold noisyAvgError
  apply Continuous.mul continuous_const
  change Continuous (fun q => ∑ i, ∑ y, if D y ≠ i then noisyOutputProb p q E i y else 0)
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro y _
  by_cases h : D y ≠ i
  · simp only [if_pos h,noisyOutputProb]
    apply continuous_finsetSum
    intro z _
    apply continuous_finsetProd
    intro t _
    by_cases hz : z t = y t <;> simp only [hz,↓reduceIte] <;> fun_prop
  · simp [h]; exact continuous_const

theorem closed_message_mono (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2)
    (hm : 0 < m) (hl : m ≤ l) : noisyMinError p q n m ≤ noisyMinError p q n l := by
  obtain ⟨E,D,he⟩ := noisy_attained (n:=n) (m:=l) (by omega) p q
  by_contra! hh
  rw [he] at hh
  have h : ∀ᶠ r in 𝓝[>] q, ∀ e : FeedbackEncoder m n, ∀ d : Decoder m n,
      noisyAvgError p r E D < noisyAvgError p r e d := by
    refine eventually_all.mpr fun e => eventually_all.mpr fun d => ?_
    have h₀ := hh.trans_le (noisyMin_le_code e d)
    exact ((code_continuous p E D).continuousWithinAt.tendsto.eventually_lt
      (code_continuous p e d).continuousWithinAt.tendsto h₀)
  have h₁ : ∀ᶠ r in 𝓝[>] q, r < 1 := (gt_mem_nhds
    (show q < 1 by linarith [hq.2])).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,h₂,hr,hr'⟩ := (h.and (eventually_mem_nhdsWithin.and h₁)).exists
  have h₃ := noisy_message_mono (n:=n) ⟨hp.1,by linarith [hp.2]⟩
    (show 0 < r ∧ r < 1 from ⟨hq.1.trans_lt hr,hr'⟩) hm hl
  obtain ⟨e,d,h₄⟩ := noisy_attained (n:=n) hm p r
  exact (h₂ e d).not_ge (h₄.ge.trans (h₃.trans (noisyMin_le_code E D)))

theorem closed_path (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2) (hm : 2 ≤ m) :
    (1:ℝ)/2*(p/2)^n ≤ noisyMinError p q n m := by
  refine le_trans ?_ (closed_message_mono hp hq (by decide : 0 < 2) hm)
  rcases hq.2.eq_or_lt with h|h
  · obtain ⟨E,D,he⟩ := noisy_attained (n:=n) (m:=2) (by decide) p q
    rw [he]
    apply ge_of_tendsto ((code_continuous p E D).continuousWithinAt
      (s:=Set.Iio q) (x:=q)).tendsto
    have hh : ∀ᶠ r in 𝓝[<] q, 0 < r :=
      (lt_mem_nhds (show 0 < q by linarith)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hh,eventually_mem_nhdsWithin] with r hr hr'
    have hr'' : r < q := hr'
    simpa using (positive_error_path (n:=n) hp ⟨hr.le,hr''.trans_eq h⟩ (by decide : 2 ≤ 2)).trans
      (noisyMin_le_code E D)
  · simpa using positive_error_path (n:=n) hp ⟨hq.1,h⟩ (by decide : 2 ≤ 2)

theorem maximal_unit (p q : ℝ) (n M : ℕ) (hM : 0 < M) {D : ℝ} (hD : 1 ≤ D) :
    maximalCode p q n M D := by
  let e : FeedbackEncoder M n := fun _ _ _ => false
  let x : Word n := fun _ => false
  let i : Fin M := ⟨0,hM⟩
  refine ⟨seedEncoder e x,fun _ => i,fun j => le_trans ?_ hD⟩
  rw [messageError]
  simp only [noisyOutputProb_seed]
  by_cases h : i = j
  · simp [h]
  · simp only [if_pos h]
    exact (word_mass p x).le

theorem closed_block (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2) (hm : 2 ≤ m)
    (hn : 0 < n) :
    0 ≤ blockExponent p q n m ∧ blockExponent p q n m ≤ log 2-log (p/2) := by
  have hp' := hp.1
  have hl := closed_path (n:=n) hp hq hm
  have hu := maximal_to_average (n:=n) (M:=m) (by omega)
    (maximal_unit p q n m (by omega) le_rfl)
  have hh := log_le_log (by positivity) hl
  rw [log_mul (by norm_num) (by positivity),one_div,log_inv,log_pow] at hh
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold blockExponent
  refine ⟨div_nonneg (neg_nonneg.mpr (log_nonpos (le_trans (by positivity) hl) hu)) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_right hn' (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end
open Lean Elab Command in
run_cmd do
  for result in #[``code_continuous,``closed_message_mono,``closed_path,``maximal_unit,
    ``closed_block] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology
variable {p q : ℝ}

def zeroExponent (upper : Bool) (p q : ℝ) :=
  sSup ((fun R => asymptoticExponent upper p q (rateMessages R)) '' Set.Ioi (0:ℝ))

theorem closed_bounded (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2)
    {M : ℕ → ℕ} (hM : ∀ᶠ n in atTop, 2 ≤ M n) :
    IsBoundedUnder (· ≥ ·) atTop (fun n => blockExponent p q n (M n)) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun n => blockExponent p q n (M n)) := by
  have h : ∀ᶠ n in atTop, 0 ≤ blockExponent p q n (M n) ∧
      blockExponent p q n (M n) ≤ log 2 - log (p/2) := by
    filter_upwards [hM,eventually_gt_atTop 0] with n hm hn
    exact closed_block hp hq hm hn
  exact ⟨isBoundedUnder_of_eventually_ge (a:=0) (h.mono fun _ e => e.1),
    isBoundedUnder_of_eventually_le (a:=log 2-log (p/2)) (h.mono fun _ e => e.2)⟩

theorem closed_order (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2)
    {M : ℕ → ℕ} (hM : ∀ᶠ n in atTop, 2 ≤ M n) :
    asymptoticExponent false p q M ≤ asymptoticExponent true p q M ∧
      asymptoticExponent true p q M ≤ log 2-log (p/2) := by
  obtain ⟨hl,hu⟩ := closed_bounded hp hq hM
  refine ⟨liminf_le_limsup hu hl,limsup_le_of_le hl.isCoboundedUnder_le ?_⟩
  filter_upwards [hM,eventually_gt_atTop 0] with n hm hn
  exact (closed_block hp hq hm hn).2

theorem closed_antitone (upper : Bool) (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2)
    {M N : ℕ → ℕ} (hM : ∀ᶠ n in atTop, 2 ≤ M n) (hMN : ∀ᶠ n in atTop, M n ≤ N n) :
    asymptoticExponent upper p q N ≤ asymptoticExponent upper p q M := by
  have hN := (hM.and hMN).mono fun _ h => h.1.trans h.2
  have h : ∀ᶠ n in atTop, blockExponent p q n (N n) ≤ blockExponent p q n (M n) := by
    filter_upwards [hM,hMN] with n hm hn
    have hp' := hp.1
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact neg_le_neg (log_le_log (lt_of_lt_of_le (by positivity) (closed_path hp hq hm))
      (closed_message_mono hp hq (by omega) hn))
  have h₁ := (closed_bounded hp hq hN).1
  have h₂ := (closed_bounded hp hq hM).2
  cases upper
  · exact liminf_le_liminf h h₁ h₂.isCoboundedUnder_ge
  · exact limsup_le_limsup h h₁.isCoboundedUnder_le h₂

theorem eventually_rate_two {R : ℝ} (hR : 0 < R) : ∀ᶠ n in atTop, 2 ≤ rateMessages R n :=
  (eventually_gt_atTop 0).mono fun _ hn => (rate_count hR hn).1

theorem closed_rate_limit (upper : Bool) (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2) :
    Tendsto (fun R => asymptoticExponent upper p q (rateMessages R))
      (𝓝[>] 0) (𝓝 (zeroExponent upper p q)) ∧
    ∀ R, 0 < R → asymptoticExponent upper p q (rateMessages R) ≤ zeroExponent upper p q := by
  let E := fun R => asymptoticExponent upper p q (rateMessages R)
  have he : AntitoneOn E (Set.Ioi 0) := by
    intro R hR S _ hRS
    refine closed_antitone upper hp hq (eventually_rate_two hR) (Eventually.of_forall fun n => ?_)
    exact Nat.ceil_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hRS (by positivity)))
  have hb : BddAbove (E '' Set.Ioi 0) := by
    refine ⟨log 2-log (p/2),?_⟩
    rintro _ ⟨R,hR,rfl⟩
    obtain ⟨h₁,h₂⟩ := closed_order hp hq (eventually_rate_two hR)
    cases upper
    · exact h₁.trans h₂
    · exact h₂
  exact ⟨he.tendsto_nhdsGT hb,fun R hR => le_csSup hb ⟨R,hR,rfl⟩⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``closed_order,``closed_antitone,``closed_rate_limit,``closed_bounded,
    ``eventually_rate_two] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
