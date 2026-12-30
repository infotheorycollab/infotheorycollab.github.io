import InfoTheory.Bridge.CoverThomas
import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Identity
import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.StrictSep
import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.InProb

/-! Constant-row counterexample to the unqualified annealed exponent formula. -/

open Filter InfoTheory
open InfoTheory.Bridge (iidDist)
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

private noncomputable def source : ProbDist Bool := ProbDist.uniform

private noncomputable def flatChannel : DMC Bool Bool where
  trans := fun _ y => source.pmf y
  nonneg := fun _ y => source.nonneg y
  sum_one := fun _ => source.sum_one

private theorem source_mass (x : Bool) : source.pmf x = 1 / 2 := by
  norm_num [source, ProbDist.uniform]

private theorem marginal_mass (y : Bool) : (flatChannel.joint source).snd.pmf y = source.pmf y := by
  change (∑ x : Bool, source.pmf x * source.pmf y) = source.pmf y
  rw [← Finset.sum_mul, source.sum_one, one_mul]

private noncomputable def target (n : ℕ) : ProbDist (Fin n → Bool) :=
  iidDist ((flatChannel.joint source).snd) n

private noncomputable def output {n M : ℕ} (book : Fin M → Fin n → Bool)
    (y : Fin n → Bool) : ℝ :=
  (1 / (M : ℝ)) * ∑ j, (flatChannel.power n).trans (book j) y

private theorem output_eq_target {n M : ℕ} (hM : 0 < M) (book : Fin M → Fin n → Bool)
    (y : Fin n → Bool) : output book y = (target n).pmf y := by
  have hcast : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  change (1 / (M : ℝ)) * (∑ _j : Fin M, ∏ i : Fin n, source.pmf (y i)) =
    ∏ i : Fin n, (flatChannel.joint source).snd.pmf (y i)
  simp only [marginal_mass, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private noncomputable def moment₂ {X : Type*} [Fintype X] (Q : X → ℝ) (ν : ProbDist X) : ℝ :=
  ∑ x, ν.pmf x * (Q x / ν.pmf x) ^ 2

private theorem moment₂_eq_one {X : Type*} [Fintype X] (ν : ProbDist X)
    (hν : ∀ x, 0 < ν.pmf x) (Q : X → ℝ) (hQ : ∀ x, Q x = ν.pmf x) :
    moment₂ Q ν = 1 := by
  unfold moment₂
  simp_rw [hQ, div_self (ne_of_gt (hν _)), one_pow, mul_one]
  exact ν.sum_one

private theorem target_pos (n : ℕ) (y : Fin n → Bool) : 0 < (target n).pmf y := by
  change 0 < ∏ i, (flatChannel.joint source).snd.pmf (y i)
  simp_rw [marginal_mass, source_mass]
  positivity

private noncomputable def ensemble (n M : ℕ) : ProbDist (Fin M → Fin n → Bool) :=
  iidDist (iidDist source n) M

private noncomputable def annealed₂ (n M : ℕ) : ℝ :=
  log2 (∑ book, (ensemble n M).pmf book * moment₂ (output book) (target n))

private theorem annealed₂_zero (n M : ℕ) (hM : 0 < M) : annealed₂ n M = 0 := by
  have hm (book : Fin M → Fin n → Bool) : moment₂ (output book) (target n) = 1 :=
    moment₂_eq_one (target n) (target_pos n) (output book) (output_eq_target hM book)
  simp only [annealed₂, hm, mul_one, (ensemble n M).sum_one, log2, Real.log_one, zero_div]

private noncomputable def boundaryAtOne : ℝ :=
  (2 * 1 - 1) * 1 -
    log2 (∑ x, source.pmf x * moment₂ (flatChannel.trans x) (flatChannel.joint source).snd)

private theorem boundaryAtOne_eq_one : boundaryAtOne = 1 := by
  have hm (x : Bool) : moment₂ (flatChannel.trans x) (flatChannel.joint source).snd = 1 := by
    refine moment₂_eq_one _ (fun y => ?_) _ (fun y => (marginal_mass y).symm)
    rw [marginal_mass, source_mass]
    norm_num
  simp only [boundaryAtOne, hm, mul_one, source.sum_one, log2, Real.log_one, zero_div]
  norm_num

private noncomputable def jointD₂ : ℝ :=
  log2 (moment₂ (flatChannel.joint source).pmf
    (source.prod (flatChannel.joint source).snd))

private theorem jointD₂_zero : jointD₂ = 0 := by
  have hp (xy : Bool × Bool) : 0 < (source.prod (flatChannel.joint source).snd).pmf xy := by
    change 0 < source.pmf xy.1 * (flatChannel.joint source).snd.pmf xy.2
    rw [marginal_mass, source_mass, source_mass]
    norm_num
  have hq (xy : Bool × Bool) : (flatChannel.joint source).pmf xy =
      (source.prod (flatChannel.joint source).snd).pmf xy := by
    change source.pmf xy.1 * source.pmf xy.2 =
      source.pmf xy.1 * (flatChannel.joint source).snd.pmf xy.2
    rw [marginal_mass]
  rw [jointD₂, moment₂_eq_one _ hp _ hq]
  simp [log2]

/-- Order two, rate one, independent uniform input and output.
The annealed divergence vanishes at every block length, while the claimed
single-letter boundary exponent equals the finite value one. -/
theorem constant_binary_annealed_counterexample :
    jointD₂ = 0 ∧ boundaryAtOne = 1 ∧
      ∀ n : ℕ, annealed₂ n (2 ^ n) = 0 :=
  ⟨jointD₂_zero, boundaryAtOne_eq_one, fun n => annealed₂_zero n _ (by positivity)⟩

private noncomputable def decayScore (n : ℕ) (d : ℝ) : EReal :=
  if d = 0 then ⊤ else ((-log2 d / (n : ℝ) : ℝ) : EReal)

/-- The normalized negative logarithm of the annealed divergence in the
counterexample converges to positive infinity with the zero convention. -/
theorem constant_binary_annealed_exponent :
    Tendsto (fun n : ℕ => decayScore n (annealed₂ n (2 ^ n))) atTop (𝓝 ⊤) := by
  have h (n : ℕ) : decayScore n (annealed₂ n (2 ^ n)) = ⊤ := by
    rw [annealed₂_zero n _ (by positivity)]
    simp [decayScore]
  simp only [h]
  exact tendsto_const_nhds

/-!
## Paper-to-Lean map

* Lemma 1: `breg_ge_sq`, `breg_ge_pow`, `breg_le_of_le_one`, `taylor_bound`.
* Theorem 1: `oneshot_upper_ge_two`, `oneshot_upper_two`, `oneshot_lower`.
* Theorem 2: `degenerate_zero`, `exponent_limit_primal`.
* Theorem 3: `primal_dual`, `exponent_limit`, `quenched_vs_annealed`,
  `quenched_eq_annealed_const`, `quenched_eq_annealed_large_rate`.
* Theorem 4: `threshold_pos`, `threshold_converse`, `threshold_sandwich`, `strict_sep_iff`,
  `Rqu_eq_Djoint_of_le`, `Rqu_eq_Djoint_of_const`.
* Corollary 1: `conv_in_prob` (with `devProb_le`), `remark6_counterexample` (via `not_conv_in_prob`).
* Theorem 5: `sep_alpha3`, `sep_alpha2`, `sep_three_way` (strictness via `lt_of_Edual_neg`), `sep_decay`.
-/

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QuenchedRenyiResolvability.constant_binary_annealed_counterexample,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.constant_binary_annealed_exponent,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.breg_ge_sq,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.breg_ge_pow,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.breg_le_of_le_one,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.taylor_bound,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.oneshot_upper_ge_two,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.oneshot_upper_two,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.oneshot_lower,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.degenerate_zero,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.exponent_limit_primal,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.exponent_limit,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.primal_dual,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.quenched_vs_annealed,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.quenched_eq_annealed_large_rate,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.quenched_eq_annealed_const,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.Edual_eq_phi_one_iff,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.threshold_pos,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.threshold_converse,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.threshold_sandwich,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.strict_sep_iff,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.sep_alpha3,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.sep_alpha2,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.sep_three_way,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.sep_decay,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.lt_of_Edual_neg,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.Rqu_eq_Djoint_of_le,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.Rqu_eq_Djoint_of_const,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.devProb_le,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.conv_in_prob,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.not_conv_in_prob,
      ``InfoTheory.PaperProofs.QuenchedRenyiResolvability.remark6_counterexample] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
