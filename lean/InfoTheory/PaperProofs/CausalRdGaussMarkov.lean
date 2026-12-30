import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.BsmsMain
import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.Exists
import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.SemiLogScale
import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.ZeroRate

/-!
# Causal rate-distortion for first-order Markov sources

Machine-checked statements of the paper `causal-rd-gauss-markov`. The operational definitions
(causal and randomized causal coders, entropy rate, average distortion, `R_c`) are in
`CausalRdGaussMarkovSupport/Defs.lean`. No cited result is assumed.

* **Theorem 1** (`thm:bsms`): (1) `cornerD_one'`, `cornerD_lt`, `tendsto_cornerD`, `chordSlope_lt`,
  `tendsto_chordSlope`; (2) `bsms_converse` (randomized coders), `bsms_attained` (gaps: `sched_gap`), `bsms_causalRD`,
  `bsms_causalRD_half`; (3) `bsms_initial`, `bsms_endpoint_slope`;
  (4) `bsms_alphabet_condition_necessary`; the alphabet class: `isHammingExt_bool`,
  `isHammingExt_erasure`.
* **Lemma 1** (`lem:bsms-det`): `determinism_lemma`.
* **Theorem 2** (`thm:semilogconvex`): `TG.semilog_extremal`; (1) `TG.Hmax_strictMono`,
  `TG.Hmax_concave`, `TG.Hmax_le_line`; (2) `TG.vmax_lt`, `TG.vmax_eq`;
  (3) `TG.gaussian_conv_semilog`, `TG.semilog_restrict`.
* **Lemma 2** (`lem:ortho-cov`): `ortho_cov`.
* **Lemma 3** (`lem:trunc-symm`): `TG.F_le_symm` (bounded intervals), `TG.FS_le_symm` (all intervals).
* **Lemma 4** (`lem:one-step`): `GM.phi_succ`, `GM.phi_le`, `GM.phi_le_ent`.
* **Theorem 3** (`thm:rtrunc`): `gm_rtrunc_converse` (randomized coders), `gm_causalRD_ge`,
  `Rna_lt_Rtrunc`, `Rtrunc_eq_Rna`; finite horizon `GM.gm_telescope`.
* **Theorem 4** (`thm:zero-rate`): `zero_rate_slope`, `Rna_slope`.
* The two sources exist: `exists_isBSMS`, `exists_isGaussMarkov`.
-/

open MeasureTheory Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov

/-- **Lemma 1 (determinism).** `r = P(X=1)`, `u k = P(K=k | X=1)`, `v k = P(K=k | X=0)`. The right side
is `H(K) + E V(b_K)` with `b_k = P(X=1 | K=k)`. -/
theorem determinism_lemma {ι : Type*} {V : ℝ → ℝ} (hV : ConcaveOn ℝ (Set.Icc 0 1) V)
    (hV0 : ∀ b ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V b) (h10 : V 1 = V 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {u v : ι → ℝ} (hu0 : ∀ k, 0 ≤ u k) (hv0 : ∀ k, 0 ≤ v k) (hu : HasSum u 1) (hv : HasSum v 1) :
    ENNReal.ofReal (min (binEntropy r + V 0) (V r))
      ≤ ∑' k, ENNReal.ofReal (negMulLog (u k * r + v k * (1 - r))
        + (u k * r + v k * (1 - r)) * V (u k * r / (u k * r + v k * (1 - r)))) := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.2 hr1
  have hs : r + (1 - r) = 1 := by ring
  have hu1 : ∀ k, u k ≤ 1 := fun k => le_hasSum hu k fun j _ => hu0 j
  have hv1 : ∀ k, v k ≤ 1 := fun k => le_hasSum hv k fun j _ => hv0 j
  have h := splitting_ge hV h10 hr0 h1r hu0 hv0 hu hv (c := min (binEntropy r + V 0) (V r))
    (by rw [hs]; simp) (by rw [hs]; simp)
    (F := fun k => negMulLog (u k * r + v k * (1 - r))
        + (u k * r + v k * (1 - r)) * V (u k * r / (u k * r + v k * (1 - r))))
    (fun k => by
      have a := mul_nonneg (hu0 k) hr0
      have b := mul_nonneg (hv0 k) h1r
      refine add_nonneg (negMulLog_nonneg (by linarith) ?_) (mul_nonneg (by linarith)
        (hV0 _ (ratio_mem a b)))
      nlinarith [hu1 k, hv1 k])
    (fun k => le_rfl)
  rw [hs] at h
  simpa using h

end InfoTheory.PaperProofs.CausalRdGaussMarkov

open Lean InfoTheory.PaperProofs.CausalRdGaussMarkov in
run_cmd do
  for result in [
      -- Theorem 1 and Lemma 1
      ``cornerD_one', ``cornerD_lt, ``tendsto_cornerD, ``chordSlope_lt, ``tendsto_chordSlope,
      ``bsms_converse, ``bsms_attained, ``bsms_causalRD, ``bsms_causalRD_half, ``bsms_initial,
      ``bsms_endpoint_slope, ``bsms_alphabet_condition_necessary, ``isHammingExt_bool,
      ``isHammingExt_erasure, ``sched_gap, ``determinism_lemma,
      -- Theorem 2, Lemmas 2 and 3
      ``TG.semilog_extremal, ``TG.Hmax_strictMono, ``TG.Hmax_concave, ``TG.Hmax_le_line,
      ``TG.vmax_lt, ``TG.vmax_eq, ``TG.gaussian_conv_semilog, ``TG.semilog_restrict, ``ortho_cov,
      ``TG.F_le_symm, ``TG.FS_le_symm,
      -- Theorem 3 and Lemma 4
      ``GM.phi_succ, ``GM.phi_le, ``GM.phi_le_ent, ``GM.gm_telescope, ``gm_rtrunc_converse,
      ``gm_causalRD_ge, ``Rna_lt_Rtrunc, ``Rtrunc_eq_Rna,
      -- Theorem 4
      ``zero_rate_slope, ``Rna_slope,
      -- existence of the sources
      ``exists_isBSMS, ``exists_isGaussMarkov] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

/-! Second guard: every theorem in this paper's namespace uses only the three standard axioms. -/
open Lean in
run_cmd do
  let env ← getEnv
  let pre := `InfoTheory.PaperProofs.CausalRdGaussMarkov
  let mut nThm : Nat := 0
  for (name, info) in env.constants.map₁.toList do
    if pre.isPrefixOf name then
      if let .thmInfo _ := info then
        nThm := nThm + 1
        let axioms ← collectAxioms name
        let extra := axioms.filter fun ax =>
          !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
        unless extra.isEmpty do
          throwError "{name} depends on disallowed axioms: {extra}"
  if nThm < 100 then
    throwError "namespace sweep found only {nThm} theorems"
  logInfo m!"axiom sweep passed for {nThm} theorems"
