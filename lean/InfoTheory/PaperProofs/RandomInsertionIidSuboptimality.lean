import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Thm1a
import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Thm2

/-!
# Fair independent inputs are strictly suboptimal for the binary random insertion channel

Guarded entry module for `paper/random-insertion-iid-suboptimality/main.tex`.

Conventions. The history of site `i` is `h i : Option Bool` (`none`: no insertion, weight
`1 - p`; `some z`: inserted bit `z`, weight `p / 2`). Lean entropies are in nats; the paper's
`h`, `h̄`, `H_n`, `g_m`, `f_m`, `a_m`, `b_m`, `a`, `K`, `K̄` are the Lean quantities divided by
`log 2`. Mutual informations `MI`, `IUn`, `IU`, `Imax` are in bits, as in the paper.

Capacity enters only through the hypothesis `hDob : Tendsto (fun n => Imax p n / n) atTop (𝓝 C)`,
i.e. `C` is Dobrushin's multi-letter capacity formula (eq:capacity), cited in the paper.

* Lemma 1 (`lem:identity`): `info_identity`, `DY_nonneg`, `DY_le_KLU`, `DY_unif`.
* Lemma 2 (`lem:local`): (i) `HH_eq_sufG` (via `HH_cons`); (ii) `HH_append`; (iii) `gg_le_append`,
  `gg_append_le_ff`; (iv) `aa_mono`, `aa_le_aLim`, `aLim_le_bb`, `tendsto_aa`, `EH_eq_sum`,
  `tendsto_IUn`, `IUn_error`.
* Lemma 3 (`lem:coupling`): `lemma3`.
* Lemma 4 (`lem:nomeet`): `lemma4`.
* Theorem 1 (`thm:analytic`): `thm1a`, `K_le_Kbar`, `summable_Kbar`, `aLim_sub_aa_le`.
* Appendix item `it:strong`: `strong_gap`; item `it:chi`: `KLU_Pblk_le`.
* Lemma 5 (`lem:constant`): `lemma5`, `lemma5_avg`.
* Theorem 2 (`thm:strict`): `thm2`, `thm2_pos`, `thm2_unif`.
-/

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

open Lean InfoTheory.PaperProofs.RandomInsertionIidSuboptimality in
run_cmd do
  for result in [
      -- Lemma 1
      ``info_identity, ``DY_nonneg, ``DY_le_KLU, ``DY_unif,
      -- Lemma 2
      ``HH_cons, ``HH_eq_sufG, ``HH_append, ``gg_le_append, ``gg_append_le_ff, ``aa_mono, ``aa_le_aLim,
      ``aLim_le_bb, ``tendsto_aa, ``EH_eq_sum, ``tendsto_IUn, ``IUn_error,
      -- Lemmas 3 and 4
      ``lemma3, ``lemma4,
      -- Theorem 1
      ``thm1a, ``K_le_Kbar, ``summable_Kbar, ``aLim_sub_aa_le,
      -- Appendix
      ``strong_gap, ``KLU_Pblk_le,
      -- Lemma 5
      ``lemma5, ``lemma5_avg,
      -- Theorem 2
      ``thm2, ``thm2_pos, ``thm2_unif] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
