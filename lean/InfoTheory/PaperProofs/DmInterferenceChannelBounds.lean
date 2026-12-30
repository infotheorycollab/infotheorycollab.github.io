import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.HausdorffContinuity
import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.BaireLocalization
import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.RotatingZChannel
import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.HybridBound
import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.MidpointUpperBound
import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.UnboundedDepthConverse
import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.SuperpositionAchievability
import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.AlphabetEmbedding
import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.UnboundedDepthWitness
import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.ExceptionalLimit

/-!
# Multi-Letter Han–Kobayashi Regions: Unbounded Depth and Baire Localization

Complete Lean 4 formalization of all numbered lemmas, theorems, and corollaries of the
Full-Paper Preprint `dm-interference-channel-bounds`:

- **Lemma 1 (`lem:one-use`)**: `lem_one_use_g_bounds`, `lem_one_use`
- **Lemma 2 (`lem:hybrid`)**: `lem_hybrid`
- **Lemma 3 (`lem:mi-upper`)**: `lem_mi_upper`
- **Theorem 1 (`thm:unbounded-depth`)**: `thm_unbounded_depth_converse`, `thm_unbounded_depth_witness`
  (including operational achievability `R ∈ icCapacityRegion` via superposition coding +
  sequential successive-cancellation decoding in `ic_superposition_sequential_mem_icCapacityRegion`)
- **Corollary 1 (`cor:no-uniform-depth`)**: `cor_no_uniform_depth`, `cor_no_uniform_depth_neq`,
  `cor_no_uniform_depth_icCapacityRegion`, `cor_no_uniform_depth_larger_alphabets`
- **Lemma 4 (`lem:hk-shift`)**: `InfoTheory.PaperProofs.IcDepthBaire.hk_shift`
- **Theorem 2 (`thm:hausdorff-cont`)**: `thm_hausdorff_cont_directed`, `thm_hausdorff_cont`
- **Theorem 3 (`thm:baire-localization`)**: `thm_baire_localization` (with Euclidean Hausdorff
  distance `euclidHausdorffDist`)
- **Corollary 2 (`cor:exceptional-limit`)**: `cor_exceptional_limit` (including explicit
  `Tendsto` convergence and `¬ UpperSemicontinuousAt`)
-/

namespace InfoTheory.PaperProofs.DmInterferenceChannelBounds

-- Standard-axiom guard on all exported paper theorems (must depend ONLY on
-- `propext`, `Classical.choice`, `Quot.sound`).
run_cmd do
  for result in #[
      ``lem_one_use_g_bounds,
      ``lem_one_use,
      ``rotatingZChannel_pos,
      ``mi_B_eq,
      ``channelB_optimum,
      ``ic_superposition_sequential_random_coding_bound,
      ``lem_hybrid,
      ``lem_mi_upper,
      ``ic_superposition_sequential_mem_icCapacityRegion,
      ``hanKobayashiKLetterRegion_embedIC,
      ``icCapacityRegion_embedIC,
      ``thm_unbounded_depth_converse,
      ``thm_unbounded_depth_witness,
      ``cor_no_uniform_depth,
      ``cor_no_uniform_depth_neq,
      ``cor_no_uniform_depth_icCapacityRegion,
      ``cor_no_uniform_depth_larger_alphabets,
      ``InfoTheory.PaperProofs.IcDepthBaire.hk_shift,
      ``thm_hausdorff_cont_directed,
      ``thm_hausdorff_cont,
      ``thm_baire_localization,
      ``icTvDist_rotatingZ_limitW0_le,
      ``hanKobayashiKLetterRegion_limitW0,
      ``cor_exceptional_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DmInterferenceChannelBounds
