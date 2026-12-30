import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Main
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.CKForm
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.SingleLetter
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Pentagon
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Noise

/-!
# Deterministic-code maximal-error capacity of arbitrarily varying channels

Entry module.  The capacity in every statement is `avcDetMaxCapacity`: deterministic encoder and
decoder, error bounded for every message and every state sequence.

* `capacity_isGreatest` : `C(W) = max_P min(J_W(P), A(G_W, P))`.
* `strong_converse` : the converse holds at every fixed error `ε < 1/2`.
* `typeSequenceCapacity_eq` : `A(G, P)` is the quantity of Csiszár and Körner (1981), eq. (3.2).
* `inner_code`, `outer_code` : the two halves of the achievability proof.
* `single_letter_bounds`, `perfect_capacity`, `disjoint_hull_capacity`.
* `pentagon_capacity` : the 5-cycle with erasures.
* `noise_floor` : strictly positive noise does not remove the graph.
-/

open Lean Elab Command

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.capacity_isGreatest,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.strong_converse,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.typeSequenceCapacity_eq,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.exists_score_letter,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.tree_code,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.inner_code,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.outer_code,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.codewords_separated,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.equal_type_converse,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.typeCapacity_sandwich,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.typeCapacity_le_log_shannon,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.single_letter_bounds,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.typeCapacity_perfect,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.perfect_capacity,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.disjoint_hull_capacity,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.entropySplitting_unit,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.pentagon_capacity,
      ``InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity.noise_floor] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
