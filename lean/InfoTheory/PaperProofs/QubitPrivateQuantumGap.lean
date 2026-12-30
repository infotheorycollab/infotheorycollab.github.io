import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.CitedInputs
import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Core
import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Key
import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Sharp

/-!
# A universal ceiling on privacy over coherence for qubit channels

One theorem per numbered result of the paper. The only hypothesis is `ChenCriterion`
(`CitedInputs.lean`), the published two-qubit extendibility criterion.

* Theorem 1: `product_ceiling`, `capacity_bound`
* Corollary 1: `corollary_one`
* Theorem 2: `key_bound`
* Lemma 1: `cover_information`, `cover_tensor`, `cover_antidegradable`
* Lemma 2: `extension_mix`, `extension_cover`, `extension_symmetric`
* Lemma 3: `rank_two`
* Lemma 4: `fixed_observable`
* Lemma 5: `ray_interpolation`, `ray_range`
* Lemma 6: `three_outcomes`
* Proposition 1: `scalar_inequality`, `constant_bracket`
* Proposition 2: `constant_sharp`
* Proposition 3: `state_ceiling`
-/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open scoped Matrix ComplexOrder

variable {B C D E G R X Y I J L : Type} [Fintype B] [Fintype C] [Fintype D] [Fintype E]
  [Fintype G] [Fintype R] [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq G]
  [DecidableEq R] [DecidableEq X] [DecidableEq Y] [DecidableEq J]

/-- Theorem 1, products: any ensemble on the joint input of `n` qubit channels and one
antidegradable channel; the second part omits the side channel. -/
theorem product_ceiling (chen : ChenCriterion) {n : ℕ} (N : Fin n → Chan Qb Qb E) :
    (∀ [Nonempty C] (M : Chan Y C D), M.AD → ∀ s : Ensemble ((Fin n → Qb) × Y),
      s.gain ((prodChan N).tensor M) ≤ ∑ i, ((N i).Q1 + Cstar)) ∧
    ∀ s : Ensemble (Fin n → Qb), s.gain (prodChan N) ≤ ∑ i, ((N i).Q1 + Cstar) :=
  ⟨fun M hM s => ceiling_product chen N M hM s, fun s => ceiling_block chen N s⟩

/-- Theorem 1, capacities. -/
theorem capacity_bound (chen : ChenCriterion) (N : QuantumChannel 2 2) :
    privateCapacity N - quantumCapacity N ≤ privateCapacity N - coherentInfoRegN N 1 ∧
      privateCapacity N - coherentInfoRegN N 1 ≤ Cstar ∧ Cstar < 221272/1000000 :=
  ⟨by linarith [reg_one_le_capacity N], by linarith [capacity_ceiling chen N], Cstar_bounds.2⟩

/-- Corollary 1. -/
theorem corollary_one (chen : ChenCriterion) (N : QuantumChannel 2 2) :
    quantumCapacity N - coherentInfoRegN N 1 ≤ Cstar ∧
      (quantumCapacity N = 0 → privateCapacity N ≤ Cstar) :=
  ⟨by linarith [quantum_nonadditivity chen N], zero_quantum chen N⟩

/-- Theorem 2. -/
theorem key_bound (chen : ChenCriterion) [Nonempty E] (Z : Matrix (Qb × E) Qb ℂ)
    (h : IsState (jointR Z)) :
    keyRate Z ≤ max (S (trL (jointR Z)) - S (jointR Z)) 0 + Cstar := key_ceiling chen Z h

/-- Lemma 1(a). -/
theorem cover_information [Nonempty B] {N : Chan X B E} {ρ : Op X} {c : ℝ} (h : Bd N ρ c) :
    (∀ s : Ensemble X, Ensemble.avg s = ρ → s.gain N ≤ c) ∧
    ∀ T : L → J → Op X, (∀ t x, (T t x).PosSemidef) → ∑ t, ∑ x, T t x = ρ →
      ∑ t, ((S (N.out (∑ x, T t x)) - ∑ x, S (N.out (T t x))) -
        (S (N.env (∑ x, T t x)) - ∑ x, S (N.env (T t x)))) ≤ c :=
  ⟨fun s hs => Bd.gain s (hs ▸ h), fun T hT hs => h.labelled T hT hs⟩

/-- Lemma 1(b). -/
theorem cover_tensor {N : Chan X B E} {M : Chan Y C G} {ρ : Op (X × Y)} {c d : ℝ}
    (hρ : ρ.PosSemidef) (h : Bd N (trR ρ) c) (k : Bd M (trL ρ) d) :
    Bd (N.tensor M) ρ (c + d) := Bd.tensor hρ h k

/-- Lemma 1(c). -/
theorem cover_antidegradable [Nonempty C] (M : Chan Y C D) (hM : M.AD) {ρ : Op Y}
    (h : IsState ρ) : Bd M ρ 0 := antideg_letter M hM h

/-- Lemma 2(a). -/
theorem extension_mix {T : J → Op (R × B)} {w c : J → ℝ} [Nonempty J]
    (hw : ∀ j, 0 ≤ w j) (h : ∀ j, Piece (T j) (c j)) :
    Piece (∑ j, (w j : ℂ) • T j) (∑ j, w j * c j) :=
  Piece.sum Finset.univ Finset.univ_nonempty fun j _ => (h j).scale (hw j)

/-- Lemma 2(b). -/
theorem extension_cover {N : Chan X B E} {M : Op X} (hM : IsUnit M.det) {c : ℝ}
    (h : Piece (jointR (N.V * M)) c) : Bd N (M * Mᴴ) c := h.cover hM

/-- Lemma 2(c). -/
theorem extension_symmetric [Nonempty B] {J : Op (R × B)} (W : Op ((R × B) × B))
    (hW : W.PosSemidef)
    (h1 : ∀ r e s f, ∑ e', W ((r,e),e') ((s,f),e') = J (r,e) (s,f))
    (h2 : ∀ r e s f, ∑ e', W ((r,e'),e) ((s,e'),f) = J (r,e) (s,f)) : Piece J 0 := by
  obtain ⟨K, hK⟩ := exists_factor hW
  have he (i j) : ∑ g, K i g * star (K j g) = W i j := by
    rw [← hK]; simp [Matrix.mul_apply]
  rcases isEmpty_or_nonempty R with h | ⟨⟨r⟩⟩
  · refine piece_of_ext (G := Unit) 0 ?_ ?_ <;> intro r <;> exact h.elim r
  obtain ⟨b⟩ := ‹Nonempty B›
  haveI : Nonempty B := ⟨b⟩
  haveI : Nonempty ((R × B) × B) := ⟨((r,b),b)⟩
  refine piece_of_ext K (fun r e s f => ?_) fun r e s f => ?_
  · rw [← h1]; exact Finset.sum_congr rfl fun e' _ => he _ _
  · rw [← h2]; exact Finset.sum_congr rfl fun e' _ => he _ _

/-- Lemma 3. -/
theorem rank_two (chen : ChenCriterion) (M : Matrix (Qb × Qb) Qb ℂ) (h : IsState (M * Mᴴ)) :
    Piece (M * Mᴴ) (max (S (trL (M * Mᴴ)) - S (M * Mᴴ)) 0) := piece_rank_two chen M h

/-- Lemma 4. -/
theorem fixed_observable (chen : ChenCriterion) {V : Frame} (hV : Vᴴ * V = 1) (q : Tail)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Piece (mixJ V (q.ray p)) (max (S (trL (mixJ V (q.ray p))) - hb p) 0) ∧
    Piece (mixJ V (q.ray p))
      (max (conditional (mixJ V (q.ray p))) 0 + min (p * q.H) (1 - hb p)) := by
  have hs := piece_split chen hV (ray_nonneg q h0 h1) (ray_sum q p)
  have h2 : 1 - q.ray p 0 = p := by change 1 - (1 - p) = p; ring
  rw [h2] at hs
  exact ⟨hs, gap_basic hV q chen h0 h1⟩

/-- Lemma 5, range of the ray parameter. -/
theorem ray_range {V : Frame} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) (q : Tail) {p : ℝ}
    (h0 : 0 < p) (h1 : p ≤ 1) (hf : Filter.f (mixJ V (q.ray p)) < 0)
    (ha : p * q.a^2 ≤ 1 - p) (hb : p * q.b^2 ≤ 1 - p) (hc : p * q.c^2 ≤ 1 - p) : p < q.A := by
  refine q.lt_A h0 h1 ?_ ha hb hc
  rw [ray_f hV hV' q h0.le h1] at hf
  have := det_le (ray_state q hV h0.le h1).right
  linarith

/-- Lemma 5, cost bound. -/
theorem ray_interpolation (chen : ChenCriterion) {V : Frame} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (q : Tail) {p x : ℝ} (hx : 2/25 ≤ x) (hxp : x ≤ p) (hpA : p < q.A)
    (hf : Filter.f (mixJ V (q.ray p)) < 0) :
    Piece (mixJ V (q.ray p)) (max (conditional (mixJ V (q.ray p))) 0 +
      max ((q.A - p) * ((1 - hb x) / (q.A - x)) - max (1 - hb p - p * q.H) 0) 0) :=
  gap_interp hV hV' q chen hx hxp hpA hf

/-- Lemma 6. -/
theorem three_outcomes (q : Tail) (h2 : 2 ≤ q.m) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ q.m = mt t ∧ q.H ≤ Bt t := q.H_le_Bt h2

/-- Proposition 1. -/
theorem scalar_inequality : ScalarBound Cstar := scalar_bound

/-- The rational bracket of the constant. -/
theorem constant_bracket : (221271153091/1000000000000 : ℝ) < Cstar ∧
    Cstar < (221271153092/1000000000000 : ℝ) := Cstar_bracket

/-- Proposition 2. -/
theorem constant_sharp : IsLeast {c | ScalarBound c} Cstar :=
  ⟨scalar_bound, fun _ h => scalar_sharp h⟩

/-- Proposition 3. -/
theorem state_ceiling (chen : ChenCriterion) {J : Joint} (h : IsState J) :
    Piece J (max (S (trL J) - S J) 0 + Cstar) := piece_ceiling chen scalar_bound h

open Lean in
set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut results := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport).isPrefixOf mod then
      modules := modules + 1
      for ci in data.constants do
        if ci matches .thmInfo _ | .axiomInfo _ then
          results := results + 1
          for ax in ← collectAxioms ci.name do
            unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "{ci.name} depends on {ax}"
  unless modules == 20 && results > 0 do
    throwError "Incomplete proof imports ({modules} modules, {results} results)"
  for n in #[``product_ceiling, ``capacity_bound, ``corollary_one, ``key_bound,
      ``cover_information, ``cover_tensor, ``cover_antidegradable, ``extension_mix,
      ``extension_cover, ``extension_symmetric, ``rank_two, ``fixed_observable, ``ray_range, ``ray_interpolation,
      ``three_outcomes, ``scalar_inequality, ``constant_bracket, ``constant_sharp,
      ``state_ceiling] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Checked {results} results in {modules} support modules"

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
end
