import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DyadicInput
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.EffectiveContinuity
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.RefinedSource
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.RationalSourceSupport
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalInformation

/-! The explicit dyadic and positive-channel approximation in Proposition 1(b). -/

open scoped BigOperators
open InfoTheory
open InfoTheory.PaperProofs.PartiallyAsynchronousMac (rationalMarginal rationalMarginal_cast)

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-- A support estimator takes a finite rational source table, weights, and an error tolerance. -/
abbrev FourSourceEstimator (Y : Fin 3 → Type) :=
  ∀ (A : Type) [Fintype A] [DecidableEq A], (A × (∀ j, Y j) → ℚ) → (Fin 4 → ℚ) → ℚ → ℚ

/-- The guarantee required of the restricted oracle at the given weight. -/
def UniformPositiveOracleCorrectAt {Y : Fin 3 → Type} [∀ j, Fintype (Y j)]
    (query : FourSourceEstimator Y) (w : Fin 4 → ℚ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (r : ℕ), Fintype.card A = (2 : ℕ) ^ r →
    ∀ (V : ∀ j, Channel A (Y j)), (∀ j a y, 0 < (V j a).pmf y) →
    ∀ q : A × (∀ j, Y j) → ℚ,
      (∀ z, (q z : ℝ) = (jointOfChannel ProbDist.uniform (independentObservation V)).pmf z) →
      ∀ t : ℚ, 0 < t → |(query A q w t : ℝ) - kSourceSupport
        (jointOfChannel ProbDist.uniform (independentObservation V)) (fun j => (w j : ℝ))| ≤ (t : ℝ)

/-- The guarantee of an estimator valid on all rational four-sources. -/
def FourSourceEstimatorCorrect {Y : Fin 3 → Type} [∀ j, Fintype (Y j)]
    (query : FourSourceEstimator Y) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (P : ProbDist (A × (∀ j, Y j)))
    (q : A × (∀ j, Y j) → ℚ), (∀ z, (q z : ℝ) = P.pmf z) →
    ∀ (w : Fin 4 → ℚ) (t : ℚ), 0 < t →
      |(query A q w t : ℝ) - kSourceSupport P (fun j => (w j : ℝ))| ≤ (t : ℝ)

/-- The reduction to a uniform power-of-two input and strictly positive independent outputs,
    with the exact input-refinement shift and a rational choice of approximation parameters. -/
theorem positiveUniformRefinement_error {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)]
    (P : ProbDist (X × (∀ j, Y j))) {p : X → ℚ} (hp : ∀ x, (p x : ℝ) = P.fst.pmf x)
    (x₀ : X) (w : Fin 4 → ℚ) {ε : ℚ} (hε : 0 < ε) :
    let sizes : Fin 4 → ℕ := Fin.cases (Fintype.card X) fun j => Fintype.card (Y j)
    let δ := rationalSupportRadius sizes w ε
    let r := dyadicInputDepth (Fintype.card X) δ
    let A := Σ x : X, Fin (dyadicInputCounts p r x₀ x)
    ∃ (PA : ProbDist A) (V : ∀ j, Channel A (Y j)),
      Fintype.card A = (2 : ℕ) ^ r ∧
      (∀ a, PA.pmf a = 1 / (Fintype.card A : ℝ)) ∧
      (∀ j a y, 0 < (V j a).pmf y) ∧
      (∀ j a y, (V j a).pmf y = (1 - (δ : ℝ) / 6) * (sourceChannel P j a.1).pmf y +
        ((δ : ℝ) / 6) * (1 / (Fintype.card (Y j) : ℝ))) ∧
      let P' := jointOfChannel PA (independentObservation V)
      let shift := condEntropy (PA.map fun a => (a, a.1)) * max (w 0 : ℝ) 0
      |kSourceSupport P (fun j => (w j : ℝ)) - (kSourceSupport P' (fun j => (w j : ℝ)) - shift)| ≤ (ε : ℝ) := by
  intro sizes δ r A
  obtain ⟨hδ, hδ1⟩ := rationalSupportRadius_bounds sizes w hε
  obtain ⟨hA, hcard, hTV⟩ := uniformDyadicInput_error P.fst hp r x₀
  letI : Nonempty A := hA
  let PA : ProbDist A := ProbDist.uniform
  let PX' : ProbDist X := PA.map Sigma.fst
  let mix : ℝ := (δ : ℝ) / 6
  have hmix : 0 < mix := div_pos (by exact_mod_cast hδ) (by norm_num)
  have hmix1 : mix ≤ 1 := by
    have hle : (δ : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := Rat.cast_le.mpr hδ1
    push_cast at hle
    dsimp only [mix]; linarith
  let W := sourceChannel P
  let W' : ∀ j, Channel X (Y j) := fun j x => smoothObservation (W j x) mix hmix.le hmix1
  let V : ∀ j, Channel A (Y j) := fun j a => W' j a.1
  let Q := jointOfChannel PX' (independentObservation W')
  let Pci := independentObservationCoupling P
  have hPci : Pci = jointOfChannel P.fst (independentObservation W) := by
    apply ProbDist.ext_pmf; funext z; rfl
  have hbound : tvDistance Pci Q ≤ (δ : ℝ) := by
    rw [hPci]
    have ht := independentObservation_smooth_tv P.fst PX' W hmix.le hmix1
    have hdepth := dyadicInputDepth_bound (Fintype.card X) hδ
    change tvDistance P.fst PX' ≤ (Fintype.card X : ℝ) / (((2 : ℕ) ^ r : ℕ) : ℝ) at hTV
    change tvDistance _ Q ≤ tvDistance P.fst PX' + 3 * mix at ht
    dsimp only [mix] at ht
    linarith [hTV.trans hdepth]
  let Wgt : Fin 4 → ℝ := fun j => (w j : ℝ)
  have happrox := rationalSupportRadius_error Pci Q w hε hbound
  change |kSourceSupport Pci Wgt - kSourceSupport Q Wgt| ≤ (ε : ℝ) at happrox
  have hshift := channelInputRefinement_support PA Sigma.fst (independentObservation W') Wgt
  change kSourceSupport (jointOfChannel PA (independentObservation V)) Wgt =
      kSourceSupport Q Wgt + condEntropy (PA.map fun a => (a, a.1)) * max (w 0 : ℝ) 0 at hshift
  refine ⟨PA, V, hcard, fun _ => rfl, fun j a y => smoothObservation_pos (W j a.1) hmix hmix1 y,
    fun _ _ _ => rfl, ?_⟩
  change |kSourceSupport P Wgt - (kSourceSupport (jointOfChannel PA (independentObservation V)) Wgt -
    condEntropy (PA.map fun a => (a, a.1)) * max (w 0 : ℝ) 0)| ≤ (ε : ℝ)
  rw [hshift, add_sub_cancel_right]
  simpa only [Pci, kSourceSupport_independentObservationCoupling] using happrox

/-- Extract the observation row from a rational source table. -/
def rationalObservationRow {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (p : X × (∀ j, Y j) → ℚ) (j : Fin 3) (x : X) (y : Y j) : ℚ :=
  let mX := rationalMarginal p Prod.fst x
  if 0 < mX then rationalMarginal p (fun t => (t.1, t.2 j)) (x, y) / mX
  else rationalMarginal p (fun t => t.2 j) y

/-- The rational row agrees with the real conditional channel, including its zero-mass branch. -/
theorem rationalObservationRow_cast {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (P : ProbDist (X × (∀ j, Y j))) {p : X × (∀ j, Y j) → ℚ}
    (hp : ∀ t, (p t : ℝ) = P.pmf t) (j : Fin 3) (x : X) (y : Y j) :
    (rationalObservationRow p j x y : ℝ) = (sourceChannel P j x).pmf y := by
  have hm : (rationalMarginal p Prod.fst x : ℝ) = P.fst.pmf x := by
    rw [fst_eq_map]; exact rationalMarginal_cast P hp Prod.fst x
  unfold rationalObservationRow sourceChannel
  by_cases hx : 0 < rationalMarginal p Prod.fst x
  · have hxR : 0 < P.fst.pmf x := by rw [← hm]; exact_mod_cast hx
    rw [if_pos hx, dif_pos hxR]
    dsimp only
    rw [Rat.cast_div, hm, rationalMarginal_cast P hp (fun t => (t.1, t.2 j)) (x, y)]
  · have hxR : ¬ 0 < P.fst.pmf x := by rw [← hm, Rat.cast_pos]; exact hx
    rw [if_neg hx, dif_neg hxR]
    exact rationalMarginal_cast P hp (fun t => t.2 j) y

/-- The uniform positive approximation is itself a rational table. -/
def rationalUniformPositiveTable {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (p : X × (∀ j, Y j) → ℚ) (r : ℕ) (x₀ : X) (mix : ℚ)
    (t : (Σ x : X, Fin (dyadicInputCounts (rationalMarginal p Prod.fst) r x₀ x)) × (∀ j, Y j)) : ℚ :=
  (1 / (((2 : ℕ) ^ r : ℕ) : ℚ)) * ∏ j, ((1 - mix) * rationalObservationRow p j t.1.1 (t.2 j) +
    mix / (Fintype.card (Y j) : ℚ))

/-- The rational table realizes the uniformly refined, smoothed independent observations. -/
theorem rationalUniformPositiveTable_cast {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] [∀ j, Nonempty (Y j)]
    (P : ProbDist (X × (∀ j, Y j))) {p : X × (∀ j, Y j) → ℚ}
    (hp : ∀ t, (p t : ℝ) = P.pmf t) (r : ℕ) (x₀ : X) {mix : ℚ} (hmix : 0 ≤ mix) (hmix1 : mix ≤ 1) :
    let A := Σ x : X, Fin (dyadicInputCounts (rationalMarginal p Prod.fst) r x₀ x)
    ∃ hA : Nonempty A, ∀ t : A × (∀ j, Y j),
      (rationalUniformPositiveTable p r x₀ mix t : ℝ) =
        (jointOfChannel (@ProbDist.uniform A _ hA) (independentObservation (fun j a =>
          smoothObservation (sourceChannel P j a.1) (mix : ℝ) (by exact_mod_cast hmix) (by exact_mod_cast hmix1)))).pmf t := by
  intro A
  have hm (x : X) : (rationalMarginal p Prod.fst x : ℝ) = P.fst.pmf x := by
    rw [fst_eq_map]; exact rationalMarginal_cast P hp Prod.fst x
  obtain ⟨hA, hcard, _⟩ := uniformDyadicInput_error P.fst hm r x₀
  refine ⟨hA, fun t => ?_⟩
  change _ = (1 / (Fintype.card A : ℝ)) * ∏ j : Fin 3,
    ((1 - (mix : ℝ)) * (sourceChannel P j t.1.1).pmf (t.2 j) +
      (mix : ℝ) * (1 / (Fintype.card (Y j) : ℝ)))
  rw [hcard]
  simp only [rationalUniformPositiveTable, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_one,
    Rat.cast_prod, Rat.cast_add, Rat.cast_sub, rationalObservationRow_cast P hp, mul_one_div]

private def dyadicProjectionTable {X : Type} [Fintype X] [DecidableEq X] (p : X → ℚ)
    (r : ℕ) (x₀ : X) (t : (Σ x : X, Fin (dyadicInputCounts p r x₀ x)) × X) : ℚ :=
  if t.1.1 = t.2 then 1 / (((2 : ℕ) ^ r : ℕ) : ℚ) else 0

private theorem dyadicProjectionTable_cast {X : Type} [Fintype X] [DecidableEq X] (p : X → ℚ)
    (r : ℕ) (x₀ : X) :
    let A := Σ x : X, Fin (dyadicInputCounts p r x₀ x)
    ∀ [Nonempty A], Fintype.card A = (2 : ℕ) ^ r → ∀ t : A × X,
      (dyadicProjectionTable p r x₀ t : ℝ) = (ProbDist.uniform.map fun a : A => (a, a.1)).pmf t := by
  intro A _ hA t
  rcases t with ⟨a, x⟩
  dsimp only [ProbDist.map, ProbDist.uniform, dyadicProjectionTable]
  rw [Finset.sum_eq_single a]
  · by_cases hx : a.1 = x
    · have hkey : (a, a.1) = (a, x) := Prod.ext rfl hx
      rw [if_pos hx, if_pos hkey, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, hA]
    · have hkey : (a, a.1) ≠ (a, x) := fun h => hx (Prod.mk.inj h).2
      rw [if_neg hx, if_neg hkey, Rat.cast_zero]
  · intro b _ hb
    have hkey : (b, b.1) ≠ (a, x) := fun h => hb (Prod.mk.inj h).1
    rw [if_neg hkey]
  · intro h; exact (h (Finset.mem_univ a)).elim

/-- Evaluate a rational four-source using an oracle restricted to uniform inputs with strictly
    positive conditionally independent observation channels. -/
def rationalUniformReductionAt {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] (p : X × (∀ j, Y j) → ℚ)
    (x₀ : X) (w : Fin 4 → ℚ) (ε : ℚ)
    (query : FourSourceEstimator Y) : ℚ :=
  let δ := rationalSupportRadius (Fin.cases (Fintype.card X) fun j => Fintype.card (Y j)) w (ε / 3)
  let r := dyadicInputDepth (Fintype.card X) δ
  let pX := rationalMarginal p Prod.fst
  let A := Σ x : X, Fin (dyadicInputCounts pX r x₀ x)
  let τ := ε / (6 * (1 + max (w 0) 0))
  let v := dyadicProjectionTable pX r x₀
  let shift := (rationalEntropyAt v τ - rationalEntropyAt (rationalMarginal v Prod.snd) τ) * max (w 0) 0
  query A (rationalUniformPositiveTable p r x₀ (δ / 6)) w (ε / 3) - shift

private theorem rationalConditionalCorrection_error {A X : Type} [Fintype A] [Fintype X] [DecidableEq X]
    (J : ProbDist (A × X)) {v : A × X → ℚ} (hv : ∀ t, (v t : ℝ) = J.pmf t)
    {c ε : ℚ} (hc : 0 ≤ c) (hε : 0 < ε) :
    let τ := ε / (6 * (1 + c))
    let Hhat := rationalEntropyAt v τ - rationalEntropyAt (rationalMarginal v Prod.snd) τ
    |((Hhat * c : ℚ) : ℝ) - condEntropy J * (c : ℝ)| ≤ (ε : ℝ) / 3 := by
  intro τ Hhat
  have hden : 0 < 6 * (1 + c) := by linarith
  have hτ : 0 < τ := div_pos hε hden
  have hJ := rationalEntropyAt_error (p := v) J hv hτ
  have hX := rationalEntropyAt_error (p := rationalMarginal v Prod.snd) J.snd (fun x => by
    rw [snd_eq_map]; exact rationalMarginal_cast J hv Prod.snd x) hτ
  have hH : |(Hhat : ℝ) - condEntropy J| ≤ 2 * (τ : ℝ) := by
    simp only [Hhat, Rat.cast_sub, condEntropy]
    rw [sub_sub_sub_comm, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith only [hJ, hX]
  have hcR : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hτc : 2 * (τ : ℝ) * (c : ℝ) ≤ (ε : ℝ) / 3 := by
    have h : 2 * τ * c ≤ ε / 3 := by
      dsimp only [τ]
      rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
      nlinarith
    exact_mod_cast h
  rw [Rat.cast_mul, ← sub_mul, abs_mul, abs_of_nonneg hcR]
  exact (mul_le_mul_of_nonneg_right hH hcR).trans hτc

private theorem correctedQuery_error (b q ε : ℚ) (s s' shift : ℝ)
    (hb : |(b : ℝ) - s'| ≤ (ε : ℝ) / 3)
    (hs : |s - (s' - shift)| ≤ (ε : ℝ) / 3)
    (hq : |(q : ℝ) - shift| ≤ (ε : ℝ) / 3) :
    |((b - q : ℚ) : ℝ) - s| ≤ (ε : ℝ) := by
  rw [Rat.cast_sub]
  have hsum : (b : ℝ) - (q : ℝ) - s =
      ((b : ℝ) - s') + ((s' - shift) - s) + -((q : ℝ) - shift) := by ring
  rw [hsum]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_neg, abs_sub_comm (s' - shift)]
  linarith only [hb, hs, hq]

set_option maxHeartbeats 800000 in
/-- **Proposition 1(b), effective reduction**: an oracle for the uniform-input positive
    independent class approximates the support of any rational four-source. -/
theorem rationalUniformReductionAt_error {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] [∀ j, Nonempty (Y j)]
    (P : ProbDist (X × (∀ j, Y j))) {p : X × (∀ j, Y j) → ℚ}
    (hp : ∀ t, (p t : ℝ) = P.pmf t) (x₀ : X) (w : Fin 4 → ℚ) {ε : ℚ} (hε : 0 < ε)
    (query : FourSourceEstimator Y)
    (hquery : UniformPositiveOracleCorrectAt query w) :
    |(rationalUniformReductionAt p x₀ w ε query : ℝ) - kSourceSupport P (fun j => (w j : ℝ))| ≤ (ε : ℝ) := by
  let sizes : Fin 4 → ℕ := Fin.cases (Fintype.card X) fun j => Fintype.card (Y j)
  let δ := rationalSupportRadius sizes w (ε / 3)
  let r := dyadicInputDepth (Fintype.card X) δ
  let pX := rationalMarginal p Prod.fst
  let A := Σ x : X, Fin (dyadicInputCounts pX r x₀ x)
  let W : Fin 4 → ℝ := fun j => (w j : ℝ)
  have hε3 : 0 < ε / 3 := by positivity
  have hpx (x : X) : (pX x : ℝ) = P.fst.pmf x := by
    rw [fst_eq_map]; exact rationalMarginal_cast P hp Prod.fst x
  obtain ⟨PA, V, hcard, hunif, hpos, hV, hsupport⟩ :=
    positiveUniformRefinement_error P (p := pX) hpx x₀ w (ε := ε / 3) hε3
  have hA : Nonempty A := probDist_nonempty PA
  have hUni : PA = @ProbDist.uniform A _ hA := ProbDist.ext_pmf (funext hunif)
  have hδ0 : 0 < δ := (rationalSupportRadius_bounds sizes w hε3).1
  have hδle : δ ≤ 1 / 3 := (rationalSupportRadius_bounds sizes w hε3).2
  have hmix : 0 ≤ δ / 6 := div_nonneg hδ0.le (by norm_num)
  have hmix1 : δ / 6 ≤ 1 := by linarith only [hδle]
  let q : A × (∀ j, Y j) → ℚ := rationalUniformPositiveTable p r x₀ (δ / 6)
  let P' := jointOfChannel PA (independentObservation V)
  have hq (z : A × (∀ j, Y j)) : (q z : ℝ) = P'.pmf z := by
    obtain ⟨_, htable⟩ := rationalUniformPositiveTable_cast P (p := p) hp r x₀ (mix := δ / 6) hmix hmix1
    have hrow : V = fun j a => smoothObservation (sourceChannel P j a.1) ((δ / 6 : ℚ) : ℝ)
        (by exact_mod_cast hmix) (by exact_mod_cast hmix1) := by
      funext j a
      apply ProbDist.ext_pmf; funext y
      simp only [smoothObservation, Rat.cast_div, Rat.cast_ofNat]
      exact hV j a y
    change (q z : ℝ) = (jointOfChannel PA (independentObservation V)).pmf z
    rw [hUni, hrow]
    exact htable z
  have horacle := hquery A r hcard V hpos q (fun z => by simpa only [P', hUni] using hq z) (ε / 3) hε3
  rw [← hUni] at horacle
  change |(query A q w (ε / 3) : ℝ) - kSourceSupport P' W| ≤ ((ε / 3 : ℚ) : ℝ) at horacle
  let c : ℚ := max (w 0) 0
  let τ := ε / (6 * (1 + c))
  let v : A × X → ℚ := dyadicProjectionTable pX r x₀
  let J : ProbDist (A × X) := PA.map fun a => (a, a.1)
  let Hhat := rationalEntropyAt v τ - rationalEntropyAt (rationalMarginal v Prod.snd) τ
  have hc : 0 ≤ c := le_max_right _ _
  have hv (t : A × X) : (v t : ℝ) = J.pmf t := by
    change (v t : ℝ) = (PA.map (fun a : A => (a, a.1))).pmf t
    rw [hUni]
    exact dyadicProjectionTable_cast pX r x₀ hcard t
  have hshift : |((Hhat * c : ℚ) : ℝ) - condEntropy J * (c : ℝ)| ≤ (ε : ℝ) / 3 :=
    rationalConditionalCorrection_error J hv hc hε
  have htarget : |kSourceSupport P W - (kSourceSupport P' W - condEntropy J * (c : ℝ))| ≤ (ε : ℝ) / 3 := by
    simpa only [P', W, J, c, Rat.cast_max, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat] using hsupport
  change |((query A q w (ε / 3) - Hhat * c : ℚ) : ℝ) - kSourceSupport P W| ≤ (ε : ℝ)
  exact correctedQuery_error (query A q w (ε / 3)) (Hhat * c) ε
    (kSourceSupport P W) (kSourceSupport P' W) (condEntropy J * (c : ℝ))
    (by simpa only [Rat.cast_div, Rat.cast_ofNat] using horacle) htarget hshift

/-- Evaluate the uniform-source reduction uniformly without a distinguished input letter. -/
def rationalUniformSupportAt {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (p : X × (∀ j, Y j) → ℚ) (w : Fin 4 → ℚ) (ε : ℚ)
    (query : FourSourceEstimator Y) : ℚ :=
  (∑ x : X, rationalUniformReductionAt p x w ε query) / (Fintype.card X : ℚ)

theorem rationalUniformSupportAt_error {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (P : ProbDist (X × (∀ j, Y j))) {p : X × (∀ j, Y j) → ℚ}
    (hp : ∀ t, (p t : ℝ) = P.pmf t) (w : Fin 4 → ℚ) {ε : ℚ} (hε : 0 < ε)
    (query : FourSourceEstimator Y)
    (hquery : UniformPositiveOracleCorrectAt query w) :
    |(rationalUniformSupportAt p w ε query : ℝ) - kSourceSupport P (fun j => (w j : ℝ))| ≤ (ε : ℝ) := by
  let s := kSourceSupport P (fun j => (w j : ℝ))
  let v : X → ℝ := fun x => (rationalUniformReductionAt p x w ε query : ℝ)
  haveI : Nonempty X := probDist_nonempty P.fst
  letI : ∀ j, Nonempty (Y j) := fun j => ⟨(Classical.choice (probDist_nonempty P)).2 j⟩
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hv (x : X) : |v x - s| ≤ (ε : ℝ) :=
    rationalUniformReductionAt_error P hp x w hε query hquery
  have he : ((∑ x, v x) / (Fintype.card X : ℝ)) - s =
      (∑ x, (v x - s)) / (Fintype.card X : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hN.ne']
  simp only [rationalUniformSupportAt, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
  change |((∑ x, v x) / (Fintype.card X : ℝ)) - s| ≤ _
  rw [he, abs_div, abs_of_pos hN]
  refine (div_le_iff₀ hN).2 ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  rw [mul_comm]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun x _ => hv x)

/-- The same rational algorithm works uniformly over all tables and signed weights. -/
theorem rationalFourSourceEstimator_of_uniformPositive {Y : Fin 3 → Type}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (query : FourSourceEstimator Y) (hquery : ∀ w, UniformPositiveOracleCorrectAt query w) :
    FourSourceEstimatorCorrect (fun A _ _ q w t => rationalUniformSupportAt (X := A) (Y := Y) q w t query) := by
  intro A _ _ P q hq w t ht
  exact rationalUniformSupportAt_error P hq w ht query (hquery w)

/-- Any estimator for all sources restricts to the uniform positive independent sources. -/
theorem rationalFourSourceEstimator_restrict {Y : Fin 3 → Type} [∀ j, Fintype (Y j)]
    (query : FourSourceEstimator Y) (hquery : FourSourceEstimatorCorrect query) (w : Fin 4 → ℚ) :
    UniformPositiveOracleCorrectAt query w := by
  intro A _ _ _ _ _ V _ q hq t ht
  exact hquery A (jointOfChannel ProbDist.uniform (independentObservation V)) q hq w t ht

open Lean in
run_cmd do
  for decl in [``positiveUniformRefinement_error, ``rationalObservationRow_cast,
      ``rationalUniformPositiveTable_cast, ``rationalUniformReductionAt_error, ``rationalUniformSupportAt_error,
      ``rationalFourSourceEstimator_of_uniformPositive, ``rationalFourSourceEstimator_restrict] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
