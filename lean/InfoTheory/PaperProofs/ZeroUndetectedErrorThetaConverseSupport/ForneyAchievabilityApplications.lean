import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ForneyAchievabilityBlocks
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.CapacityGap
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.HoffmanTight
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.PentagonForney
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Petersen
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.RookGraphs
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Schlafli

/-! Operational graph-noise statements using the proved Forney bounds. -/

open InfoTheory.Known InfoTheory.Problems.ZeroUndetectedErrorCapacity
open scoped BigOperators Classical Matrix Topology
open Filter Set
open InfoTheory.PaperProofs.PentagonFourierRigidity

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse.Operational

theorem graphNoise_forneyOneLetter {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (I : Finset V) (hne : I.Nonempty)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    let W := graphNoise G d hreg hd ε hε hε₁
    let N := (Fintype.card V : ℝ)
    let L := (1 - ε) * log2 I.card + ε * log2 ((N - I.card) / d)
    uniformForney W I ≤ zeroUndetectedErrorCapacity W ∧
    uniformForney W I =
      log2 I.card - (ε / ((d : ℝ) * I.card)) *
        ∑ y ∈ Finset.univ \ I, (outsideNeighborCount G I y : ℝ) *
          log2 (outsideNeighborCount G I y) ∧
    uniformForney W I ≤ L ∧
    (uniformForney W I = L ↔ ∀ y ∉ I,
      (outsideNeighborCount G I y : ℝ) = (d : ℝ) * I.card / (N - I.card)) :=
  ZeroUndetectedErrorThetaConverse.graphNoise_forneyOneLetter
    forneyOneLetterLowerBound G d hreg hd ε hε hε₁ I hne hind

theorem graphNoise_equitableCapacity {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hsmall : ε ≤ 1 - lovaszTheta G / (Fintype.card V : ℝ))
    (I : Finset V) (hne : I.Nonempty)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hcard : (I.card : ℝ) = lovaszTheta G)
    (hequitable : ∀ y ∉ I, (outsideNeighborCount G I y : ℝ) =
      (d : ℝ) * I.card / ((Fintype.card V : ℝ) - I.card)) :
    let W := graphNoise G d hreg hd ε hε hε₁
    let L := (1 - ε) * log2 I.card + ε * log2 (((Fintype.card V : ℝ) - I.card) / d)
    zeroUndetectedErrorCapacity W = L ∧ thetaCirc W = L :=
  ZeroUndetectedErrorThetaConverse.graphNoise_equitableCapacity
    forneyOneLetterLowerBound G d hreg hd ε hε hε₁ hsmall I hne hind hcard hequitable

theorem graphNoise_equitableCapacity_separation {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hsmall : ε < 1 - lovaszTheta G / (Fintype.card V : ℝ))
    (I : Finset V) (hmax : I.card = indepNumber G) (hncomplete : G ≠ ⊤)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hcard : (I.card : ℝ) = lovaszTheta G)
    (hequitable : ∀ y ∉ I, (outsideNeighborCount G I y : ℝ) =
      (d : ℝ) * I.card / ((Fintype.card V : ℝ) - I.card)) :
    let W := graphNoise G d hreg hd ε hε hε₁
    0 < zeroUndetectedErrorCapacity W ∧ zeroUndetectedErrorCapacity W < W.capacity :=
  ZeroUndetectedErrorThetaConverse.graphNoise_equitableCapacity_separation
    forneyOneLetterLowerBound G d hreg hd ε hε hε₁ hsmall I hmax hncomplete hind hcard hequitable

theorem graphNoise_hoffmanTightCapacity {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (d : ℕ) (τ : ℝ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d)
    (hτ : τ < 0) (hlower : ∀ i, τ ≤ (adjacency_isHermitian G).eigenvalues i)
    (hα : (indepNumber G : ℝ) = (Fintype.card V : ℝ) * (-τ) / (d - τ))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hsmall : ε ≤ 1 - (indepNumber G : ℝ) / (Fintype.card V : ℝ)) :
    let W := graphNoise G d hreg hd ε hε hε₁
    let L := log2 (indepNumber G) - ε * log2 (-τ)
    lovaszTheta G = indepNumber G ∧
      (∀ I, InfoTheory.IsIndepSet G I → I.card = indepNumber G →
        ∀ y ∉ I, (outsideNeighborCount G I y : ℝ) = -τ) ∧
      zeroUndetectedErrorCapacity W = L ∧ thetaCirc W = L :=
  ZeroUndetectedErrorThetaConverse.graphNoise_hoffmanTightCapacity
    forneyOneLetterLowerBound G d τ hreg hd hτ hlower hα ε hε hε₁ hsmall

theorem rookGraphNoise_exact (m : ℕ) (hm : 2 ≤ m)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (hsmall : ε ≤ 1 - 1 / (m : ℝ)) :
    letI : NeZero m := ⟨by omega⟩
    let W := graphNoise (rookGraph m) (2 * (m - 1)) (rookGraph_regular m) (by omega) ε hε hε₁
    zeroUndetectedErrorCapacity W = log2 m - ε ∧ thetaCirc W = log2 m - ε ∧
      (ε < 1 - 1 / (m : ℝ) →
        0 < zeroUndetectedErrorCapacity W ∧ zeroUndetectedErrorCapacity W < W.capacity) ∧
      (∀ n M, (∃ (enc : Fin M → Fin n → Fin m × Fin m)
        (dec : (Fin n → Fin m × Fin m) → Option (Fin M)),
        ∀ k y, 0 < (W.power n).trans (enc k) y → dec y = some k) ↔ M ≤ 1) :=
  ZeroUndetectedErrorThetaConverse.rookGraphNoise_exact
    forneyOneLetterLowerBound m hm ε hε hε₁ hsmall

theorem noisyPetersen_exact
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (hsmall : ε ≤ 3/5) :
    let W := graphNoise petersenGraph 3 petersen_regular (by decide) ε hε hε₁
    zeroUndetectedErrorCapacity W = 2 - ε ∧ thetaCirc W = 2 - ε ∧
      (ε < 3/5 → (0 < zeroUndetectedErrorCapacity W ∧ zeroUndetectedErrorCapacity W < W.capacity)) ∧
      (∀ n M, (∃ (enc : Fin M → Fin n → Fin 10)
        (dec : (Fin n → Fin 10) → Option (Fin M)),
        ∀ k y, 0 < (W.power n).trans (enc k) y → dec y = some k) ↔ M ≤ 1) :=
  ZeroUndetectedErrorThetaConverse.noisyPetersen_exact
    forneyOneLetterLowerBound ε hε hε₁ hsmall

theorem noisySchlafliGraph_exact
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (hsmall : ε ≤ 8/9) :
    let W := graphNoise schlafliGraph 16 schlafliGraph_regular (by decide) ε hε hε₁
    zeroUndetectedErrorCapacity W = log2 3 - ε ∧ thetaCirc W = log2 3 - ε ∧
      (ε < 8/9 → (0 < zeroUndetectedErrorCapacity W ∧ zeroUndetectedErrorCapacity W < W.capacity)) ∧
      (∀ n M, (∃ (enc : Fin M → Fin n → Fin 27)
        (dec : (Fin n → Fin 27) → Option (Fin M)),
        ∀ k y, 0 < (W.power n).trans (enc k) y → dec y = some k) ↔ M ≤ 1) :=
  ZeroUndetectedErrorThetaConverse.noisySchlafliGraph_exact
    forneyOneLetterLowerBound ε hε hε₁ hsmall

theorem pentagonForney_capacity_lower
    {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    (1/2 : ℝ) * log2 5 - ε + ε ^ 2 / 2 ≤
      zeroUndetectedErrorCapacity (pentagonEndpointChannel ε h₀ h₁) :=
  ZeroUndetectedErrorThetaConverse.pentagonForney_capacity_lower
    forneyMultiletterLowerBound h₀ h₁

theorem pentagonCapacity_window
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hsmall : ε ≤ 1 - 1 / Real.sqrt 5) :
    let W := pentagonChannel ε hε hε₁
    (1/2 : ℝ) * log2 5 - ε + ε ^ 2 / 2 ≤ zeroUndetectedErrorCapacity W ∧
    zeroUndetectedErrorCapacity W ≤ thetaCirc W ∧
    thetaCirc W = (1/2 : ℝ) * log2 5 - ε * log2 ((Real.sqrt 5 + 1) / 2) :=
  ZeroUndetectedErrorThetaConverse.pentagonCapacity_window
    forneyMultiletterLowerBound hε hε₁ hsmall

theorem pentagonCapacity_slope_bounds
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hsmall : ε ≤ 1 - 1 / Real.sqrt 5) :
    let d := ((1/2 : ℝ) * log2 5 -
      zeroUndetectedErrorCapacity (pentagonChannel ε hε hε₁)) / ε
    (694241 / 1000000 : ℝ) < log2 ((Real.sqrt 5 + 1) / 2) ∧
    log2 ((Real.sqrt 5 + 1) / 2) ≤ d ∧ d ≤ 1 - ε / 2 :=
  ZeroUndetectedErrorThetaConverse.pentagonCapacity_slope_bounds
    forneyMultiletterLowerBound hε hε₁ hsmall

theorem pentagonCapacity_bracket :
    (1151014 / 1000000 : ℝ) < zeroUndetectedErrorCapacity noisyPentagon ∧
      zeroUndetectedErrorCapacity noisyPentagon < (1154022 / 1000000 : ℝ) :=
  ZeroUndetectedErrorThetaConverse.pentagonCapacity_bracket
    forneyMultiletterLowerBound


/-- Normalized drop of the operational pentagon capacity on its noise interval. -/
noncomputable def pentagonNormalizedDrop (ε : ℝ) : ℝ :=
  if hε : 0 < ε then
    if hε₁ : ε < 1 then
      ((1 / 2 : ℝ) * log2 5 - zeroUndetectedErrorCapacity (pentagonChannel ε hε hε₁)) / ε
    else 0
  else 0

/-- Both right-hand limiting slopes in the noisy pentagon window satisfy the printed bounds. -/
theorem pentagonCapacity_limiting_slopes :
    (694241 / 1000000 : ℝ) < log2 ((Real.sqrt 5 + 1) / 2) ∧
    log2 ((Real.sqrt 5 + 1) / 2) ≤ liminf pentagonNormalizedDrop (𝓝[>] (0 : ℝ)) ∧
    liminf pentagonNormalizedDrop (𝓝[>] (0 : ℝ)) ≤
      limsup pentagonNormalizedDrop (𝓝[>] (0 : ℝ)) ∧
    limsup pentagonNormalizedDrop (𝓝[>] (0 : ℝ)) ≤ 1 := by
  have hsqrt : 1 < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg (5 : ℝ)]
  have hcut : 0 < 1 - 1 / Real.sqrt 5 := by
    exact sub_pos.mpr ((div_lt_one (by positivity : 0 < Real.sqrt 5)).2 hsqrt)
  have hcut₁ : 1 - 1 / Real.sqrt 5 < 1 := sub_lt_self _ (by positivity)
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 - 1 / Real.sqrt 5 :=
    (eventually_lt_nhds hcut).filter_mono nhdsWithin_le_nhds
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      log2 ((Real.sqrt 5 + 1) / 2) ≤ pentagonNormalizedDrop ε ∧ pentagonNormalizedDrop ε ≤ 1 := by
    filter_upwards [hpos, hnear] with ε hε hsmall
    have hε₁ := hsmall.trans hcut₁
    have h := (pentagonCapacity_slope_bounds hε hε₁ hsmall.le).2
    simp only [pentagonNormalizedDrop, dite_eq_left hε, dite_eq_left hε₁]
    exact ⟨h.1, h.2.trans (by linarith)⟩
  have hl := isBoundedUnder_of_eventually_ge (hbound.mono fun _ h => h.1)
  have hu := isBoundedUnder_of_eventually_le (hbound.mono fun _ h => h.2)
  exact ⟨(pentagonCapacity_slope_bounds (half_pos hcut)
      ((half_lt_self hcut).trans hcut₁) (half_le_self hcut.le)).1,
    le_liminf_of_le hu.isCoboundedUnder_ge (hbound.mono fun _ h => h.1),
    liminf_le_limsup hu hl,
    limsup_le_of_le hl.isCoboundedUnder_le (hbound.mono fun _ h => h.2)⟩

run_cmd do
  let names := [``graphNoise_forneyOneLetter, ``graphNoise_equitableCapacity,
    ``graphNoise_equitableCapacity_separation, ``graphNoise_hoffmanTightCapacity,
    ``rookGraphNoise_exact, ``noisyPetersen_exact, ``noisySchlafliGraph_exact,
    ``pentagonForney_capacity_lower, ``pentagonCapacity_window,
    ``pentagonCapacity_slope_bounds, ``pentagonCapacity_bracket,
    ``pentagonCapacity_limiting_slopes]
  for name in names do
    let axioms ← Lean.collectAxioms name
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse.Operational
