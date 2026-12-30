import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationPartB

/-! # Transferring the neighborhoods to the two receiver marginals -/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Problems.BinarySkewSymmetricBc

/-- A binary receiver row is determined by its probability of the true symbol. -/
abbrev BinaryBroadcastMarginals := (Bool → ℝ) × (Bool → ℝ)

/-- The two binary receiver channels in marginal transition coordinates. -/
def binaryBroadcastMarginals (T : BroadcastChannel Bool Bool Bool) : BinaryBroadcastMarginals :=
  (fun x => T.trans x (true, true) + T.trans x (true, false),
    fun x => T.trans x (true, true) + T.trans x (false, true))

/-- Projection from joint rows to the printed pair of receiver channels. -/
def binaryMarginalProjection (R : BinaryBroadcastRows) : BinaryBroadcastMarginals :=
  binaryBroadcastMarginals (BinaryBroadcastRows.toChannel R)

private theorem continuous_binaryBroadcastRows_coordinate (x : Bool) (y : Bool × Bool) :
    Continuous (fun R : BinaryBroadcastRows => (BinaryBroadcastRows.toChannel R).trans x y) := by
  exact (continuous_apply y).comp (continuous_subtype_val.comp (continuous_apply x))

/-- The marginal projection is continuous in the joint-row coordinates. -/
theorem continuous_binaryMarginalProjection : Continuous binaryMarginalProjection := by
  refine Continuous.prodMk (continuous_pi fun x => ?_) (continuous_pi fun x => ?_)
  · exact (continuous_binaryBroadcastRows_coordinate x (true, true)).add
      (continuous_binaryBroadcastRows_coordinate x (true, false))
  · exact (continuous_binaryBroadcastRows_coordinate x (true, true)).add
      (continuous_binaryBroadcastRows_coordinate x (false, true))

/-- At each input of the BSSC one receiver is deterministic, so its
marginal pair has a single joint-row representative. -/
theorem binaryMarginalProjection_bssc_fiber (R : BinaryBroadcastRows)
    (h : binaryMarginalProjection R = binaryBroadcastMarginals binarySkewSymmetricBC) :
    R = binaryBroadcastRows binarySkewSymmetricBC := by
  funext x
  apply Subtype.ext
  funext yz
  rcases yz with ⟨y, z⟩
  have hY := congrFun (congrArg Prod.fst h) x
  have hZ := congrFun (congrArg Prod.snd h) x
  have hSum : ∑ j, (R x).val j = 1 := (R x).property.2
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hSum
  have h₁₁ : 0 ≤ (R x).val (true, true) := (R x).property.1 _
  have h₁₀ : 0 ≤ (R x).val (true, false) := (R x).property.1 _
  have h₀₁ : 0 ≤ (R x).val (false, true) := (R x).property.1 _
  have h₀₀ : 0 ≤ (R x).val (false, false) := (R x).property.1 _
  cases x <;> cases y <;> cases z <;>
    norm_num [binaryMarginalProjection, binaryBroadcastMarginals, BinaryBroadcastRows.toChannel,
      ChartLaw.toProbDist, binaryBroadcastRows, ProbDist.toChartLaw, binarySkewSymmetricBC] at hY hZ ⊢ <;>
    linarith only [hY, hZ, hSum, h₁₁, h₁₀, h₀₁, h₀₀]

/-- Every open joint-row neighborhood of the BSSC contains the full
preimage of some open marginal neighborhood of its two receivers. -/
theorem bssc_marginal_neighborhood_inside_rows {N : Set BinaryBroadcastRows}
    (hN : IsOpen N) (hCenter : binaryBroadcastRows binarySkewSymmetricBC ∈ N) :
    ∃ M : Set BinaryBroadcastMarginals, IsOpen M ∧
      binaryBroadcastMarginals binarySkewSymmetricBC ∈ M ∧ binaryMarginalProjection ⁻¹' M ⊆ N := by
  let K := binaryMarginalProjection '' Nᶜ
  have hK : IsCompact K := hN.isClosed_compl.isCompact.image continuous_binaryMarginalProjection
  refine ⟨Kᶜ, hK.isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨R, hR, h⟩
    exact hR (binaryMarginalProjection_bssc_fiber R h ▸ hCenter)
  · intro R hR
    by_contra h
    exact hR ⟨R, h, rfl⟩

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuous_binaryMarginalProjection,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.binaryMarginalProjection_bssc_fiber,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_marginal_neighborhood_inside_rows] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
