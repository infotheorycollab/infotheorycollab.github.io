import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Defs
import InfoTheory.Known.Certificates.BroadcastChannel

/-!
# Cited External Literature Inputs for `broadcast-channel-corner-duality`

Per Manuscript Standards §1.6, published theorems cited from external literature are exempt
from local formalization and are packaged here as explicit hypothesis structures (never
custom `axiom`s), each paired with a proved non-vacuity witness.

## Packaged external theorem
- `NairElGamal07`: Nair & El Gamal (*IEEE Trans. Inf. Theory* 53(1):350–355, 2007;
  El Gamal–Kim Prop. 8.1) — the UV outer bound contains the private-message broadcast
  capacity region: `bcCapacityRegion W ⊆ uvOuterBound W`.

Note: Marton's coding theorem (`martonInnerBound W ⊆ bcCapacityRegion W`) is already
kernel-proved in `InfoTheory.Bridge.MartonCoding`, so it is NOT needed as a cited input.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational InfoTheory.Known.Certificates.BroadcastChannel

/-- **Cited input: Nair–El Gamal UV Outer Bound (IEEE T-IT 2007, Prop. 1; El Gamal–Kim Prop. 8.1).**
For a two-receiver DMBC `W`, the operational private-message capacity region is contained
in the Nair–El Gamal UV outer bound: `bcCapacityRegion W ⊆ uvOuterBound W`. -/
structure NairElGamal07 {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : Prop where
  bcCapacityRegion_subset_uvOuterBound : bcCapacityRegion W ⊆ uvOuterBound W

/-- Non-vacuity witness for `NairElGamal07`: for any channel with trivial output alphabets
`Unit × Unit`, both `C(W)` and `R_UV(W)` equal `{(0, 0)}` (so `NairElGamal07` holds). -/
theorem nairElGamal07_nonvacuous :
    ∃ (W : BroadcastChannel Unit Unit Unit), NairElGamal07 W := by
  let W : BroadcastChannel Unit Unit Unit :=
    { trans := fun _ _ => 1
      nonneg := fun _ _ => zero_le_one
      sum_one := fun _ => by simp }
  refine ⟨W, ⟨?_⟩⟩
  intro p hp
  have hbox := bcCapacityRegion_subset_box W hp
  have hC1 : (marginalFst W).capacity = 0 := by
    unfold DMC.capacity
    have h0 : ∀ P : ProbDist Unit, (marginalFst W).mutualInfo P = 0 := fun P => by
      unfold DMC.mutualInfo mutualInfo
      rw [shannonEntropy_eq_zero_of_card_le_one _ (by simp),
          shannonEntropy_eq_zero_of_card_le_one _ (by simp),
          shannonEntropy_eq_zero_of_card_le_one _ (by simp)]
      ring
    have hset : { r : ℝ | ∃ P : ProbDist Unit, r = (marginalFst W).mutualInfo P } = {0} := by
      ext r; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, h0]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨ProbDist.uniform, h⟩⟩
    rw [hset, csSup_singleton]
  have hC2 : (marginalSnd W).capacity = 0 := by
    unfold DMC.capacity
    have h0 : ∀ P : ProbDist Unit, (marginalSnd W).mutualInfo P = 0 := fun P => by
      unfold DMC.mutualInfo mutualInfo
      rw [shannonEntropy_eq_zero_of_card_le_one _ (by simp),
          shannonEntropy_eq_zero_of_card_le_one _ (by simp),
          shannonEntropy_eq_zero_of_card_le_one _ (by simp)]
      ring
    have hset : { r : ℝ | ∃ P : ProbDist Unit, r = (marginalSnd W).mutualInfo P } = {0} := by
      ext r; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, h0]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨ProbDist.uniform, h⟩⟩
    rw [hset, csSup_singleton]
  have hp1 : p.1 = 0 := le_antisymm (by linarith [hbox.1.2]) hbox.1.1
  have hp2 : p.2 = 0 := le_antisymm (by linarith [hbox.2.2]) hbox.2.1
  have hp0 : p = (0, 0) := Prod.ext hp1 hp2
  subst hp0
  apply subset_closure
  refine ⟨le_rfl, le_rfl, 1, 1, ProbDist.uniform, ?_⟩
  intro joint IUY₁ IVY₂ IXY₁_V IXY₂_U
  have h1 := mutualInfo_nonneg (joint.map fun z => (z.1.1, z.2.1))
  have h2 := mutualInfo_nonneg (joint.map fun z => (z.1.2.1, z.2.2))
  have h3 := condMutualInfo_nonneg (joint.map fun z => (z.1.2.2, z.2.1, z.1.2.1))
  have h4 := condMutualInfo_nonneg (joint.map fun z => (z.1.2.2, z.2.2, z.1.1))
  exact ⟨h1, h2, by linarith, by linarith⟩

/-- Corner ordering `0 ≤ R₂^M(W) ≤ R₂*(W) ≤ UV*(W)` (using proved Marton achievability
and cited `NairElGamal07`). -/
theorem corner_ordering {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (hUV : NairElGamal07 W) :
    0 ≤ cornerMarton W ∧ cornerMarton W ≤ cornerCap W ∧ cornerCap W ≤ cornerUV W := by
  have hM0 : (C₁ W, (0 : ℝ)) ∈ martonInnerBound W :=
    (mk_zero_mem_martonInnerBound_iff W (C₁ W)).2 ⟨capacity_nonneg _, le_rfl⟩
  have hC0 : (C₁ W, (0 : ℝ)) ∈ bcCapacityRegion W :=
    martonInnerBound_subset_bcCapacityRegion' W hM0
  have hU0 : (C₁ W, (0 : ℝ)) ∈ uvOuterBound W :=
    hUV.bcCapacityRegion_subset_uvOuterBound hC0
  have hMne : { R₂ : ℝ | 0 ≤ R₂ ∧ (C₁ W, R₂) ∈ martonInnerBound W }.Nonempty := ⟨0, le_rfl, hM0⟩
  have hCne : { R₂ : ℝ | 0 ≤ R₂ ∧ (C₁ W, R₂) ∈ bcCapacityRegion W }.Nonempty := ⟨0, le_rfl, hC0⟩
  have hMbdd : BddAbove { R₂ : ℝ | 0 ≤ R₂ ∧ (C₁ W, R₂) ∈ martonInnerBound W } :=
    ⟨(marginalSnd W).capacity, fun r hr => (martonInnerBound_subset_box W hr.2).2.2⟩
  have hCbdd : BddAbove { R₂ : ℝ | 0 ≤ R₂ ∧ (C₁ W, R₂) ∈ bcCapacityRegion W } :=
    ⟨(marginalSnd W).capacity, fun r hr => (bcCapacityRegion_subset_box W hr.2).2.2⟩
  have hUbdd : BddAbove { R₂ : ℝ | 0 ≤ R₂ ∧ (C₁ W, R₂) ∈ uvOuterBound W } := by
    refine ⟨(marginalSnd W).capacity, fun r hr => ?_⟩
    have hcl : uvOuterBound W ⊆ Set.univ ×ˢ Set.Iic (marginalSnd W).capacity := by
      refine closure_minimal ?_ (isClosed_univ.prod isClosed_Iic)
      rintro ⟨r₁, r₂⟩ ⟨_, _, kU, kV, Puvx, hc⟩
      refine ⟨trivial, hc.2.1.trans ?_⟩
      exact mi_snd_le_capacity W Puvx (fun a => a.2.2) _ (fun _ => rfl) (fun a => a.2.1)
    exact (hcl hr.2).2
  refine ⟨le_csSup hMbdd ⟨le_rfl, hM0⟩,
    csSup_le_csSup hCbdd hMne fun r hr => ⟨hr.1, martonInnerBound_subset_bcCapacityRegion' W hr.2⟩,
    csSup_le_csSup hUbdd hCne fun r hr => ⟨hr.1, hUV.bcCapacityRegion_subset_uvOuterBound hr.2⟩⟩

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
