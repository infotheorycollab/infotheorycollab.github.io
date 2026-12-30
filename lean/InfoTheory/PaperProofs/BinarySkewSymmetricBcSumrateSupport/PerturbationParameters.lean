import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationMarginalRate

/-! # The shared open channel, weight, and tilt neighborhoods -/

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Problems.BinarySkewSymmetricBc

abbrev BsscPerturbationParameters :=
  (BinaryBroadcastRows × BinaryBroadcastRows) × (MartonWeight × ((Bool → ℝ) × (Bool → ℝ)))

namespace BsscPerturbationParameters

noncomputable def center : BsscPerturbationParameters :=
  ((binaryBroadcastRows binarySkewSymmetricBC, binaryBroadcastRows binarySkewSymmetricBC), martonHalfWeight, 0, 0)

def T₁ (p : BsscPerturbationParameters) : BroadcastChannel Bool Bool Bool :=
  BinaryBroadcastRows.toChannel p.1.1

def T₂ (p : BsscPerturbationParameters) : BroadcastChannel Bool Bool Bool :=
  BinaryBroadcastRows.toChannel p.1.2

def α (p : BsscPerturbationParameters) : ℝ := p.2.1
def b₁ (p : BsscPerturbationParameters) : Bool → ℝ := p.2.2.1
def b₂ (p : BsscPerturbationParameters) : Bool → ℝ := p.2.2.2

def channel (p : BsscPerturbationParameters) : BroadcastChannel (Bool × Bool) (Bool × Bool) (Bool × Bool) :=
  bcProd p.T₁ p.T₂

def tilt (p : BsscPerturbationParameters) (x : Bool × Bool) : ℝ := p.b₁ x.1 + p.b₂ x.2

noncomputable def bound (p : BsscPerturbationParameters) : ℝ :=
  dualFuncB p.T₁ p.α p.b₁ + dualFuncB p.T₂ p.α p.b₂

@[simp] theorem T₁_center : T₁ center = binarySkewSymmetricBC := binaryBroadcastRows_toChannel _
@[simp] theorem T₂_center : T₂ center = binarySkewSymmetricBC := binaryBroadcastRows_toChannel _
@[simp] theorem α_center : α center = 1 / 2 := rfl
@[simp] theorem b₁_center : b₁ center = 0 := rfl
@[simp] theorem b₂_center : b₂ center = 0 := rfl
@[simp] theorem tilt_center : tilt center = 0 := by
  funext x
  change (0 : ℝ) + 0 = 0
  exact zero_add _

theorem continuous_T₁ (x : Bool) (y : Bool × Bool) :
    Continuous (fun p : BsscPerturbationParameters => p.T₁.trans x y) :=
  (continuous_apply y).comp <| continuous_subtype_val.comp <|
    (continuous_apply x).comp (continuous_fst.comp continuous_fst)

theorem continuous_T₂ (x : Bool) (y : Bool × Bool) :
    Continuous (fun p : BsscPerturbationParameters => p.T₂.trans x y) :=
  (continuous_apply y).comp <| continuous_subtype_val.comp <|
    (continuous_apply x).comp (continuous_snd.comp continuous_fst)

theorem continuous_α : Continuous α := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)

theorem weight_mem (p : BsscPerturbationParameters) : p.α ∈ Set.Icc 0 1 := p.2.1.property

theorem continuous_b₁ (x : Bool) : Continuous (fun p : BsscPerturbationParameters => p.b₁ x) :=
  (continuous_apply x).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))

theorem continuous_b₂ (x : Bool) : Continuous (fun p : BsscPerturbationParameters => p.b₂ x) :=
  (continuous_apply x).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

theorem continuous_channel (x : Bool × Bool) (y : (Bool × Bool) × (Bool × Bool)) :
    Continuous (fun p : BsscPerturbationParameters => p.channel.trans x y) :=
  (continuous_T₁ x.1 (y.1.1, y.2.1)).mul (continuous_T₂ x.2 (y.1.2, y.2.2))

theorem continuous_tilt (x : Bool × Bool) :
    Continuous (fun p : BsscPerturbationParameters => p.tilt x) :=
  (continuous_b₁ x.1).add (continuous_b₂ x.2)

end BsscPerturbationParameters

set_option maxHeartbeats 800000 in
/-- A local tilted-dual equality at the BSSC center gives one open
marginal-channel neighborhood for both factors, one open neighborhood
of one half inside `(0,1)`, and one open tilt neighborhood for both tilts. -/
theorem bssc_open_marginal_dual_neighborhood
    (hLocal : ∀ᶠ p in 𝓝 BsscPerturbationParameters.center, dualFuncB p.channel p.α p.tilt = p.bound) :
    ∃ (N : Set BinaryBroadcastMarginals) (W : Set ℝ) (V : Set (Bool → ℝ)),
      IsOpen N ∧ binaryBroadcastMarginals binarySkewSymmetricBC ∈ N ∧
      IsOpen W ∧ (1 / 2 : ℝ) ∈ W ∧ W ⊆ Set.Ioo 0 1 ∧ IsOpen V ∧ (0 : Bool → ℝ) ∈ V ∧
      ∀ T₁ : BroadcastChannel Bool Bool Bool, binaryBroadcastMarginals T₁ ∈ N →
        ∀ T₂ : BroadcastChannel Bool Bool Bool, binaryBroadcastMarginals T₂ ∈ N →
          ∀ α ∈ W, ∀ b₁ ∈ V, ∀ b₂ ∈ V,
            dualFuncB (bcProd T₁ T₂) α (fun x => b₁ x.1 + b₂ x.2) =
              dualFuncB T₁ α b₁ + dualFuncB T₂ α b₂ := by
  let C := binaryBroadcastRows binarySkewSymmetricBC
  obtain ⟨U, hU, A, hA, hUV⟩ := mem_nhds_prod_iff.mp hLocal
  obtain ⟨U₁, hU₁, U₂, hU₂, hUprod⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨A₀, hA₀, B, hB, hAprod⟩ := mem_nhds_prod_iff.mp hA
  obtain ⟨B₁, hB₁, B₂, hB₂, hBprod⟩ := mem_nhds_prod_iff.mp hB
  obtain ⟨U₁', hU₁Sub, hU₁Open, hCU₁⟩ := mem_nhds_iff.mp hU₁
  obtain ⟨U₂', hU₂Sub, hU₂Open, hCU₂⟩ := mem_nhds_iff.mp hU₂
  obtain ⟨W₀, hW₀Sub, hW₀Open, hW₀Half⟩ := mem_nhds_iff.mp hA₀
  have hWOpen : @IsOpen _ (TopologicalSpace.induced (Subtype.val : MartonWeight → ℝ)
      inferInstance) W₀ := hW₀Open
  obtain ⟨W₁, hW₁Open, hW₁Eq⟩ := isOpen_induced_iff.mp hWOpen
  let W := W₁ ∩ Set.Ioo (0 : ℝ) 1
  have hW₁Half : (1 / 2 : ℝ) ∈ W₁ := by
    change martonHalfWeight ∈ Subtype.val ⁻¹' W₁
    rw [hW₁Eq]
    exact hW₀Half
  obtain ⟨V₁, hV₁Sub, hV₁Open, hV₁Zero⟩ := mem_nhds_iff.mp hB₁
  obtain ⟨V₂, hV₂Sub, hV₂Open, hV₂Zero⟩ := mem_nhds_iff.mp hB₂
  obtain ⟨N, hN, hNCenter, hLift⟩ := bssc_marginal_neighborhood_inside_rows
    (hU₁Open.inter hU₂Open) ⟨hCU₁, hCU₂⟩
  refine ⟨N, W, V₁ ∩ V₂, hN, hNCenter, hW₁Open.inter isOpen_Ioo,
    ⟨hW₁Half, by constructor <;> norm_num⟩, fun _ h => h.2, hV₁Open.inter hV₂Open,
    ⟨hV₁Zero, hV₂Zero⟩, ?_⟩
  intro T₁ hT₁ T₂ hT₂ α hα b₁ hb₁ b₂ hb₂
  have hRow (T : BroadcastChannel Bool Bool Bool) (hT : binaryBroadcastMarginals T ∈ N) :
      binaryBroadcastRows T ∈ U₁' ∩ U₂' := by
    apply hLift
    change binaryBroadcastMarginals (BinaryBroadcastRows.toChannel (binaryBroadcastRows T)) ∈ N
    simpa only [binaryBroadcastRows_toChannel] using hT
  let a : MartonWeight := ⟨α, hα.2.1.le, hα.2.2.le⟩
  let p : BsscPerturbationParameters := ((binaryBroadcastRows T₁, binaryBroadcastRows T₂), a, b₁, b₂)
  have ha : a ∈ A₀ := by
    apply hW₀Sub
    rw [← hW₁Eq]
    exact hα.1
  have hθ : p ∈ U ×ˢ A := ⟨hUprod ⟨hU₁Sub (hRow T₁ hT₁).1, hU₂Sub (hRow T₂ hT₂).2⟩,
    hAprod ⟨ha, hBprod ⟨hV₁Sub hb₁.1, hV₂Sub hb₂.2⟩⟩⟩
  have hEq := hUV hθ
  change dualFuncB (bcProd (BinaryBroadcastRows.toChannel (binaryBroadcastRows T₁))
      (BinaryBroadcastRows.toChannel (binaryBroadcastRows T₂))) α (fun x => b₁ x.1 + b₂ x.2) =
    dualFuncB (BinaryBroadcastRows.toChannel (binaryBroadcastRows T₁)) α b₁ +
      dualFuncB (BinaryBroadcastRows.toChannel (binaryBroadcastRows T₂)) α b₂ at hEq
  simpa only [binaryBroadcastRows_toChannel] using hEq

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  let declaration := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_open_marginal_dual_neighborhood
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"
