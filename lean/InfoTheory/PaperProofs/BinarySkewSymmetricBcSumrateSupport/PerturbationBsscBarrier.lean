import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationActiveContact
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationChartRelabel
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationBarrierContact

/-! # The actual BSSC barriers and their mirror charts -/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.BinarySkewSymmetricBc
open BsscPerturbationParameters

/-- The receiver order for a column barrier, including the reflected row barrier. -/
def bsscBarrierChannel (mirror : Bool) (θ : BsscPerturbationParameters) :
    BroadcastChannel (Bool × Bool) (Bool × Bool) (Bool × Bool) :=
  if mirror then bcSwap θ.channel else θ.channel

def bsscBarrierWeight (mirror : Bool) (θ : BsscPerturbationParameters) : ℝ :=
  if mirror then 1 - θ.α else θ.α

/-- The old face with its original auxiliary ordering. -/
def bsscBarrierBaseEncoder (mirror : Bool) (f : Fin 2 → Fin 3 → Bool × Bool) (u v : Fin 2) :
    Bool × Bool :=
  if mirror then f v u.castSucc else f u v.castSucc

noncomputable def bsscBarrierBaseLaw (mirror : Bool) (P : ProbDist (Fin 2 × Fin 2)) :
    ChartLaw (Fin 2 × Fin 2) :=
  if mirror then chartMap Prod.swap (ProbDist.toChartLaw P) else ProbDist.toChartLaw P

private theorem continuous_bsscBarrierChannel (mirror : Bool) (x : Bool × Bool)
    (y : (Bool × Bool) × (Bool × Bool)) :
    Continuous (fun θ : BsscPerturbationParameters => (bsscBarrierChannel mirror θ).trans x y) := by
  cases mirror
  · exact continuous_channel x y
  · exact continuous_channel x (y.2, y.1)

private theorem continuous_bsscBarrierWeight (mirror : Bool) : Continuous (bsscBarrierWeight mirror) := by
  cases mirror
  · exact continuous_α
  · exact continuous_const.sub continuous_α

private theorem bsscBarrierWeight_mem (mirror : Bool) (θ : BsscPerturbationParameters) :
    bsscBarrierWeight mirror θ ∈ Set.Icc 0 1 := by
  cases mirror
  · exact weight_mem θ
  · exact ⟨sub_nonneg.mpr (weight_mem θ).2, by change 1 - θ.α ≤ 1; linarith [(weight_mem θ).1]⟩

private theorem barrierFaceLaw_objective {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (f : Fin 2 → Fin 3 → X)
    (P : ProbDist (Fin 2 × Fin 2)) :
    dualFuncG T α b (barrierEncodedLaw f (barrierFaceLaw P)) =
      deterministicChartValue T α b (fun u v => f u v.castSucc) (ProbDist.toChartLaw P) := by
  let Q := P.map (fun uv : Fin 2 × Fin 2 => (uv.1, uv.2, f uv.1 uv.2.castSucc))
  change _ = dualFuncG T α b Q
  rw [← dualFuncG_map_aux_injective T α b Q id Fin.castSucc Function.injective_id
    (Fin.castSucc_injective 2)]
  simp only [Q, barrierEncodedLaw, barrierFaceLaw, Bridge.map_comp_eq, Function.comp_def, id_eq]

private theorem bsscBarrierBaseLaw_objective (mirror : Bool) (θ : BsscPerturbationParameters)
    (f : Fin 2 → Fin 3 → Bool × Bool) (P : ProbDist (Fin 2 × Fin 2)) :
    dualFuncG (bsscBarrierChannel mirror θ) (bsscBarrierWeight mirror θ) θ.tilt
        (barrierEncodedLaw f (barrierFaceLaw P)) =
      deterministicChartValue θ.channel θ.α θ.tilt (bsscBarrierBaseEncoder mirror f)
        (bsscBarrierBaseLaw mirror P) := by
  rw [barrierFaceLaw_objective]
  cases mirror
  · rfl
  · have h := deterministicChartValue_relabel_swap θ.channel θ.α θ.tilt
      (bsscBarrierBaseEncoder true f) (Equiv.refl _) (Equiv.refl _) (bsscBarrierBaseLaw true P)
    change deterministicChartValue (bcSwap θ.channel) (1 - θ.α) θ.tilt
      (fun u v => f u v.castSucc) (chartMap Prod.swap (chartMap Prod.swap (ProbDist.toChartLaw P))) = _ at h
    have hLaw : chartMap Prod.swap (chartMap Prod.swap (ProbDist.toChartLaw P)) = ProbDist.toChartLaw P := by
      apply Subtype.ext
      change ((P.map Prod.swap).map Prod.swap).pmf = P.pmf
      have hSwap : (Prod.swap ∘ Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2) = id := by
        funext uv
        rcases uv with ⟨u, v⟩
        rfl
      rw [Bridge.map_comp_eq, hSwap]
      classical
      funext x
      simp only [ProbDist.map, id_eq]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    rwa [hLaw] at h

private theorem bsscBarrierBaseFull (mirror : Bool) (f : Fin 2 → Fin 3 → Bool × Bool)
    (role : BsscProductEncoding (bsscBarrierBaseEncoder mirror f)) :
    ∀ x, ∃ u v : Fin 2, f u v.castSucc = x := by
  let g (uv : Fin 2 × Fin 2) := bsscBarrierBaseEncoder mirror f uv.1 uv.2
  have hInj : Function.Injective g := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    have hU : role.labelU u = role.labelU u' := by
      rw [role.pointsU u v, role.pointsU u' v']
      change bsscBarrierBaseEncoder mirror f u v = bsscBarrierBaseEncoder mirror f u' v' at h
      rw [h]
    have hV : role.labelV v = role.labelV v' := by
      rw [role.pointsV u v, role.pointsV u' v']
      change bsscBarrierBaseEncoder mirror f u v = bsscBarrierBaseEncoder mirror f u' v' at h
      rw [h]
    exact Prod.ext (role.injectiveU hU) (role.injectiveV hV)
  have hSurj := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hInj, by decide⟩).2
  intro x
  obtain ⟨⟨u, v⟩, h⟩ := hSurj x
  cases mirror
  · exact ⟨u, v, h⟩
  · exact ⟨v, u, h⟩

private theorem bssc_center_channel_positive_y (y : Bool × Bool) :
    ∃ x z, 0 < (channel center).trans x (y, z) := by
  refine ⟨(true, true), (true, true), ?_⟩
  rcases y with ⟨y₁, y₂⟩
  cases y₁ <;> cases y₂ <;> norm_num [channel_center, bcProd, binarySkewSymmetricBC]

private theorem bssc_center_channel_positive_z (z : Bool × Bool) :
    ∃ x y, 0 < (channel center).trans x (y, z) := by
  refine ⟨(false, false), (false, false), ?_⟩
  rcases z with ⟨z₁, z₂⟩
  cases z₁ <;> cases z₂ <;> norm_num [channel_center, bcProd, binarySkewSymmetricBC]

/-- The certified attached cone of H2 after relabeling its old face into
the first two columns. In the mirrored case the old rows are transposed
into columns by exchanging the receivers and auxiliaries. -/
structure BsscAttachedCone (mirror : Bool) (f : Fin 2 → Fin 3 → Bool × Bool) where
  role : BsscProductEncoding (bsscBarrierBaseEncoder mirror f)
  barrier : TwoByThreeBarrierCertificate (bsscBarrierChannel mirror center) (bsscBarrierWeight mirror center)
    (tilt center) f
  centerLaw : ProbDist (Fin 2 × Fin 2)
  center_prior : (ChartLaw.toProbDist (bsscBarrierBaseLaw mirror centerLaw)).map
    (fun uv => bsscBarrierBaseEncoder mirror f uv.1 uv.2) = bsscProductCenter role.first role.second
  center_in_base : centerLaw.pmf ∈ barrier.base
  full_support : ∀ p : ProbDist (Fin 2 × Fin 2), p.pmf ∈ barrier.base → ∀ uv, 0 < p.pmf uv

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
/-- The certified two-by-three or transposed three-by-two cone yields the
local upper bound at each of its center contacts. -/
theorem eventually_bssc_attached_cone_le (mirror : Bool) (f : Fin 2 → Fin 3 → Bool × Bool)
    (cert : BsscAttachedCone mirror f)
    (hGJNW : GengJogNairWang13 binarySkewSymmetricBC) (hH1 : BsscActiveCenterCertificate)
    (q : ChartLaw (Fin 2 × Fin 3)) (hq : barrierColumnMass q.val ≤ cert.barrier.height)
    (hqBase : normalizedBarrierFace q.val ∈ cert.barrier.base)
    (hContact : bound center ≤ deterministicChartValue (bsscBarrierChannel mirror center)
      (bsscBarrierWeight mirror center) (tilt center) f q) :
    ∃ W : Set (ChartLaw (Fin 2 × Fin 3)), IsOpen W ∧ q ∈ W ∧
      ∀ᶠ θ in 𝓝 center, ∀ q' ∈ W,
        deterministicChartValue (bsscBarrierChannel mirror θ) (bsscBarrierWeight mirror θ) θ.tilt f q' ≤ θ.bound := by
  let J (p : ProbDist (Fin 2 × Fin 2)) :=
    bcDualJoint (bsscBarrierChannel mirror center) (barrierEncodedLaw f (barrierFaceLaw p))
  have hPos (p : ProbDist (Fin 2 × Fin 2)) (hp : p.pmf ∈ cert.barrier.base) :
      (∀ y, 0 < ((J p).map (fun j => j.2.1)).pmf y) ∧
      (∀ z, 0 < ((J p).map (fun j => j.2.2)).pmf z) :=
    barrier_face_output_pos (bsscBarrierChannel mirror center) f p (cert.full_support p hp)
      (bsscBarrierBaseFull mirror f cert.role)
      (by cases mirror; exact bssc_center_channel_positive_y; exact bssc_center_channel_positive_z)
      (by cases mirror; exact bssc_center_channel_positive_z; exact bssc_center_channel_positive_y)
  have hY (p : ProbDist (Fin 2 × Fin 2)) (hp : p.pmf ∈ cert.barrier.base) (y : Bool × Bool) :
      0 < ((bcDualJoint (bsscBarrierChannel mirror center)
        (barrierEncodedLaw f (barrierFaceLaw p))).map (fun j => j.2.1)).pmf y := by
    change 0 < ((J p).map (fun j => j.2.1)).pmf y
    exact (hPos p hp).1 y
  have hZ (p : ProbDist (Fin 2 × Fin 2)) (hp : p.pmf ∈ cert.barrier.base) (z : Bool × Bool) :
      0 < ((bcDualJoint (bsscBarrierChannel mirror center)
        (barrierEncodedLaw f (barrierFaceLaw p))).map (fun j => j.2.2)).pmf z := by
    change 0 < ((J p).map (fun j => j.2.2)).pmf z
    exact (hPos p hp).2 z
  refine eventually_barrier_chart_contact_le (Θ := BsscPerturbationParameters)
    (X := Bool × Bool) (Y := Bool × Bool) (Z := Bool × Bool)
    (bsscBarrierChannel mirror) (bsscBarrierWeight mirror) tilt bound center f cert.barrier
    (continuous_bsscBarrierChannel mirror) (continuous_bsscBarrierWeight mirror)
    (bsscBarrierWeight_mem mirror) continuous_tilt hY hZ ?_ ?_ q hq hqBase hContact
  · intro p
    rw [bsscBarrierBaseLaw_objective]
    have hRole := cert.role.objective_eq (channel center) (α center) (tilt center)
      (ChartLaw.toProbDist (bsscBarrierBaseLaw mirror p))
    let Q := (ChartLaw.toProbDist (bsscBarrierBaseLaw mirror p)).map
      (fun uv => bsscBarrierBaseEncoder mirror f uv.1 uv.2)
    have hEq : deterministicChartValue (channel center) (α center) (tilt center)
        (bsscBarrierBaseEncoder mirror f) (bsscBarrierBaseLaw mirror p) =
      bsscProductBranchValue cert.role.first cert.role.second (channel center) (α center) (tilt center) Q :=
      hRole
    rw [hEq, channel_center, α_center, tilt_center, bound_center]
    rw [← bsscProductCenter_value hGJNW cert.role.first cert.role.second]
    by_cases h : Q = bsscProductCenter cert.role.first cert.role.second
    · rw [h]
    · exact ((hH1 cert.role.first cert.role.second).1 _ h).le
  · intro p hp
    rw [bsscBarrierBaseLaw_objective] at hp
    obtain ⟨W, hW, hpW, hLocal⟩ := eventually_bssc_active_chart_le cert.role hGJNW hH1 _ hp
    let G (p' : ChartLaw (Fin 2 × Fin 2)) := bsscBarrierBaseLaw mirror (ChartLaw.toProbDist p')
    have hG : Continuous G := by
      cases mirror
      · exact continuous_id
      · exact continuous_chartMap Prod.swap
    have hb : ∃ B, IsOpen B ∧ (Subtype.val : ChartLaw (Fin 2 × Fin 2) → _) ⁻¹' B = G ⁻¹' W :=
      isOpen_induced_iff.mp (hW.preimage hG)
    obtain ⟨B, hB, hBW⟩ := hb
    refine ⟨B, hB, ?_, hLocal.mono ?_⟩
    · change ProbDist.toChartLaw p ∈ Subtype.val ⁻¹' B
      rw [hBW]
      exact hpW
    · intro θ hθ p' hp'
      rw [bsscBarrierBaseLaw_objective]
      apply hθ (G (ProbDist.toChartLaw p'))
      change ProbDist.toChartLaw p' ∈ G ⁻¹' W
      rwa [← hBW]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  let declaration := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_bssc_attached_cone_le
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"
