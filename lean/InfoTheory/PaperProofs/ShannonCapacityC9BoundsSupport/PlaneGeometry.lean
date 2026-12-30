import InfoTheory.Known.ZeroError
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Base Plane Geometry in `C_9^{⊠ 3}` and Syndrome-Degree Law (Lemma 1)

Formalizes the geometry of the 72 maximum linear planes in `C_9^{⊠ 3}` and proves
Lemma 1 (`lem:syndrome`).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.PlaneGeometry

open InfoTheory InfoTheory.Known

/-- Vertex type of `C_9^{⊠ 3}`. -/
abbrev V3 := Fin 3 → ZMod 9

/-- The graph `C_9^{⊠ 3}`. -/
abbrev G3 : SimpleGraph V3 := strongPower (cycleGraph 9) 3

/-- Helper to construct a `V3` vertex from three `ZMod 9` coordinates. -/
def mkV3 (x y z : ZMod 9) : V3 := ![x, y, z]

@[simp] lemma mkV3_0 (x y z : ZMod 9) : mkV3 x y z 0 = x := rfl
@[simp] lemma mkV3_1 (x y z : ZMod 9) : mkV3 x y z 1 = y := rfl
@[simp] lemma mkV3_2 (x y z : ZMod 9) : mkV3 x y z 2 = z := rfl

lemma v3_eta (v : V3) : mkV3 (v 0) (v 1) (v 2) = v := by
  funext i; fin_cases i <;> rfl

/-- Confusability in `C_9`. -/
def conf9 (a b : ZMod 9) : Bool :=
  decide (a - b = 0 ∨ a - b = 1 ∨ a - b = 8)

lemma conf9_iff {a b : ZMod 9} :
    conf9 a b = true ↔ (a = b ∨ (cycleGraph 9).Adj a b) := by
  simp only [conf9, decide_eq_true_eq]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (sub_eq_zero.mp h)
    · by_cases hab : a = b
      · exact Or.inl hab
      · exact Or.inr ⟨hab, Or.inl h⟩
    · by_cases hab : a = b
      · exact Or.inl hab
      · refine Or.inr ⟨hab, Or.inr ?_⟩
        have h8 : (8 : ZMod 9) = -1 := by decide
        rw [h8] at h
        calc b - a = -(a - b) := (neg_sub a b).symm
          _ = -(-1) := by rw [h]
          _ = 1 := neg_neg 1
  · rintro (rfl | ⟨_, h | h⟩)
    · exact Or.inl (sub_self a)
    · exact Or.inr (Or.inl h)
    · right; right
      have h8 : (-1 : ZMod 9) = 8 := by decide
      calc a - b = -(b - a) := (neg_sub b a).symm
        _ = -1 := by rw [h]
        _ = 8 := h8

/-- Confusability in `C_9^{⊠ 3}`. -/
def conf3 (u v : V3) : Prop :=
  u = v ∨ G3.Adj u v

instance : DecidableRel conf3 := fun u v =>
  decidable_of_iff (conf9 (u 0) (v 0) = true ∧ conf9 (u 1) (v 1) = true ∧ conf9 (u 2) (v 2) = true) <| by
    simp only [conf9_iff, conf3, G3, strongPower]
    constructor
    · rintro ⟨h0, h1, h2⟩
      by_cases huv : u = v
      · exact Or.inl huv
      · refine Or.inr ⟨huv, fun i => ?_⟩
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
    · rintro (rfl | ⟨_, h⟩)
      · exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨h 0, h 1, h 2⟩

lemma conf3_iff {u v : V3} :
    conf3 u v ↔ ∀ i : Fin 3, u i - v i = 0 ∨ u i - v i = 1 ∨ u i - v i = 8 := by
  have h1 : conf3 u v ↔ ∀ i : Fin 3, u i = v i ∨ (cycleGraph 9).Adj (u i) (v i) := by
    constructor
    · rintro (rfl | ⟨_, h⟩)
      · intro i; exact Or.inl rfl
      · exact h
    · intro h
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr ⟨huv, h⟩
  rw [h1]
  refine forall_congr' fun i => ?_
  rw [← conf9_iff, conf9, decide_eq_true_eq]

lemma conf3_symm {u v : V3} (h : conf3 u v) : conf3 v u := by
  rcases h with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr ((G3.adj_comm u v).mp hadj)

lemma conf3_refl (u : V3) : conf3 u u := Or.inl rfl

/-! ## The 72 Maximum Linear Planes `B_{a,b,t}` -/

/-- Valid slope pairs `(a, b)` for maximum planes `x + a*y + b*z = t (mod 9)`. -/
def isPlaneSlope (a b : ZMod 9) : Prop :=
  ((a = 2 ∨ a = 7) ∧ (b = 4 ∨ b = 5)) ∨ ((a = 4 ∨ a = 5) ∧ (b = 2 ∨ b = 7))

instance : DecidableRel isPlaneSlope := fun a b => by
  unfold isPlaneSlope; infer_instance

/-- The 8 valid slope pairs. -/
def planeSlopes : Finset (ZMod 9 × ZMod 9) :=
  Finset.univ.filter fun p => isPlaneSlope p.1 p.2

/-- The 72 parameter triples `(a, b, t)`. -/
def planeParams : Finset ((ZMod 9 × ZMod 9) × ZMod 9) :=
  planeSlopes ×ˢ Finset.univ

/-- Linear plane `B_{a,b,t} = {(x, y, z) ∈ Z_9^3 : x + a*y + b*z = t}`. -/
def plane (a b t : ZMod 9) : Finset V3 :=
  Finset.univ.filter fun v => v 0 + a * v 1 + b * v 2 = t

lemma mem_plane {a b t : ZMod 9} {v : V3} :
    v ∈ plane a b t ↔ v 0 + a * v 1 + b * v 2 = t := by
  simp [plane]

/-- The family `ℬ` of all 72 maximum planes. -/
def allPlanes : Finset (Finset V3) :=
  planeParams.image fun p => plane p.1.1 p.1.2 p.2

lemma mem_allPlanes_iff {B : Finset V3} :
    B ∈ allPlanes ↔ ∃ a b t : ZMod 9, isPlaneSlope a b ∧ B = plane a b t := by
  simp only [allPlanes, Finset.mem_image, planeParams, Finset.mem_product, planeSlopes,
    Finset.mem_filter, Finset.mem_univ, true_and, and_true]
  constructor
  · rintro ⟨⟨⟨a, b⟩, t⟩, hab, rfl⟩
    exact ⟨a, b, t, hab, rfl⟩
  · rintro ⟨a, b, t, hab, rfl⟩
    exact ⟨((a, b), t), hab, rfl⟩

lemma planeSlopes_card : planeSlopes.card = 8 := by decide

lemma planeParams_card : planeParams.card = 72 := by
  rw [planeParams, Finset.card_product, planeSlopes_card, Finset.card_univ, ZMod.card]

/-- Distinct parameter triples `(a, b, t)` produce distinct planes. -/
lemma plane_injective (a₁ b₁ t₁ a₂ b₂ t₂ : ZMod 9)
    (h : plane a₁ b₁ t₁ = plane a₂ b₂ t₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ t₁ = t₂ := by
  have hmem : ∀ v : V3, v 0 + a₁ * v 1 + b₁ * v 2 = t₁ ↔ v 0 + a₂ * v 1 + b₂ * v 2 = t₂ := by
    intro v; simpa [mem_plane] using Finset.ext_iff.mp h v
  have ht : t₁ = t₂ := by
    have := (hmem (mkV3 t₁ 0 0)).mp (by simp)
    simpa using this
  subst ht
  have ha : a₁ = a₂ := by
    have := (hmem (mkV3 (t₁ - a₁) 1 0)).mp (by simp)
    simp only [mkV3_0, mkV3_1, mkV3_2, mul_one, mul_zero, add_zero] at this
    linear_combination -this
  have hb : b₁ = b₂ := by
    have := (hmem (mkV3 (t₁ - b₁) 0 1)).mp (by simp)
    simp only [mkV3_0, mkV3_1, mkV3_2, mul_zero, add_zero, mul_one] at this
    linear_combination -this
  exact ⟨ha, hb, rfl⟩

/-- There are precisely 72 maximum planes in `ℬ`. -/
theorem allPlanes_card : allPlanes.card = 72 := by
  unfold allPlanes
  rw [Finset.card_image_of_injective]
  · exact planeParams_card
  · rintro ⟨⟨a₁, b₁⟩, t₁⟩ ⟨⟨a₂, b₂⟩, t₂⟩ h
    obtain ⟨rfl, rfl, rfl⟩ := plane_injective a₁ b₁ t₁ a₂ b₂ t₂ h
    rfl

/-- Every plane `B_{a,b,t}` has cardinality 81. -/
theorem plane_card (a b t : ZMod 9) : (plane a b t).card = 81 := by
  have hEq : plane a b t = (Finset.univ : Finset (ZMod 9 × ZMod 9)).image
      (fun p => mkV3 (t - a * p.1 - b * p.2) p.1 p.2) := by
    ext v
    simp only [mem_plane, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hv
      refine ⟨(v 1, v 2), ?_⟩
      funext i
      fin_cases i
      · simp [mkV3]; linear_combination -hv
      · rfl
      · rfl
    · rintro ⟨⟨y, z⟩, rfl⟩
      simp [mkV3]; ring
  rw [hEq, Finset.card_image_of_injective]
  · simp [Fintype.card_prod, ZMod.card]
  · rintro ⟨y₁, z₁⟩ ⟨y₂, z₂⟩ h
    have h1 : y₁ = y₂ := by simpa using congrFun h 1
    have h2 : z₁ = z₂ := by simpa using congrFun h 2
    exact Prod.ext h1 h2

private lemma slope_diff_zero :
    ∀ a : ZMod 9, ∀ b : ZMod 9, isPlaneSlope a b →
    ∀ d0 d1 d2 : ZMod 9,
      (d0 = 0 ∨ d0 = 1 ∨ d0 = 8) →
      (d1 = 0 ∨ d1 = 1 ∨ d1 = 8) →
      (d2 = 0 ∨ d2 = 1 ∨ d2 = 8) →
      d0 + a * d1 + b * d2 = 0 → d0 = 0 ∧ d1 = 0 ∧ d2 = 0 := by
  decide

/-- Every plane `B_{a,b,t}` with valid slope `(a, b)` is independent in `C_9^{⊠ 3}`. -/
theorem plane_isIndepSet {a b t : ZMod 9} (hab : isPlaneSlope a b) :
    IsIndepSet G3 (plane a b t) := by
  intro u hu v hv hadj
  have hconf : conf3 u v := Or.inr hadj
  rw [conf3_iff] at hconf
  rw [mem_plane] at hu hv
  have hsum : (u 0 - v 0) + a * (u 1 - v 1) + b * (u 2 - v 2) = 0 := by
    linear_combination hu - hv
  have hz := slope_diff_zero a b hab (u 0 - v 0) (u 1 - v 1) (u 2 - v 2)
    (hconf 0) (hconf 1) (hconf 2) hsum
  apply hadj.1
  funext i
  fin_cases i
  · exact sub_eq_zero.mp hz.1
  · exact sub_eq_zero.mp hz.2.1
  · exact sub_eq_zero.mp hz.2.2

/-- Two-layer slice `D_{i, j} = {v ∈ Z_9^3 : v_i ∈ {j, j+1}}`. -/
def twoLayerSlice3 (i : Fin 3) (j : ZMod 9) : Finset V3 :=
  Finset.univ.filter fun v => v i = j ∨ v i = j + 1

/-- Every plane `B_{a,b,t}` with valid slope meets every two-layer slice in exactly 18 points. -/
theorem plane_slice_card {a b t : ZMod 9} (hab : isPlaneSlope a b) (i : Fin 3) (j : ZMod 9) :
    (plane a b t ∩ twoLayerSlice3 i j).card = 18 := by
  have hlayer : ∀ c : ZMod 9, ((plane a b t).filter fun v => v i = c).card = 9 := by
    intro c
    have ha_unit : IsUnit a := by
      rcases hab with ⟨ha | ha, _⟩ | ⟨ha | ha, _⟩ <;> subst ha <;> decide
    fin_cases i
    · obtain ⟨ua, hua⟩ := ha_unit
      let f : ZMod 9 → V3 := fun z => mkV3 c (ua⁻¹ * (t - c - b * z)) z
      have hf_inj : Function.Injective f := fun z₁ z₂ h => by simpa [f] using congrFun h 2
      have hEq : (plane a b t).filter (fun v => v ⟨0, by decide⟩ = c) = Finset.univ.image f := by
        ext v
        simp only [Finset.mem_filter, mem_plane, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hv, h0⟩
          have h0' : v 0 = c := h0
          refine ⟨v 2, ?_⟩
          funext k; fin_cases k
          · simp [f, h0']
          · simp only [f, mkV3_1]
            have : (ua : ZMod 9) * v 1 = t - c - b * v 2 := by
              rw [hua, ← h0']; linear_combination hv
            calc (ua⁻¹ : (ZMod 9)ˣ) * (t - c - b * v 2)
                = (ua⁻¹ : (ZMod 9)ˣ) * ((ua : ZMod 9) * v 1) := by rw [this]
              _ = v 1 := by simp [← mul_assoc]
          · simp [f]
        · rintro ⟨z, rfl⟩
          refine ⟨?_, by simp [f]⟩
          simp only [f, mkV3_0, mkV3_1, mkV3_2, ← hua]
          have hmul : (ua : ZMod 9) * ((ua⁻¹ : (ZMod 9)ˣ) * (t - c - b * z)) = t - c - b * z := by
            simp [← mul_assoc]
          rw [hmul]; ring
      rw [hEq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, ZMod.card]
    · let f : ZMod 9 → V3 := fun z => mkV3 (t - a * c - b * z) c z
      have hf_inj : Function.Injective f := fun z₁ z₂ h => by simpa [f] using congrFun h 2
      have hEq : (plane a b t).filter (fun v => v ⟨1, by decide⟩ = c) = Finset.univ.image f := by
        ext v
        simp only [Finset.mem_filter, mem_plane, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hv, h1⟩
          have h1' : v 1 = c := h1
          refine ⟨v 2, ?_⟩
          funext k; fin_cases k
          · simp [f]; rw [← h1']; linear_combination -hv
          · simp [f, h1']
          · simp [f]
        · rintro ⟨z, rfl⟩
          refine ⟨?_, by simp [f]⟩
          simp [f]; ring
      rw [hEq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, ZMod.card]
    · let f : ZMod 9 → V3 := fun y => mkV3 (t - a * y - b * c) y c
      have hf_inj : Function.Injective f := fun y₁ y₂ h => by simpa [f] using congrFun h 1
      have hEq : (plane a b t).filter (fun v => v ⟨2, by decide⟩ = c) = Finset.univ.image f := by
        ext v
        simp only [Finset.mem_filter, mem_plane, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hv, h2⟩
          have h2' : v 2 = c := h2
          refine ⟨v 1, ?_⟩
          funext k; fin_cases k
          · simp [f]; rw [← h2']; linear_combination -hv
          · simp [f]
          · simp [f, h2']
        · rintro ⟨y, rfl⟩
          refine ⟨?_, by simp [f]⟩
          simp [f]; ring
      rw [hEq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, ZMod.card]
  have hdisj : Disjoint ((plane a b t).filter fun v => v i = j)
      ((plane a b t).filter fun v => v i = j + 1) := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    have h01 : (0 : ZMod 9) ≠ 1 := by decide
    apply h01
    linear_combination h2 - h1
  have hunion : plane a b t ∩ twoLayerSlice3 i j =
      ((plane a b t).filter fun v => v i = j) ∪ ((plane a b t).filter fun v => v i = j + 1) := by
    ext v
    simp [twoLayerSlice3, and_or_left]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hlayer j, hlayer (j + 1)]

/-- Helper: for any nonzero `(c₁, c₂, d) ∈ Z_9^3`, the number of solutions `(y, z) ∈ Z_9^2`
    to `c₁ * y + c₂ * z = d` lies in `{0, 9, 27}`. -/
private lemma linear_eq_count_mem (c₁ c₂ d : ZMod 9) (hne : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ d ≠ 0) :
    let cnt := ((Finset.univ : Finset (ZMod 9 × ZMod 9)).filter
      fun p => c₁ * p.1 + c₂ * p.2 = d).card
    cnt = 0 ∨ cnt = 9 ∨ cnt = 27 := by
  by_cases h1 : IsUnit c₁
  · right; left
    obtain ⟨u, rfl⟩ := h1
    let f : ZMod 9 → ZMod 9 × ZMod 9 := fun z => (u⁻¹ * (d - c₂ * z), z)
    have hEq : (Finset.univ.filter fun p : ZMod 9 × ZMod 9 => (u : ZMod 9) * p.1 + c₂ * p.2 = d) =
        Finset.univ.image f := by
      ext ⟨y, z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq, f]
      constructor
      · intro h
        refine ⟨z, ?_, rfl⟩
        have hy : (u : ZMod 9) * y = d - c₂ * z := by linear_combination h
        calc (u⁻¹ : (ZMod 9)ˣ) * (d - c₂ * z)
            = (u⁻¹ : (ZMod 9)ˣ) * ((u : ZMod 9) * y) := by rw [hy]
          _ = y := by simp [← mul_assoc]
      · rintro ⟨z', hy, rfl⟩
        rw [← hy]
        have hmul : (u : ZMod 9) * ((u⁻¹ : (ZMod 9)ˣ) * (d - c₂ * z')) = d - c₂ * z' := by
          simp [← mul_assoc]
        rw [hmul]; ring
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_univ, ZMod.card]
  · by_cases h2 : IsUnit c₂
    · right; left
      obtain ⟨u, rfl⟩ := h2
      let f : ZMod 9 → ZMod 9 × ZMod 9 := fun y => (y, u⁻¹ * (d - c₁ * y))
      have hEq : (Finset.univ.filter fun p : ZMod 9 × ZMod 9 => c₁ * p.1 + (u : ZMod 9) * p.2 = d) =
          Finset.univ.image f := by
        ext ⟨y, z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq, f]
        constructor
        · intro h
          refine ⟨y, rfl, ?_⟩
          have hz : (u : ZMod 9) * z = d - c₁ * y := by linear_combination h
          calc (u⁻¹ : (ZMod 9)ˣ) * (d - c₁ * y)
              = (u⁻¹ : (ZMod 9)ˣ) * ((u : ZMod 9) * z) := by rw [hz]
            _ = z := by simp [← mul_assoc]
        · rintro ⟨y', rfl, hz⟩
          rw [← hz]
          have hmul : (u : ZMod 9) * ((u⁻¹ : (ZMod 9)ˣ) * (d - c₁ * y')) = d - c₁ * y' := by
            simp [← mul_assoc]
          rw [hmul]; ring
      rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, ZMod.card]
    · -- Both `c₁, c₂ ∈ {0, 3, 6}`: only 9 × 9 = 81 cases total!
      have hnotunit : ∀ x : ZMod 9, ¬ IsUnit x → x = 0 ∨ x = 3 ∨ x = 6 := by decide
      have hc1 : c₁ = 0 ∨ c₁ = 3 ∨ c₁ = 6 := hnotunit c₁ h1
      have hc2 : c₂ = 0 ∨ c₂ = 3 ∨ c₂ = 6 := hnotunit c₂ h2
      have hsmall : ∀ a ∈ ({0, 3, 6} : Finset (ZMod 9)), ∀ b ∈ ({0, 3, 6} : Finset (ZMod 9)),
          ∀ t : ZMod 9, (a ≠ 0 ∨ b ≠ 0 ∨ t ≠ 0) →
          let cnt := ((Finset.univ : Finset (ZMod 9 × ZMod 9)).filter fun p => a * p.1 + b * p.2 = t).card
          cnt = 0 ∨ cnt = 9 ∨ cnt = 27 := by decide
      exact hsmall c₁ (by simp [hc1]) c₂ (by simp [hc2]) d hne

/-- Any two distinct maximum planes intersect in `0`, `9`, or `27` points. -/
theorem plane_inter_card_mem {B₁ B₂ : Finset V3}
    (hB₁ : B₁ ∈ allPlanes) (hB₂ : B₂ ∈ allPlanes) (hne : B₁ ≠ B₂) :
    (B₁ ∩ B₂).card = 0 ∨ (B₁ ∩ B₂).card = 9 ∨ (B₁ ∩ B₂).card = 27 := by
  obtain ⟨a₁, b₁, t₁, _, rfl⟩ := mem_allPlanes_iff.mp hB₁
  obtain ⟨a₂, b₂, t₂, _, rfl⟩ := mem_allPlanes_iff.mp hB₂
  have hne' : a₁ - a₂ ≠ 0 ∨ b₁ - b₂ ≠ 0 ∨ t₁ - t₂ ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    rw [sub_eq_zero.mp h.1, sub_eq_zero.mp h.2.1, sub_eq_zero.mp h.2.2]
  have hbij : (plane a₁ b₁ t₁ ∩ plane a₂ b₂ t₂).card =
      ((Finset.univ : Finset (ZMod 9 × ZMod 9)).filter
        fun p => (a₁ - a₂) * p.1 + (b₁ - b₂) * p.2 = t₁ - t₂).card := by
    refine Finset.card_bij (fun v _ => (v 1, v 2)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_inter, mem_plane, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      linear_combination hv.1 - hv.2
    · intro v₁ hv₁ v₂ hv₂ h
      simp only [Finset.mem_inter, mem_plane] at hv₁ hv₂
      have h1 : v₁ 1 = v₂ 1 := congrArg Prod.fst h
      have h2 : v₁ 2 = v₂ 2 := congrArg Prod.snd h
      funext i; fin_cases i
      · change v₁ 0 = v₂ 0; linear_combination hv₁.1 - hv₂.1 - a₁ * h1 - b₁ * h2
      · exact h1
      · exact h2
    · rintro ⟨y, z⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨mkV3 (t₁ - a₁ * y - b₁ * z) y z, ?_, rfl⟩
      simp only [Finset.mem_inter, mem_plane, mkV3_0, mkV3_1, mkV3_2]
      exact ⟨by ring, by linear_combination -hp⟩
  rw [hbij]
  exact linear_eq_count_mem (a₁ - a₂) (b₁ - b₂) (t₁ - t₂) hne'

theorem plane_inter_card_le {B₁ B₂ : Finset V3}
    (hB₁ : B₁ ∈ allPlanes) (hB₂ : B₂ ∈ allPlanes) (hne : B₁ ≠ B₂) :
    (B₁ ∩ B₂).card ≤ 27 := by
  rcases plane_inter_card_mem hB₁ hB₂ hne with h | h | h <;> omega

/-! ## Automorphisms of `C_9^{⊠ 3}` and Single Orbit of `ℬ` -/

/-- A signed permutation + translation `(π, s, c)` on `V3` is an automorphism of `C_9^{⊠ 3}`. -/
def signedPermAut (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (c : V3) :
    SimpleGraph.Iso G3 G3 where
  toFun v i := (if s i then (1 : ZMod 9) else -1) * v (π i) + c i
  invFun w i := (if s (π.symm i) then (1 : ZMod 9) else -1) * (w (π.symm i) - c (π.symm i))
  left_inv v := by
    funext i
    simp only [Equiv.apply_symm_apply, add_sub_cancel_right]
    cases s (π.symm i)
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg]
    · simp only [↓reduceIte, one_mul]
  right_inv w := by
    funext i
    simp only [Equiv.symm_apply_apply]
    cases s i
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg, sub_add_cancel]
    · simp only [↓reduceIte, one_mul, sub_add_cancel]
  map_rel_iff' := by
    intro u v
    dsimp only [G3, strongPower]
    constructor
    · intro ⟨hne, hconf⟩
      refine ⟨fun h => hne (by rw [h]), fun i => ?_⟩
      have hi := hconf (π.symm i)
      simp only [Equiv.coe_fn_mk, Equiv.apply_symm_apply] at hi
      rw [← conf9_iff, conf9, decide_eq_true_eq] at hi ⊢
      cases hs : s (π.symm i)
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
          add_sub_add_right_eq_sub, neg_sub_neg] at hi
        rcases hi with h | h | h
        · left; linear_combination -h
        · right; right
          have h8 : (-1 : ZMod 9) = 8 := by decide
          calc u i - v i = -(v i - u i) := (neg_sub _ _).symm
            _ = -1 := by rw [h]
            _ = 8 := h8
        · right; left
          have h8 : (-8 : ZMod 9) = 1 := by decide
          calc u i - v i = -(v i - u i) := (neg_sub _ _).symm
            _ = -8 := by rw [h]
            _ = 1 := h8
      · simp only [hs, ↓reduceIte, one_mul, add_sub_add_right_eq_sub] at hi
        exact hi
    · intro ⟨hne, hconf⟩
      refine ⟨fun h => hne ?_, fun i => ?_⟩
      · funext i
        have hi := congrFun h (π.symm i)
        simp only [Equiv.coe_fn_mk, Equiv.apply_symm_apply, add_left_inj] at hi
        cases hs : s (π.symm i)
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hi
          exact neg_inj.mp hi
        · simp only [hs, ↓reduceIte, one_mul] at hi
          exact hi
      · have hi := hconf (π i)
        rw [← conf9_iff, conf9, decide_eq_true_eq] at hi ⊢
        simp only [Equiv.coe_fn_mk]
        cases hs : s i
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
            add_sub_add_right_eq_sub, neg_sub_neg]
          rcases hi with h | h | h
          · left; linear_combination -h
          · right; right
            have h8 : (-1 : ZMod 9) = 8 := by decide
            calc v (π i) - u (π i) = -(u (π i) - v (π i)) := (neg_sub _ _).symm
              _ = -1 := by rw [h]
              _ = 8 := h8
          · right; left
            have h8 : (-8 : ZMod 9) = 1 := by decide
            calc v (π i) - u (π i) = -(u (π i) - v (π i)) := (neg_sub _ _).symm
              _ = -8 := by rw [h]
              _ = 1 := h8
        · simp only [↓reduceIte, one_mul, add_sub_add_right_eq_sub]
          exact hi

@[simp] lemma signedPermAut_apply (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (c v : V3) (i : Fin 3) :
    signedPermAut π s c v i = (if s i then (1 : ZMod 9) else -1) * v (π i) + c i := rfl

/-- Reference plane `P = B_{2,4,0}`. -/
def P3 : Finset V3 := plane 2 4 0

/-- Syndrome `σ(x, y, z) = x + 2y + 4z (mod 9)`. -/
def syn3 (v : V3) : ZMod 9 := v 0 + 2 * v 1 + 4 * v 2

lemma mem_P3 {v : V3} : v ∈ P3 ↔ syn3 v = 0 := by
  simp [P3, plane, syn3]

/-- `Aut(C_9^{⊠ 3})` acts transitively on all 72 maximum planes `ℬ`. -/
theorem planes_single_orbit {B : Finset V3} (hB : B ∈ allPlanes) :
    ∃ φ : SimpleGraph.Iso G3 G3, B = P3.image φ := by
  obtain ⟨a, b, t, hab, rfl⟩ := mem_allPlanes_iff.mp hB
  -- Helper: given `φ` with `∀ u, φ u ∈ plane a b t ↔ u ∈ P3`, `plane a b t = P3.image φ`.
  have mk_orbit : ∀ φ : SimpleGraph.Iso G3 G3,
      (∀ u : V3, φ u ∈ plane a b t ↔ u ∈ P3) → plane a b t = P3.image φ := by
    intro φ hiff
    ext v
    simp only [Finset.mem_image]
    constructor
    · intro hv
      refine ⟨φ.symm v, (hiff (φ.symm v)).mp (by simpa using hv), by simp⟩
    · rintro ⟨u, hu, rfl⟩
      exact (hiff u).mpr hu
  let swap12 : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
  have hs0 : swap12 0 = 0 := by decide
  have hs1 : swap12 1 = 2 := by decide
  have hs2 : swap12 2 = 1 := by decide
  have h27 : (-2 : ZMod 9) = 7 := by decide
  have h72 : (-7 : ZMod 9) = 2 := by decide
  have h45 : (-4 : ZMod 9) = 5 := by decide
  have h54 : (-5 : ZMod 9) = 4 := by decide
  rcases hab with ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ <;> subst ha hb
  · refine ⟨signedPermAut 1 ![true, true, true] (mkV3 t 0 0), mk_orbit _ fun u => ?_⟩
    simp only [mem_plane, mem_P3, syn3, signedPermAut_apply, Equiv.Perm.one_apply, mkV3_0, mkV3_1,
      mkV3_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ↓reduceIte, one_mul, add_zero]
    constructor <;> intro h <;> linear_combination h
  · refine ⟨signedPermAut 1 ![true, true, false] (mkV3 t 0 0), mk_orbit _ fun u => ?_⟩
    simp only [mem_plane, mem_P3, syn3, signedPermAut_apply, Equiv.Perm.one_apply, mkV3_0, mkV3_1,
      mkV3_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, add_zero]
    have : (5 : ZMod 9) * -u 2 = 4 * u 2 := by calc 5 * -u 2 = (-5) * u 2 := by ring
      _ = 4 * u 2 := by rw [h54]
    rw [this]; constructor <;> intro h <;> linear_combination h
  · refine ⟨signedPermAut 1 ![true, false, true] (mkV3 t 0 0), mk_orbit _ fun u => ?_⟩
    simp only [mem_plane, mem_P3, syn3, signedPermAut_apply, Equiv.Perm.one_apply, mkV3_0, mkV3_1,
      mkV3_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, add_zero]
    have : (7 : ZMod 9) * -u 1 = 2 * u 1 := by calc 7 * -u 1 = (-7) * u 1 := by ring
      _ = 2 * u 1 := by rw [h72]
    rw [this]; constructor <;> intro h <;> linear_combination h
  · refine ⟨signedPermAut 1 ![true, false, false] (mkV3 t 0 0), mk_orbit _ fun u => ?_⟩
    simp only [mem_plane, mem_P3, syn3, signedPermAut_apply, Equiv.Perm.one_apply, mkV3_0, mkV3_1,
      mkV3_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, add_zero]
    have h1 : (7 : ZMod 9) * -u 1 = 2 * u 1 := by calc 7 * -u 1 = (-7) * u 1 := by ring
      _ = 2 * u 1 := by rw [h72]
    have h2 : (5 : ZMod 9) * -u 2 = 4 * u 2 := by calc 5 * -u 2 = (-5) * u 2 := by ring
      _ = 4 * u 2 := by rw [h54]
    rw [h1, h2]; constructor <;> intro h <;> linear_combination h
  · refine ⟨signedPermAut swap12 ![true, true, true] (mkV3 t 0 0), mk_orbit _ fun u => ?_⟩
    simp only [mem_plane, mem_P3, syn3, signedPermAut_apply, hs0, hs1, hs2, mkV3_0, mkV3_1,
      mkV3_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ↓reduceIte, one_mul, add_zero]
    constructor <;> intro h <;> linear_combination h
  · refine ⟨signedPermAut swap12 ![true, true, false] (mkV3 t 0 0), mk_orbit _ fun u => ?_⟩
    simp only [mem_plane, mem_P3, syn3, signedPermAut_apply, hs0, hs1, hs2, mkV3_0, mkV3_1,
      mkV3_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, add_zero]
    have : (7 : ZMod 9) * -u 1 = 2 * u 1 := by calc 7 * -u 1 = (-7) * u 1 := by ring
      _ = 2 * u 1 := by rw [h72]
    rw [this]; constructor <;> intro h <;> linear_combination h
  · refine ⟨signedPermAut swap12 ![true, false, true] (mkV3 t 0 0), mk_orbit _ fun u => ?_⟩
    simp only [mem_plane, mem_P3, syn3, signedPermAut_apply, hs0, hs1, hs2, mkV3_0, mkV3_1,
      mkV3_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, add_zero]
    have : (5 : ZMod 9) * -u 2 = 4 * u 2 := by calc 5 * -u 2 = (-5) * u 2 := by ring
      _ = 4 * u 2 := by rw [h54]
    rw [this]; constructor <;> intro h <;> linear_combination h
  · refine ⟨signedPermAut swap12 ![true, false, false] (mkV3 t 0 0), mk_orbit _ fun u => ?_⟩
    simp only [mem_plane, mem_P3, syn3, signedPermAut_apply, hs0, hs1, hs2, mkV3_0, mkV3_1,
      mkV3_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, add_zero]
    have h1 : (7 : ZMod 9) * -u 1 = 2 * u 1 := by calc 7 * -u 1 = (-7) * u 1 := by ring
      _ = 2 * u 1 := by rw [h72]
    have h2 : (5 : ZMod 9) * -u 2 = 4 * u 2 := by calc 5 * -u 2 = (-5) * u 2 := by ring
      _ = 4 * u 2 := by rw [h54]
    rw [h1, h2]; constructor <;> intro h <;> linear_combination h

/-! ## Lemma 1(1): Syndrome-Degree Law -/

/-- `P`-neighborhood of a vertex `v ∈ Z_9^3`. -/
def planeNbr3 (v : V3) : Finset V3 :=
  P3.filter fun u => conf3 u v

/-- `P`-neighborhood of a set `X ⊆ Z_9^3`. -/
def planeNbrSet3 (X : Finset V3) : Finset V3 :=
  X.biUnion planeNbr3

/-- The 27 unit offsets `{-1, 0, 1}^3` in `Z_9^3`. -/
def unitOffsets3 : Finset (ZMod 9 × ZMod 9 × ZMod 9) :=
  ({0, 1, 8} : Finset (ZMod 9)) ×ˢ (({0, 1, 8} : Finset (ZMod 9)) ×ˢ ({0, 1, 8} : Finset (ZMod 9)))

/-- For any `v`, `planeNbr3 v` is in bijection with `{d ∈ {-1,0,1}^3 : syn3 d = syn3 v}`. -/
lemma planeNbr3_card_eq_offset_card (v : V3) :
    (planeNbr3 v).card =
      (unitOffsets3.filter fun d => d.1 + 2 * d.2.1 + 4 * d.2.2 = syn3 v).card := by
  refine Finset.card_bij (fun u _ => (v 0 - u 0, v 1 - u 1, v 2 - u 2)) ?_ ?_ ?_
  · intro u hu
    simp only [planeNbr3, Finset.mem_filter, mem_P3] at hu
    have hc := conf3_iff.mp (conf3_symm hu.2)
    simp only [unitOffsets3, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨⟨hc 0, hc 1, hc 2⟩, ?_⟩
    unfold syn3 at hu ⊢
    linear_combination -hu.1
  · intro u₁ _ u₂ _ h
    have h0 : v 0 - u₁ 0 = v 0 - u₂ 0 := congrArg Prod.fst h
    have h1 : v 1 - u₁ 1 = v 1 - u₂ 1 := congrArg (fun p => p.2.1) h
    have h2 : v 2 - u₁ 2 = v 2 - u₂ 2 := congrArg (fun p => p.2.2) h
    funext i; fin_cases i
    · change u₁ 0 = u₂ 0; linear_combination -h0
    · change u₁ 1 = u₂ 1; linear_combination -h1
    · change u₁ 2 = u₂ 2; linear_combination -h2
  · rintro ⟨d0, d1, d2⟩ hd
    simp only [unitOffsets3, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton] at hd
    refine ⟨mkV3 (v 0 - d0) (v 1 - d1) (v 2 - d2), ?_, ?_⟩
    · simp only [planeNbr3, Finset.mem_filter, mem_P3, syn3, mkV3_0, mkV3_1, mkV3_2]
      refine ⟨by unfold syn3 at hd; linear_combination -hd.2, ?_⟩
      apply conf3_symm
      rw [conf3_iff]
      intro i; fin_cases i <;> simp [mkV3, hd.1]
    · simp [mkV3]

private lemma offset_card_by_syndrome :
    ∀ s : ZMod 9, s ≠ 0 →
      (unitOffsets3.filter fun d => d.1 + 2 * d.2.1 + 4 * d.2.2 = s).card =
        if s = 3 ∨ s = 6 then 4 else 3 := by
  decide

/-- Lemma 1(1): Every outsider `v ∉ P` has `|N_P(v)| = 4` if `σ(v) ∈ {3, 6}` and `3` otherwise. -/
theorem syndrome_degree_law {v : V3} (hv : v ∉ P3) :
    (planeNbr3 v).card = if syn3 v = 3 ∨ syn3 v = 6 then 4 else 3 := by
  rw [planeNbr3_card_eq_offset_card]
  exact offset_card_by_syndrome (syn3 v) (by simpa [mem_P3] using hv)

/-- Set of all outsiders `Z_9^3 \ P`. -/
def outsiders3 : Finset V3 := Finset.univ \ P3

/-- Set of degree-3 outsiders. -/
def deg3Outsiders : Finset V3 := outsiders3.filter fun v => (planeNbr3 v).card = 3

/-- Set of degree-4 outsiders. -/
def deg4Outsiders : Finset V3 := outsiders3.filter fun v => (planeNbr3 v).card = 4

lemma syndrome_coset_card (s : ZMod 9) :
    (Finset.univ.filter fun v : V3 => syn3 v = s).card = 81 :=
  plane_card 2 4 s

/-- Lemma 1(1) counts: 486 degree-3 outsiders and 162 degree-4 outsiders. -/
theorem deg4Outsiders_card : deg4Outsiders.card = 162 := by
  have hEq : deg4Outsiders =
      (Finset.univ.filter fun v : V3 => syn3 v = 3) ∪
      (Finset.univ.filter fun v : V3 => syn3 v = 6) := by
    ext v
    simp only [deg4Outsiders, outsiders3, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_union]
    constructor
    · rintro ⟨hv, hcard⟩
      rw [syndrome_degree_law hv] at hcard
      split_ifs at hcard with h36
      · exact h36
      · omega
    · intro h36
      have hv : v ∉ P3 := by
        rw [mem_P3]
        rcases h36 with h | h <;> rw [h] <;> decide
      refine ⟨hv, ?_⟩
      rw [syndrome_degree_law hv, if_pos h36]
  have hdisj : Disjoint (Finset.univ.filter fun v : V3 => syn3 v = 3)
      (Finset.univ.filter fun v : V3 => syn3 v = 6) := by
    rw [Finset.disjoint_filter]
    intro v _ h3 h6
    have : (3 : ZMod 9) ≠ 6 := by decide
    exact this (h3.symm.trans h6)
  rw [hEq, Finset.card_union_of_disjoint hdisj, syndrome_coset_card 3, syndrome_coset_card 6]

theorem outsiders3_card : outsiders3.card = 648 := by
  rw [outsiders3, Finset.card_sdiff_of_subset (Finset.subset_univ P3),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, P3, plane_card]
  norm_num

theorem deg3Outsiders_card : deg3Outsiders.card = 486 := by
  have hdisj : Disjoint deg3Outsiders deg4Outsiders := by
    unfold deg3Outsiders deg4Outsiders
    rw [Finset.disjoint_filter]; intro v _ h3 h4; omega
  have hunion : deg3Outsiders ∪ deg4Outsiders = outsiders3 := by
    ext v
    simp only [deg3Outsiders, deg4Outsiders, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have hvP : v ∉ P3 := (Finset.mem_sdiff.mp hv).2
      have hlaw := syndrome_degree_law hvP
      split_ifs at hlaw
      · exact Or.inr ⟨hv, hlaw⟩
      · exact Or.inl ⟨hv, hlaw⟩
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, outsiders3_card, deg4Outsiders_card] at hsum
  omega

/-! ## Lemma 1(2): Transitivity of `Aut(C_9^{⊠ 3}, P)` on Both Outsider Classes -/

/-- Graph automorphism of `G3` that stabilizes `P3`. -/
structure StabilizerP where
  iso : SimpleGraph.Iso G3 G3
  preserves_P : ∀ v : V3, iso v ∈ P3 ↔ v ∈ P3

/-- Cyclic signed shift `φ(x, y, z) = (-z, x, y)`, which satisfies `σ(φ(v)) = 2 * σ(v)`. -/
def phiCyc : StabilizerP where
  iso := signedPermAut (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2) ![false, true, true] 0
  preserves_P := by
    intro v
    have h0 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2) 0 = 2 := by decide
    have h1 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2) 1 = 0 := by decide
    have h2 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
    have hsyn : syn3 ((signedPermAut (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2)
        ![false, true, true] 0) v) = 2 * syn3 v := by
      simp only [syn3, signedPermAut_apply, h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Bool.false_eq_true, ↓reduceIte,
        neg_mul, one_mul, Pi.zero_apply, add_zero]
      have h8 : (8 : ZMod 9) = -1 := by decide
      calc -v 2 + 2 * v 0 + 4 * v 1 = 2 * (v 0 + 2 * v 1) + (-1) * v 2 := by ring
        _ = 2 * (v 0 + 2 * v 1) + 8 * v 2 := by rw [h8]
        _ = 2 * (v 0 + 2 * v 1 + 4 * v 2) := by ring
    simp only [mem_P3, hsyn]
    have h2u : IsUnit (2 : ZMod 9) := by decide
    exact h2u.mul_right_eq_zero

lemma phiCyc_syn (v : V3) : syn3 (phiCyc.iso v) = 2 * syn3 v := by
  have h0 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2) 0 = 2 := by decide
  have h1 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2) 1 = 0 := by decide
  have h2 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  simp only [phiCyc, syn3, signedPermAut_apply, h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Bool.false_eq_true, ↓reduceIte,
    neg_mul, one_mul, Pi.zero_apply, add_zero]
  have h8 : (8 : ZMod 9) = -1 := by decide
  calc -v 2 + 2 * v 0 + 4 * v 1 = 2 * (v 0 + 2 * v 1) + (-1) * v 2 := by ring
    _ = 2 * (v 0 + 2 * v 1) + 8 * v 2 := by rw [h8]
    _ = 2 * (v 0 + 2 * v 1 + 4 * v 2) := by ring

/-- Negation `ν(v) = -v`, which satisfies `σ(ν(v)) = -σ(v)`. -/
def phiNeg : StabilizerP where
  iso := signedPermAut 1 ![false, false, false] 0
  preserves_P := by
    intro v
    have hsyn : syn3 ((signedPermAut 1 ![false, false, false] 0) v) = -syn3 v := by
      simp [syn3, signedPermAut_apply]; ring
    simp [mem_P3, hsyn]

lemma phiNeg_syn (v : V3) : syn3 (phiNeg.iso v) = -syn3 v := by
  simp [phiNeg, syn3, signedPermAut_apply]; ring

/-- Translation by `p ∈ P3`. -/
def phiTrans (p : V3) (hp : p ∈ P3) : StabilizerP where
  iso := signedPermAut 1 (fun _ => true) p
  preserves_P := by
    intro v
    have hsyn : syn3 ((signedPermAut 1 (fun _ => true) p) v) = syn3 v := by
      rw [mem_P3] at hp
      unfold syn3 at hp ⊢
      simp only [signedPermAut_apply, Equiv.Perm.one_apply, ↓reduceIte, one_mul]
      linear_combination hp
    simp [mem_P3, hsyn]

/-- Composition of stabilizer automorphisms. -/
def StabilizerP.comp (g f : StabilizerP) : StabilizerP where
  iso := f.iso.trans g.iso
  preserves_P := fun v => (g.preserves_P (f.iso v)).trans (f.preserves_P v)

/-- Identity stabilizer automorphism. -/
def StabilizerP.id : StabilizerP where
  iso := SimpleGraph.Iso.refl
  preserves_P := fun _ => Iff.rfl

/-- Inverse of a stabilizer automorphism. -/
def StabilizerP.symm (f : StabilizerP) : StabilizerP where
  iso := f.iso.symm
  preserves_P := fun v => by
    have := f.preserves_P (f.iso.symm v)
    simpa using this.symm

/-- Every `φ ∈ StabilizerP` maps `planeNbr3 v` to `planeNbr3 (φ v)`. -/
lemma StabilizerP.image_planeNbr3 (φ : StabilizerP) (v : V3) :
    (planeNbr3 v).image φ.iso = planeNbr3 (φ.iso v) := by
  ext w
  simp only [Finset.mem_image, planeNbr3, Finset.mem_filter]
  constructor
  · rintro ⟨u, ⟨huP, hconf⟩, rfl⟩
    refine ⟨(φ.preserves_P u).mpr huP, ?_⟩
    rcases hconf with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr (φ.iso.map_adj_iff.mpr hadj)
  · rintro ⟨hwP, hconf⟩
    refine ⟨φ.iso.symm w, ⟨(φ.preserves_P _).mp (by simpa using hwP), ?_⟩, by simp⟩
    rcases hconf with heq | hadj
    · left; exact φ.iso.injective (by simpa using heq)
    · right; exact φ.iso.map_adj_iff.mp (by simpa using hadj)

/-- Every degree-3 outsider is the image of `(1, 0, 0)` under some `φ ∈ StabilizerP`. -/
theorem exists_stabilizer_from_e1 {v : V3} (hv : v ∈ deg3Outsiders) :
    ∃ φ : StabilizerP, φ.iso (mkV3 1 0 0) = v := by
  have hvP : v ∉ P3 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
  have hcard : (planeNbr3 v).card = 3 := (Finset.mem_filter.mp hv).2
  have hlaw := syndrome_degree_law hvP
  have hne0 : syn3 v ≠ 0 := by simpa [mem_P3] using hvP
  have hne36 : ¬ (syn3 v = 3 ∨ syn3 v = 6) := by
    intro h; rw [if_pos h] at hlaw; omega
  have hpsi : ∃ ψ : StabilizerP, syn3 (ψ.iso (mkV3 1 0 0)) = syn3 v := by
    have h1 : syn3 (mkV3 1 0 0) = 1 := by simp [syn3]
    have hcases : syn3 v = 1 ∨ syn3 v = 2 ∨ syn3 v = 4 ∨ syn3 v = 8 ∨ syn3 v = 7 ∨ syn3 v = 5 := by
      generalize syn3 v = s at hne0 hne36
      revert s; decide
    rcases hcases with h | h | h | h | h | h
    · exact ⟨StabilizerP.id, by simp [StabilizerP.id, h1, h]⟩
    · exact ⟨phiCyc, by simp [phiCyc_syn, h1, h]⟩
    · exact ⟨phiCyc.comp phiCyc, by simp [StabilizerP.comp, phiCyc_syn, h1, h]; decide⟩
    · exact ⟨phiNeg, by simp [phiNeg_syn, h1, h]; decide⟩
    · exact ⟨phiNeg.comp phiCyc, by simp [StabilizerP.comp, phiNeg_syn, phiCyc_syn, h1, h]; decide⟩
    · exact ⟨phiNeg.comp (phiCyc.comp phiCyc), by
        simp [StabilizerP.comp, phiNeg_syn, phiCyc_syn, h1, h]; decide⟩
  obtain ⟨ψ, hψ⟩ := hpsi
  let p : V3 := fun i => v i - ψ.iso (mkV3 1 0 0) i
  have hp : p ∈ P3 := by
    rw [mem_P3]
    show (v 0 - ψ.iso (mkV3 1 0 0) 0) + 2 * (v 1 - ψ.iso (mkV3 1 0 0) 1) +
      4 * (v 2 - ψ.iso (mkV3 1 0 0) 2) = 0
    unfold syn3 at hψ
    linear_combination -hψ
  refine ⟨(phiTrans p hp).comp ψ, ?_⟩
  funext i
  simp [StabilizerP.comp, phiTrans, signedPermAut_apply, p]

/-- Every degree-4 outsider is the image of `(3, 0, 0)` under some `φ ∈ StabilizerP`. -/
theorem exists_stabilizer_from_e3 {v : V3} (hv : v ∈ deg4Outsiders) :
    ∃ φ : StabilizerP, φ.iso (mkV3 3 0 0) = v := by
  have hvP : v ∉ P3 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
  have hcard : (planeNbr3 v).card = 4 := (Finset.mem_filter.mp hv).2
  have hlaw := syndrome_degree_law hvP
  have h36 : syn3 v = 3 ∨ syn3 v = 6 := by
    by_contra h; rw [if_neg h] at hlaw; omega
  have hpsi : ∃ ψ : StabilizerP, syn3 (ψ.iso (mkV3 3 0 0)) = syn3 v := by
    have h3 : syn3 (mkV3 3 0 0) = 3 := by simp [syn3]
    rcases h36 with h | h
    · exact ⟨StabilizerP.id, by simp [StabilizerP.id, h3, h]⟩
    · exact ⟨phiNeg, by simp [phiNeg_syn, h3, h]; decide⟩
  obtain ⟨ψ, hψ⟩ := hpsi
  let p : V3 := fun i => v i - ψ.iso (mkV3 3 0 0) i
  have hp : p ∈ P3 := by
    rw [mem_P3]
    show (v 0 - ψ.iso (mkV3 3 0 0) 0) + 2 * (v 1 - ψ.iso (mkV3 3 0 0) 1) +
      4 * (v 2 - ψ.iso (mkV3 3 0 0) 2) = 0
    unfold syn3 at hψ
    linear_combination -hψ
  refine ⟨(phiTrans p hp).comp ψ, ?_⟩
  funext i
  simp [StabilizerP.comp, phiTrans, signedPermAut_apply, p]

/-- Lemma 1(2a): `Aut(C_9^{⊠ 3}, P)` acts transitively on the 486 degree-3 outsiders. -/
theorem stabilizer_transitive_deg3 {u v : V3} (hu : u ∈ deg3Outsiders) (hv : v ∈ deg3Outsiders) :
    ∃ φ : StabilizerP, φ.iso u = v := by
  obtain ⟨φ₁, hφ₁⟩ := exists_stabilizer_from_e1 hu
  obtain ⟨φ₂, hφ₂⟩ := exists_stabilizer_from_e1 hv
  refine ⟨φ₂.comp φ₁.symm, ?_⟩
  simp [StabilizerP.comp, StabilizerP.symm, ← hφ₁, hφ₂]

/-- Lemma 1(2b): `Aut(C_9^{⊠ 3}, P)` acts transitively on the 162 degree-4 outsiders. -/
theorem stabilizer_transitive_deg4 {u v : V3} (hu : u ∈ deg4Outsiders) (hv : v ∈ deg4Outsiders) :
    ∃ φ : StabilizerP, φ.iso u = v := by
  obtain ⟨φ₁, hφ₁⟩ := exists_stabilizer_from_e3 hu
  obtain ⟨φ₂, hφ₂⟩ := exists_stabilizer_from_e3 hv
  refine ⟨φ₂.comp φ₁.symm, ?_⟩
  simp [StabilizerP.comp, StabilizerP.symm, ← hφ₁, hφ₂]

/-! ## Lemma 1(3): Distinct Neighborhoods and Pairwise Nonconfusable Bounds -/

/-- Distance-2 offsets `{-2, -1, 0, 1, 2}^3` in `Z_9^3` (125 elements). -/
def dist2Offsets3 : Finset (ZMod 9 × ZMod 9 × ZMod 9) :=
  ({0, 1, 2, 7, 8} : Finset (ZMod 9)) ×ˢ
  (({0, 1, 2, 7, 8} : Finset (ZMod 9)) ×ˢ ({0, 1, 2, 7, 8} : Finset (ZMod 9)))

lemma diff_mem_dist2_of_common_nbr {x y u : V3} (hx : conf3 u x) (hy : conf3 u y) :
    (y 0 - x 0, y 1 - x 1, y 2 - x 2) ∈ dist2Offsets3 := by
  have h1 := conf3_iff.mp (conf3_symm hx)
  have h2 := conf3_iff.mp (conf3_symm hy)
  have hstep : ∀ a b : ZMod 9, (a = 0 ∨ a = 1 ∨ a = 8) → (b = 0 ∨ b = 1 ∨ b = 8) →
      b - a ∈ ({0, 1, 2, 7, 8} : Finset (ZMod 9)) := by decide
  simp only [dist2Offsets3, Finset.mem_product]
  refine ⟨?_, ?_, ?_⟩
  · have := hstep (x 0 - u 0) (y 0 - u 0) (h1 0) (h2 0)
    rwa [sub_sub_sub_cancel_right] at this
  · have := hstep (x 1 - u 1) (y 1 - u 1) (h1 1) (h2 1)
    rwa [sub_sub_sub_cancel_right] at this
  · have := hstep (x 2 - u 2) (y 2 - u 2) (h1 2) (h2 2)
    rwa [sub_sub_sub_cancel_right] at this

/-- Number of common `P`-neighbors of `x = (s, 0, 0)` and `y = (s + d₀, d₁, d₂)`
    computed directly over the 27 unit offsets `u = x - e`. -/
def commonNbrCountFrom (s : ZMod 9) (d : ZMod 9 × ZMod 9 × ZMod 9) : ℕ :=
  (unitOffsets3.filter fun e =>
    e.1 + 2 * e.2.1 + 4 * e.2.2 = s ∧
    conf9 (s - e.1) (s + d.1) ∧ conf9 (-e.2.1) d.2.1 ∧ conf9 (-e.2.2) d.2.2).card

lemma card_inter_planeNbr3_eq (s : ZMod 9) (d : ZMod 9 × ZMod 9 × ZMod 9) :
    (planeNbr3 (mkV3 s 0 0) ∩ planeNbr3 (mkV3 (s + d.1) d.2.1 d.2.2)).card =
      commonNbrCountFrom s d := by
  refine Finset.card_bij (fun u _ => (s - u 0, -u 1, -u 2)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_inter, planeNbr3, Finset.mem_filter, mem_P3] at hu
    have hcx := conf3_iff.mp (conf3_symm hu.1.2)
    have hcy := conf3_iff.mp hu.2.2
    simp only [commonNbrCountFrom, unitOffsets3, Finset.mem_filter, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simpa [mkV3] using hcx 0
    · simpa [mkV3] using hcx 1
    · simpa [mkV3] using hcx 2
    · have huP := hu.1.1; unfold syn3 at huP; linear_combination -huP
    · rw [conf9, decide_eq_true_eq]; simpa [mkV3] using hcy 0
    · rw [conf9, decide_eq_true_eq]; simpa [mkV3] using hcy 1
    · rw [conf9, decide_eq_true_eq]; simpa [mkV3] using hcy 2
  · intro u₁ _ u₂ _ h
    have h0 : s - u₁ 0 = s - u₂ 0 := congrArg Prod.fst h
    have h1 : -u₁ 1 = -u₂ 1 := congrArg (fun p => p.2.1) h
    have h2 : -u₁ 2 = -u₂ 2 := congrArg (fun p => p.2.2) h
    funext i; fin_cases i
    · change u₁ 0 = u₂ 0; linear_combination -h0
    · change u₁ 1 = u₂ 1; linear_combination -h1
    · change u₁ 2 = u₂ 2; linear_combination -h2
  · rintro ⟨e0, e1, e2⟩ he
    simp only [commonNbrCountFrom, unitOffsets3, Finset.mem_filter, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton] at he
    refine ⟨mkV3 (s - e0) (-e1) (-e2), ?_, by simp [mkV3]⟩
    simp only [Finset.mem_inter, planeNbr3, Finset.mem_filter, mem_P3, syn3, mkV3_0, mkV3_1, mkV3_2]
    refine ⟨⟨by linear_combination -he.2.1, ?_⟩, ⟨by linear_combination -he.2.1, ?_⟩⟩
    · apply conf3_symm; rw [conf3_iff]
      intro i; fin_cases i <;> simp [mkV3, he.1]
    · rw [conf3_iff]
      intro i; fin_cases i
      · simpa [mkV3, conf9] using he.2.2.1
      · simpa [mkV3, conf9] using he.2.2.2.1
      · simpa [mkV3, conf9] using he.2.2.2.2

/-- Explicit 3 unit offsets with syndrome 1: `(1,0,0)`, `(8,1,0)`, `(8,8,1)`. -/
private lemma unitOffsets_syn1 :
    (unitOffsets3.filter fun e => e.1 + 2 * e.2.1 + 4 * e.2.2 = 1) =
      {(1, 0, 0), (8, 1, 0), (8, 8, 1)} := by
  decide

/-- Explicit 4 unit offsets with syndrome 3: `(1,1,0)`, `(8,0,1)`, `(1,8,1)`, `(0,8,8)`. -/
private lemma unitOffsets_syn3 :
    (unitOffsets3.filter fun e => e.1 + 2 * e.2.1 + 4 * e.2.2 = 3) =
      {(1, 1, 0), (8, 0, 1), (1, 8, 1), (0, 8, 8)} := by
  decide

/-- Fast formula for `commonNbrCountFrom 1 d` (sum of 3 booleans). -/
def fastCount1 (d : ZMod 9 × ZMod 9 × ZMod 9) : ℕ :=
  (if conf9 0 (1 + d.1) && conf9 0 d.2.1 && conf9 0 d.2.2 then 1 else 0) +
  (if conf9 2 (1 + d.1) && conf9 8 d.2.1 && conf9 0 d.2.2 then 1 else 0) +
  (if conf9 2 (1 + d.1) && conf9 1 d.2.1 && conf9 8 d.2.2 then 1 else 0)

/-- Fast formula for `commonNbrCountFrom 3 d` (sum of 4 booleans). -/
def fastCount3 (d : ZMod 9 × ZMod 9 × ZMod 9) : ℕ :=
  (if conf9 2 (3 + d.1) && conf9 8 d.2.1 && conf9 0 d.2.2 then 1 else 0) +
  (if conf9 4 (3 + d.1) && conf9 0 d.2.1 && conf9 8 d.2.2 then 1 else 0) +
  (if conf9 2 (3 + d.1) && conf9 1 d.2.1 && conf9 8 d.2.2 then 1 else 0) +
  (if conf9 3 (3 + d.1) && conf9 1 d.2.1 && conf9 1 d.2.2 then 1 else 0)

lemma commonNbrCountFrom_one_eq (d : ZMod 9 × ZMod 9 × ZMod 9) :
    commonNbrCountFrom 1 d = fastCount1 d := by
  unfold commonNbrCountFrom fastCount1
  rw [← Finset.filter_filter, unitOffsets_syn1]
  have h1 : (1 : ZMod 9) - 1 = 0 := by decide
  have h2 : (1 : ZMod 9) - 8 = 2 := by decide
  have h3 : -(0 : ZMod 9) = 0 := by decide
  have h4 : -(1 : ZMod 9) = 8 := by decide
  have h5 : -(8 : ZMod 9) = 1 := by decide
  have hne1 : ((1 : ZMod 9), (0 : ZMod 9), (0 : ZMod 9)) ∉
      ({(8, 1, 0), (8, 8, 1)} : Finset (ZMod 9 × ZMod 9 × ZMod 9)) := by decide
  have hne2 : ((8 : ZMod 9), (1 : ZMod 9), (0 : ZMod 9)) ∉
      ({(8, 8, 1)} : Finset (ZMod 9 × ZMod 9 × ZMod 9)) := by decide
  rw [Finset.card_filter, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
  simp only [h1, h2, h3, h4, h5, Bool.and_eq_true, and_assoc, add_assoc]

lemma commonNbrCountFrom_three_eq (d : ZMod 9 × ZMod 9 × ZMod 9) :
    commonNbrCountFrom 3 d = fastCount3 d := by
  unfold commonNbrCountFrom fastCount3
  rw [← Finset.filter_filter, unitOffsets_syn3]
  have h1 : (3 : ZMod 9) - 1 = 2 := by decide
  have h2 : (3 : ZMod 9) - 8 = 4 := by decide
  have h3 : (3 : ZMod 9) - 0 = 3 := by decide
  have h4 : -(0 : ZMod 9) = 0 := by decide
  have h5 : -(1 : ZMod 9) = 8 := by decide
  have h6 : -(8 : ZMod 9) = 1 := by decide
  have hne1 : ((1 : ZMod 9), (1 : ZMod 9), (0 : ZMod 9)) ∉
      ({(8, 0, 1), (1, 8, 1), (0, 8, 8)} : Finset (ZMod 9 × ZMod 9 × ZMod 9)) := by decide
  have hne2 : ((8 : ZMod 9), (0 : ZMod 9), (1 : ZMod 9)) ∉
      ({(1, 8, 1), (0, 8, 8)} : Finset (ZMod 9 × ZMod 9 × ZMod 9)) := by decide
  have hne3 : ((1 : ZMod 9), (8 : ZMod 9), (1 : ZMod 9)) ∉
      ({(0, 8, 8)} : Finset (ZMod 9 × ZMod 9 × ZMod 9)) := by decide
  rw [Finset.card_filter, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
    Finset.sum_singleton]
  simp only [h1, h2, h3, h4, h5, h6, Bool.and_eq_true, and_assoc, add_assoc]

/-- Exact finite check at `x = (1, 0, 0)` (5 × 5 × 5 nested check). -/
private lemma check_e1_distinct_and_inter :
    ∀ d ∈ dist2Offsets3,
      let ysyn := (1 + d.1) + 2 * d.2.1 + 4 * d.2.2
      ysyn ≠ 0 →
      (d ≠ (0, 0, 0) → ysyn ≠ 3 → ysyn ≠ 6 → commonNbrCountFrom 1 d < 3) ∧
      (¬ (conf9 0 d.1 ∧ conf9 0 d.2.1 ∧ conf9 0 d.2.2) →
        commonNbrCountFrom 1 d ≤ 2) := by
  have hfast :
      ∀ d0 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod 9)),
      ∀ d1 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod 9)),
      ∀ d2 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod 9)),
        let ysyn := (1 + d0) + 2 * d1 + 4 * d2
        ysyn ≠ 0 →
        ((d0, d1, d2) ≠ (0, 0, 0) → ysyn ≠ 3 → ysyn ≠ 6 → fastCount1 (d0, d1, d2) < 3) ∧
        (¬ (conf9 0 d0 ∧ conf9 0 d1 ∧ conf9 0 d2) → fastCount1 (d0, d1, d2) ≤ 2) := by
    decide
  rintro ⟨d0, d1, d2⟩ hd ysyn hy
  simp only [dist2Offsets3, Finset.mem_product] at hd
  simpa only [commonNbrCountFrom_one_eq] using hfast d0 hd.1 d1 hd.2.1 d2 hd.2.2 hy

private lemma check_e1_union4_count :
    (dist2Offsets3.filter fun d =>
      let ysyn := (1 + d.1) + 2 * d.2.1 + 4 * d.2.2
      ysyn ≠ 0 ∧ ysyn ≠ 3 ∧ ysyn ≠ 6 ∧
      ¬ (conf9 0 d.1 ∧ conf9 0 d.2.1 ∧ conf9 0 d.2.2) ∧
      commonNbrCountFrom 1 d = 2).card = 1 := by
  simp_rw [commonNbrCountFrom_one_eq]
  decide

/-- Exact finite check at `x = (3, 0, 0)` (5 × 5 × 5 nested check). -/
private lemma check_e3_distinct_and_inter :
    ∀ d ∈ dist2Offsets3,
      let ysyn := (3 + d.1) + 2 * d.2.1 + 4 * d.2.2
      ysyn ≠ 0 →
      (d ≠ (0, 0, 0) → commonNbrCountFrom 3 d < 4) ∧
      (¬ (conf9 0 d.1 ∧ conf9 0 d.2.1 ∧ conf9 0 d.2.2) →
        commonNbrCountFrom 3 d ≤ 2) := by
  have hfast :
      ∀ d0 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod 9)),
      ∀ d1 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod 9)),
      ∀ d2 ∈ ({0, 1, 2, 7, 8} : Finset (ZMod 9)),
        let ysyn := (3 + d0) + 2 * d1 + 4 * d2
        ysyn ≠ 0 →
        ((d0, d1, d2) ≠ (0, 0, 0) → fastCount3 (d0, d1, d2) < 4) ∧
        (¬ (conf9 0 d0 ∧ conf9 0 d1 ∧ conf9 0 d2) → fastCount3 (d0, d1, d2) ≤ 2) := by
    decide
  rintro ⟨d0, d1, d2⟩ hd ysyn hy
  simp only [dist2Offsets3, Finset.mem_product] at hd
  simpa only [commonNbrCountFrom_three_eq] using hfast d0 hd.1 d1 hd.2.1 d2 hd.2.2 hy

private lemma e1_not_mem_P3 : mkV3 1 0 0 ∉ P3 := by
  rw [mem_P3, syn3]; decide

private lemma e1_nbr_card : (planeNbr3 (mkV3 1 0 0)).card = 3 := by
  rw [syndrome_degree_law e1_not_mem_P3]
  have : ¬ (syn3 (mkV3 1 0 0) = 3 ∨ syn3 (mkV3 1 0 0) = 6) := by unfold syn3; decide
  rw [if_neg this]

private lemma e3_not_mem_P3 : mkV3 3 0 0 ∉ P3 := by
  rw [mem_P3, syn3]; decide

private lemma e3_nbr_card : (planeNbr3 (mkV3 3 0 0)).card = 4 := by
  rw [syndrome_degree_law e3_not_mem_P3]
  have : syn3 (mkV3 3 0 0) = 3 ∨ syn3 (mkV3 3 0 0) = 6 := by unfold syn3; decide
  rw [if_pos this]

/-- Lemma 1(3a): Distinct outsiders have distinct `P`-neighborhoods. -/
theorem outsider_nbr_injective {x y : V3} (hx : x ∉ P3) (hy : y ∉ P3)
    (heq : planeNbr3 x = planeNbr3 y) : x = y := by
  by_contra hne
  have hlawx := syndrome_degree_law hx
  have hcase : x ∈ deg3Outsiders ∨ x ∈ deg4Outsiders := by
    have hxO : x ∈ outsiders3 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
    split_ifs at hlawx
    · exact Or.inr (Finset.mem_filter.mpr ⟨hxO, hlawx⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hxO, hlawx⟩)
  rcases hcase with hx3 | hx4
  · obtain ⟨φ, hφ⟩ := exists_stabilizer_from_e1 hx3
    let y' := φ.iso.symm y
    have hy'P : y' ∉ P3 := by
      intro h; apply hy
      have h1 := (φ.preserves_P y').mpr h
      simpa [y'] using h1
    have hnbr : planeNbr3 (mkV3 1 0 0) = planeNbr3 y' := by
      have h1 := φ.image_planeNbr3 (mkV3 1 0 0)
      have h2 := φ.image_planeNbr3 y'
      rw [hφ] at h1
      have hy'_app : φ.iso y' = y := φ.iso.apply_symm_apply y
      rw [hy'_app] at h2
      have himg : (planeNbr3 (mkV3 1 0 0)).image φ.iso = (planeNbr3 y').image φ.iso := by
        rw [h1, h2, heq]
      ext u
      constructor
      · intro hu
        have : φ.iso u ∈ (planeNbr3 y').image φ.iso := himg ▸ Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp this with ⟨v, hv, hveq⟩
        exact (φ.iso.injective hveq) ▸ hv
      · intro hu
        have : φ.iso u ∈ (planeNbr3 (mkV3 1 0 0)).image φ.iso := himg.symm ▸ Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp this with ⟨v, hv, hveq⟩
        exact (φ.iso.injective hveq) ▸ hv
    have hne' : mkV3 1 0 0 ≠ y' := fun h => hne (by rw [← hφ, h]; exact φ.iso.apply_symm_apply y)
    have hcard3 : (planeNbr3 (mkV3 1 0 0)).card = 3 := e1_nbr_card
    have hy'_card3 : (planeNbr3 y').card = 3 := hnbr ▸ hcard3
    have hy'_not36 : syn3 y' ≠ 3 ∧ syn3 y' ≠ 6 := by
      have hlaw := syndrome_degree_law hy'P
      rw [hy'_card3] at hlaw
      constructor <;> intro h <;> simp [h] at hlaw
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (planeNbr3 (mkV3 1 0 0)).card)
    have hu' : u ∈ planeNbr3 y' := hnbr ▸ hu
    let d : ZMod 9 × ZMod 9 × ZMod 9 := (y' 0 - 1, y' 1, y' 2)
    have hd_mem : d ∈ dist2Offsets3 := by
      simpa [d, mkV3] using diff_mem_dist2_of_common_nbr
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hu').2
    have hy'_eq : y' = mkV3 (1 + d.1) d.2.1 d.2.2 := by
      funext i; fin_cases i <;> simp [d, mkV3]
    have hysyn_eq : (1 + d.1) + 2 * d.2.1 + 4 * d.2.2 = syn3 y' := by
      simpa [syn3, mkV3] using congrArg syn3 hy'_eq.symm
    have hysyn : (1 + d.1) + 2 * d.2.1 + 4 * d.2.2 ≠ 0 := by
      rw [hysyn_eq]; exact fun h => hy'P (mem_P3.mpr h)
    have hd_ne : d ≠ (0, 0, 0) := by
      intro hd0; apply hne'
      rw [hy'_eq, hd0]; simp [mkV3]
    have hlt := (check_e1_distinct_and_inter d hd_mem hysyn).1 hd_ne
      (hysyn_eq.symm ▸ hy'_not36.1) (hysyn_eq.symm ▸ hy'_not36.2)
    rw [← card_inter_planeNbr3_eq 1 d, ← hy'_eq, ← hnbr, Finset.inter_self, hcard3] at hlt
    omega
  · obtain ⟨φ, hφ⟩ := exists_stabilizer_from_e3 hx4
    let y' := φ.iso.symm y
    have hy'P : y' ∉ P3 := by
      intro h; apply hy
      have h1 := (φ.preserves_P y').mpr h
      simpa [y'] using h1
    have hnbr : planeNbr3 (mkV3 3 0 0) = planeNbr3 y' := by
      have h1 := φ.image_planeNbr3 (mkV3 3 0 0)
      have h2 := φ.image_planeNbr3 y'
      rw [hφ] at h1
      have hy'_app : φ.iso y' = y := φ.iso.apply_symm_apply y
      rw [hy'_app] at h2
      have himg : (planeNbr3 (mkV3 3 0 0)).image φ.iso = (planeNbr3 y').image φ.iso := by
        rw [h1, h2, heq]
      ext u
      constructor
      · intro hu
        have : φ.iso u ∈ (planeNbr3 y').image φ.iso := himg ▸ Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp this with ⟨v, hv, hveq⟩
        exact (φ.iso.injective hveq) ▸ hv
      · intro hu
        have : φ.iso u ∈ (planeNbr3 (mkV3 3 0 0)).image φ.iso := himg.symm ▸ Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp this with ⟨v, hv, hveq⟩
        exact (φ.iso.injective hveq) ▸ hv
    have hne' : mkV3 3 0 0 ≠ y' := fun h => hne (by rw [← hφ, h]; exact φ.iso.apply_symm_apply y)
    have hcard4 : (planeNbr3 (mkV3 3 0 0)).card = 4 := e3_nbr_card
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (planeNbr3 (mkV3 3 0 0)).card)
    have hu' : u ∈ planeNbr3 y' := hnbr ▸ hu
    let d : ZMod 9 × ZMod 9 × ZMod 9 := (y' 0 - 3, y' 1, y' 2)
    have hd_mem : d ∈ dist2Offsets3 := by
      simpa [d, mkV3] using diff_mem_dist2_of_common_nbr
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hu').2
    have hy'_eq : y' = mkV3 (3 + d.1) d.2.1 d.2.2 := by
      funext i; fin_cases i <;> simp [d, mkV3]
    have hysyn : (3 + d.1) + 2 * d.2.1 + 4 * d.2.2 ≠ 0 := by
      have : syn3 y' ≠ 0 := by simpa [mem_P3] using hy'P
      simpa [hy'_eq, syn3] using this
    have hd_ne : d ≠ (0, 0, 0) := by
      intro hd0; apply hne'
      rw [hy'_eq, hd0]; simp [mkV3]
    have hlt := (check_e3_distinct_and_inter d hd_mem hysyn).1 hd_ne
    rw [← card_inter_planeNbr3_eq 3 d, ← hy'_eq, ← hnbr, Finset.inter_self, hcard4] at hlt
    omega

/-- Lemma 1(3b): Any two nonconfusable outsiders satisfy `|N_P(x) ∩ N_P(y)| ≤ 2`. -/
theorem nonconfusable_outsider_inter_le_two {x y : V3} (hx : x ∉ P3) (hy : y ∉ P3)
    (hnc : ¬ conf3 x y) :
    (planeNbr3 x ∩ planeNbr3 y).card ≤ 2 := by
  by_cases hne : (planeNbr3 x ∩ planeNbr3 y).Nonempty
  · have hlawx := syndrome_degree_law hx
    have hcase : x ∈ deg3Outsiders ∨ x ∈ deg4Outsiders := by
      have hxO : x ∈ outsiders3 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      split_ifs at hlawx
      · exact Or.inr (Finset.mem_filter.mpr ⟨hxO, hlawx⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hxO, hlawx⟩)
    rcases hcase with hx3 | hx4
    · obtain ⟨φ, hφ⟩ := exists_stabilizer_from_e1 hx3
      let y' := φ.iso.symm y
      have hy'P : y' ∉ P3 := by
        intro h; apply hy
        have h1 := (φ.preserves_P y').mpr h
        simpa [y'] using h1
      have hnc' : ¬ conf3 (mkV3 1 0 0) y' := by
        intro hc; apply hnc
        rw [← hφ]
        rcases hc with heq | hadj
        · left; simpa [y'] using congrArg φ.iso heq
        · right; simpa [y'] using φ.iso.map_adj_iff.mpr hadj
      have hcard_eq : (planeNbr3 x ∩ planeNbr3 y).card =
          (planeNbr3 (mkV3 1 0 0) ∩ planeNbr3 y').card := by
        rw [← hφ]
        have h1 := φ.image_planeNbr3 (mkV3 1 0 0)
        have h2 := φ.image_planeNbr3 y'
        have hy'_app : φ.iso y' = y := φ.iso.apply_symm_apply y
        rw [hy'_app] at h2
        rw [← h1, ← h2, ← Finset.image_inter _ _ φ.iso.injective,
          Finset.card_image_of_injective _ φ.iso.injective]
      rw [hcard_eq]
      have hne' : (planeNbr3 (mkV3 1 0 0) ∩ planeNbr3 y').Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have := Finset.card_pos.mpr hne
        rw [hcard_eq, hemp] at this
        simp at this
      obtain ⟨u, hu⟩ := hne'
      rw [Finset.mem_inter, planeNbr3, planeNbr3, Finset.mem_filter, Finset.mem_filter] at hu
      let d : ZMod 9 × ZMod 9 × ZMod 9 := (y' 0 - 1, y' 1, y' 2)
      have hd_mem : d ∈ dist2Offsets3 := by
        simpa [d, mkV3] using diff_mem_dist2_of_common_nbr hu.1.2 hu.2.2
      have hy'_eq : y' = mkV3 (1 + d.1) d.2.1 d.2.2 := by
        funext i; fin_cases i <;> simp [d, mkV3]
      have hysyn : (1 + d.1) + 2 * d.2.1 + 4 * d.2.2 ≠ 0 := by
        have : syn3 y' ≠ 0 := by simpa [mem_P3] using hy'P
        simpa [hy'_eq, syn3] using this
      have hnc_d : ¬ (conf9 0 d.1 ∧ conf9 0 d.2.1 ∧ conf9 0 d.2.2) := by
        intro hc; apply hnc'
        rw [hy'_eq, conf3_iff]
        intro i; fin_cases i
        · have := hc.1; rw [conf9, decide_eq_true_eq] at this; simpa [mkV3] using this
        · have := hc.2.1; rw [conf9, decide_eq_true_eq] at this; simpa [mkV3] using this
        · have := hc.2.2; rw [conf9, decide_eq_true_eq] at this; simpa [mkV3] using this
      rw [hy'_eq, card_inter_planeNbr3_eq 1 d]
      exact (check_e1_distinct_and_inter d hd_mem hysyn).2 hnc_d
    · obtain ⟨φ, hφ⟩ := exists_stabilizer_from_e3 hx4
      let y' := φ.iso.symm y
      have hy'P : y' ∉ P3 := by
        intro h; apply hy
        have h1 := (φ.preserves_P y').mpr h
        simpa [y'] using h1
      have hnc' : ¬ conf3 (mkV3 3 0 0) y' := by
        intro hc; apply hnc
        rw [← hφ]
        rcases hc with heq | hadj
        · left; simpa [y'] using congrArg φ.iso heq
        · right; simpa [y'] using φ.iso.map_adj_iff.mpr hadj
      have hcard_eq : (planeNbr3 x ∩ planeNbr3 y).card =
          (planeNbr3 (mkV3 3 0 0) ∩ planeNbr3 y').card := by
        rw [← hφ]
        have h1 := φ.image_planeNbr3 (mkV3 3 0 0)
        have h2 := φ.image_planeNbr3 y'
        have hy'_app : φ.iso y' = y := φ.iso.apply_symm_apply y
        rw [hy'_app] at h2
        rw [← h1, ← h2, ← Finset.image_inter _ _ φ.iso.injective,
          Finset.card_image_of_injective _ φ.iso.injective]
      rw [hcard_eq]
      have hne' : (planeNbr3 (mkV3 3 0 0) ∩ planeNbr3 y').Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have := Finset.card_pos.mpr hne
        rw [hcard_eq, hemp] at this
        simp at this
      obtain ⟨u, hu⟩ := hne'
      rw [Finset.mem_inter, planeNbr3, planeNbr3, Finset.mem_filter, Finset.mem_filter] at hu
      let d : ZMod 9 × ZMod 9 × ZMod 9 := (y' 0 - 3, y' 1, y' 2)
      have hd_mem : d ∈ dist2Offsets3 := by
        simpa [d, mkV3] using diff_mem_dist2_of_common_nbr hu.1.2 hu.2.2
      have hy'_eq : y' = mkV3 (3 + d.1) d.2.1 d.2.2 := by
        funext i; fin_cases i <;> simp [d, mkV3]
      have hysyn : (3 + d.1) + 2 * d.2.1 + 4 * d.2.2 ≠ 0 := by
        have : syn3 y' ≠ 0 := by simpa [mem_P3] using hy'P
        simpa [hy'_eq, syn3] using this
      have hnc_d : ¬ (conf9 0 d.1 ∧ conf9 0 d.2.1 ∧ conf9 0 d.2.2) := by
        intro hc; apply hnc'
        rw [hy'_eq, conf3_iff]
        intro i; fin_cases i
        · have := hc.1; rw [conf9, decide_eq_true_eq] at this; simpa [mkV3] using this
        · have := hc.2.1; rw [conf9, decide_eq_true_eq] at this; simpa [mkV3] using this
        · have := hc.2.2; rw [conf9, decide_eq_true_eq] at this; simpa [mkV3] using this
      rw [hy'_eq, card_inter_planeNbr3_eq 3 d]
      exact (check_e3_distinct_and_inter d hd_mem hysyn).2 hnc_d
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Lemma 1(3c): Any two nonconfusable outsiders satisfy `|N_P(x) ∪ N_P(y)| ≥ 4`. -/
theorem nonconfusable_outsider_union_ge_four {x y : V3} (hx : x ∉ P3) (hy : y ∉ P3)
    (hnc : ¬ conf3 x y) :
    4 ≤ (planeNbr3 x ∪ planeNbr3 y).card := by
  have hx3 : 3 ≤ (planeNbr3 x).card := by
    rw [syndrome_degree_law hx]; split_ifs <;> omega
  have hy3 : 3 ≤ (planeNbr3 y).card := by
    rw [syndrome_degree_law hy]; split_ifs <;> omega
  have hinter := nonconfusable_outsider_inter_le_two hx hy hnc
  have hiu := Finset.card_union_add_card_inter (planeNbr3 x) (planeNbr3 y)
  omega

/-- Every union-4 nonconfusable pair consists of two degree-3 outsiders. -/
theorem union_four_pair_deg3 {x y : V3} (hx : x ∉ P3) (hy : y ∉ P3)
    (hnc : ¬ conf3 x y) (hu4 : (planeNbr3 x ∪ planeNbr3 y).card = 4) :
    x ∈ deg3Outsiders ∧ y ∈ deg3Outsiders := by
  have hiu := Finset.card_union_add_card_inter (planeNbr3 x) (planeNbr3 y)
  have hinter := nonconfusable_outsider_inter_le_two hx hy hnc
  have hdx := syndrome_degree_law hx
  have hdy := syndrome_degree_law hy
  have hx3 : (planeNbr3 x).card = 3 := by split_ifs at hdx hdy <;> omega
  have hy3 : (planeNbr3 y).card = 3 := by split_ifs at hdx hdy <;> omega
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, hx3⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩, hy3⟩⟩

/-- For each degree-3 outsider `x`, there is a unique nonconfusable outsider `y` with
    `|N_P(x) ∪ N_P(y)| = 4`. -/
theorem union_four_partner_count {x : V3} (hx : x ∈ deg3Outsiders) :
    (outsiders3.filter fun y => ¬ conf3 x y ∧ (planeNbr3 x ∪ planeNbr3 y).card = 4).card = 1 := by
  obtain ⟨φ, hφ⟩ := exists_stabilizer_from_e1 hx
  have hbij :
      (outsiders3.filter fun y => ¬ conf3 x y ∧ (planeNbr3 x ∪ planeNbr3 y).card = 4).card =
      (outsiders3.filter fun y' =>
        ¬ conf3 (mkV3 1 0 0) y' ∧ (planeNbr3 (mkV3 1 0 0) ∪ planeNbr3 y').card = 4).card := by
    refine Finset.card_bij (fun y _ => φ.iso.symm y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, outsiders3, Finset.mem_sdiff, Finset.mem_univ, true_and] at hy ⊢
      have hy'P : φ.iso.symm y ∉ P3 := by
        intro h; apply hy.1
        have h1 := (φ.preserves_P (φ.iso.symm y)).mpr h
        simpa using h1
      refine ⟨hy'P, ?_, ?_⟩
      · intro hc; apply hy.2.1; rw [← hφ]
        rcases hc with heq | hadj
        · left; simpa using congrArg φ.iso heq
        · right; simpa using φ.iso.map_adj_iff.mpr hadj
      · have h1 := φ.image_planeNbr3 (mkV3 1 0 0)
        have h2 := φ.image_planeNbr3 (φ.iso.symm y)
        rw [hφ] at h1
        have hy_app : φ.iso (φ.iso.symm y) = y := φ.iso.apply_symm_apply y
        rw [hy_app] at h2
        have hu : (planeNbr3 x ∪ planeNbr3 y).card =
            (planeNbr3 (mkV3 1 0 0) ∪ planeNbr3 (φ.iso.symm y)).card := by
          rw [← h1, ← h2, ← Finset.image_union, Finset.card_image_of_injective _ φ.iso.injective]
        omega
    · intro y₁ _ y₂ _ h; exact φ.iso.symm.injective h
    · intro y' hy'
      simp only [Finset.mem_filter, outsiders3, Finset.mem_sdiff, Finset.mem_univ, true_and] at hy'
      refine ⟨φ.iso y', ?_, by simp⟩
      simp only [Finset.mem_filter, outsiders3, Finset.mem_sdiff, Finset.mem_univ, true_and]
      refine ⟨fun h => hy'.1 ((φ.preserves_P _).mp h), ?_, ?_⟩
      · intro hc; apply hy'.2.1
        rw [← hφ] at hc
        rcases hc with heq | hadj
        · left; exact φ.iso.injective heq
        · right; exact φ.iso.map_adj_iff.mp hadj
      · have h1 := φ.image_planeNbr3 (mkV3 1 0 0)
        have h2 := φ.image_planeNbr3 y'
        rw [hφ] at h1
        rw [← h1, ← h2, ← Finset.image_union, Finset.card_image_of_injective _ φ.iso.injective]
        exact hy'.2.2
  rw [hbij]
  have hbij2 :
      (outsiders3.filter fun y' =>
        ¬ conf3 (mkV3 1 0 0) y' ∧ (planeNbr3 (mkV3 1 0 0) ∪ planeNbr3 y').card = 4).card =
      (dist2Offsets3.filter fun d =>
        let ysyn := (1 + d.1) + 2 * d.2.1 + 4 * d.2.2
        ysyn ≠ 0 ∧ ysyn ≠ 3 ∧ ysyn ≠ 6 ∧
        ¬ (conf9 0 d.1 ∧ conf9 0 d.2.1 ∧ conf9 0 d.2.2) ∧
        commonNbrCountFrom 1 d = 2).card := by
    refine Finset.card_bij (fun y' _ => (y' 0 - 1, y' 1, y' 2)) ?_ ?_ ?_
    · intro y' hy'
      simp only [Finset.mem_filter, outsiders3, Finset.mem_sdiff, Finset.mem_univ, true_and] at hy'
      have hd3 := union_four_pair_deg3 e1_not_mem_P3 hy'.1 hy'.2.1 hy'.2.2
      have hiu := Finset.card_union_add_card_inter (planeNbr3 (mkV3 1 0 0)) (planeNbr3 y')
      have hc1 : (planeNbr3 (mkV3 1 0 0)).card = 3 := (Finset.mem_filter.mp hd3.1).2
      have hc2 : (planeNbr3 y').card = 3 := (Finset.mem_filter.mp hd3.2).2
      have hinter2 : (planeNbr3 (mkV3 1 0 0) ∩ planeNbr3 y').card = 2 := by omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (planeNbr3 (mkV3 1 0 0) ∩ planeNbr3 y').card)
      rw [Finset.mem_inter, planeNbr3, planeNbr3, Finset.mem_filter, Finset.mem_filter] at hu
      have hd_mem : (y' 0 - 1, y' 1, y' 2) ∈ dist2Offsets3 := by
        simpa [mkV3] using diff_mem_dist2_of_common_nbr hu.1.2 hu.2.2
      have hy'_eq : y' = mkV3 (1 + (y' 0 - 1)) (y' 1) (y' 2) := by
        funext i; fin_cases i <;> simp [mkV3]
      have hysyn_eq : (1 + (y' 0 - 1)) + 2 * y' 1 + 4 * y' 2 = syn3 y' := by
        simpa [syn3, mkV3] using congrArg syn3 hy'_eq.symm
      have hy'_not36 : syn3 y' ≠ 3 ∧ syn3 y' ≠ 6 := by
        have hlaw := syndrome_degree_law hy'.1
        rw [hc2] at hlaw
        constructor <;> intro h <;> simp [h] at hlaw
      rw [Finset.mem_filter]
      refine ⟨hd_mem, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hysyn_eq]; exact fun h => hy'.1 (mem_P3.mpr h)
      · rw [hysyn_eq]; exact hy'_not36.1
      · rw [hysyn_eq]; exact hy'_not36.2
      · intro hc; apply hy'.2.1
        rw [hy'_eq, conf3_iff]
        intro i; fin_cases i
        · have := hc.1; rw [conf9, decide_eq_true_eq] at this; simpa [mkV3] using this
        · have := hc.2.1; rw [conf9, decide_eq_true_eq] at this; simpa [mkV3] using this
        · have := hc.2.2; rw [conf9, decide_eq_true_eq] at this; simpa [mkV3] using this
      · rw [← card_inter_planeNbr3_eq 1 (y' 0 - 1, y' 1, y' 2), ← hy'_eq]
        exact hinter2
    · intro y₁ _ y₂ _ h
      have h0 : y₁ 0 - 1 = y₂ 0 - 1 := congrArg Prod.fst h
      have h1 : y₁ 1 = y₂ 1 := congrArg (fun p => p.2.1) h
      have h2 : y₁ 2 = y₂ 2 := congrArg (fun p => p.2.2) h
      funext i; fin_cases i
      · change y₁ 0 = y₂ 0; linear_combination h0
      · exact h1
      · exact h2
    · rintro ⟨d0, d1, d2⟩ hd
      simp only [Finset.mem_filter] at hd
      refine ⟨mkV3 (1 + d0) d1 d2, ?_, by simp [mkV3]⟩
      simp only [Finset.mem_filter, outsiders3, Finset.mem_sdiff, Finset.mem_univ, true_and]
      have hy'P : mkV3 (1 + d0) d1 d2 ∉ P3 := by simpa [mem_P3, syn3] using hd.2.1
      have hnc' : ¬ conf3 (mkV3 1 0 0) (mkV3 (1 + d0) d1 d2) := by
        intro hc; apply hd.2.2.2.2.1
        rw [conf3_iff] at hc
        refine ⟨?_, ?_, ?_⟩
        · rw [conf9, decide_eq_true_eq]; simpa [mkV3] using hc 0
        · rw [conf9, decide_eq_true_eq]; simpa [mkV3] using hc 1
        · rw [conf9, decide_eq_true_eq]; simpa [mkV3] using hc 2
      have hc1 : (planeNbr3 (mkV3 1 0 0)).card = 3 := e1_nbr_card
      have hc2 : (planeNbr3 (mkV3 (1 + d0) d1 d2)).card = 3 := by
        rw [syndrome_degree_law hy'P]
        have hnot36 : ¬ (syn3 (mkV3 (1 + d0) d1 d2) = 3 ∨ syn3 (mkV3 (1 + d0) d1 d2) = 6) := by
          simp only [syn3, mkV3_0, mkV3_1, mkV3_2]
          exact not_or.mpr ⟨hd.2.2.1, hd.2.2.2.1⟩
        exact if_neg hnot36
      have hinter : (planeNbr3 (mkV3 1 0 0) ∩ planeNbr3 (mkV3 (1 + d0) d1 d2)).card = 2 := by
        rw [card_inter_planeNbr3_eq 1 (d0, d1, d2)]; exact hd.2.2.2.2.2
      have hiu := Finset.card_union_add_card_inter (planeNbr3 (mkV3 1 0 0))
        (planeNbr3 (mkV3 (1 + d0) d1 d2))
      exact ⟨hy'P, hnc', by omega⟩
  rw [hbij2]
  exact check_e1_union4_count

/-- Lemma 1(3d): There are exactly 486 ordered (243 unordered) nonconfusable pairs of outsiders
    whose combined `P`-neighborhood has size 4. -/
theorem nonconfusable_union_four_ordered_count :
    ((outsiders3 ×ˢ outsiders3).filter fun p =>
      ¬ conf3 p.1 p.2 ∧ (planeNbr3 p.1 ∪ planeNbr3 p.2).card = 4).card = 486 := by
  let S := (outsiders3 ×ˢ outsiders3).filter fun p =>
    ¬ conf3 p.1 p.2 ∧ (planeNbr3 p.1 ∪ planeNbr3 p.2).card = 4
  have hsum : S.card = ∑ x ∈ outsiders3,
      (outsiders3.filter fun y => ¬ conf3 x y ∧ (planeNbr3 x ∪ planeNbr3 y).card = 4).card := by
    simp only [S, Finset.card_filter, Finset.sum_product]
  rw [hsum]
  have hsplit :
      ∑ x ∈ outsiders3,
        (outsiders3.filter fun y => ¬ conf3 x y ∧ (planeNbr3 x ∪ planeNbr3 y).card = 4).card =
      ∑ x ∈ deg3Outsiders,
        (outsiders3.filter fun y => ¬ conf3 x y ∧ (planeNbr3 x ∪ planeNbr3 y).card = 4).card := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro x hx hx3
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy ⟨hnc, hu4⟩
    have hxP : x ∉ P3 := (Finset.mem_sdiff.mp hx).2
    have hyP : y ∉ P3 := (Finset.mem_sdiff.mp hy).2
    exact hx3 (union_four_pair_deg3 hxP hyP hnc hu4).1
  rw [hsplit]
  calc ∑ x ∈ deg3Outsiders,
        (outsiders3.filter fun y => ¬ conf3 x y ∧ (planeNbr3 x ∪ planeNbr3 y).card = 4).card
      = ∑ _x ∈ deg3Outsiders, 1 := Finset.sum_congr rfl fun x hx => union_four_partner_count hx
    _ = deg3Outsiders.card := by simp
    _ = 486 := deg3Outsiders_card

set_option linter.constructorNameAsVariable false in
theorem nonconfusable_union_four_pair_count :
    ((outsiders3.powersetCard 2).filter fun pair =>
      IsIndepSet G3 pair ∧ (planeNbrSet3 pair).card = 4).card = 243 := by
  let Ord := (outsiders3 ×ˢ outsiders3).filter fun p =>
    ¬ conf3 p.1 p.2 ∧ (planeNbr3 p.1 ∪ planeNbr3 p.2).card = 4
  let Unord := (outsiders3.powersetCard 2).filter fun pair =>
    IsIndepSet G3 pair ∧ (planeNbrSet3 pair).card = 4
  have h2 : Ord.card = 2 * Unord.card := by
    have hmap : ∀ p ∈ Ord, ({p.1, p.2} : Finset V3) ∈ Unord := by
      rintro ⟨x, y⟩ hp
      simp only [Ord, Finset.mem_filter, Finset.mem_product] at hp
      have hne : x ≠ y := fun heq => hp.2.1 (heq ▸ conf3_refl x)
      simp only [Unord, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨by intro z hz; simp at hz; rcases hz with rfl | rfl <;> [exact hp.1.1; exact hp.1.2],
        Finset.card_pair hne⟩, ?_, ?_⟩
      · intro u hu v hv hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact G3.irrefl hadj
        · exact hp.2.1 (Or.inr hadj)
        · exact hp.2.1 (Or.inr ((G3.adj_comm _ _).mp hadj))
        · exact G3.irrefl hadj
      · simpa [planeNbrSet3] using hp.2.2
    have hcard_eq : Ord.card = ∑ pair ∈ Unord, (Ord.filter fun p => ({p.1, p.2} : Finset V3) = pair).card := by
      exact Finset.card_eq_sum_card_fiberwise hmap
    rw [hcard_eq]
    have hfiber : ∀ pair ∈ Unord, (Ord.filter fun p => ({p.1, p.2} : Finset V3) = pair).card = 2 := by
      intro pair hpair
      simp only [Unord, Finset.mem_filter, Finset.mem_powersetCard] at hpair
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hpair.1.2
      have hxO : x ∈ outsiders3 := hpair.1.1 (by simp)
      have hyO : y ∈ outsiders3 := hpair.1.1 (by simp)
      have hnc : ¬ conf3 x y := by
        rintro (rfl | hadj)
        · exact hxy rfl
        · exact hpair.2.1 x (by simp) y (by simp) hadj
      have hu4 : (planeNbr3 x ∪ planeNbr3 y).card = 4 := by
        simpa [planeNbrSet3] using hpair.2.2
      have hEq : (Ord.filter fun p => ({p.1, p.2} : Finset V3) = {x, y}) = {(x, y), (y, x)} := by
        ext ⟨a, b⟩
        simp only [Ord, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, hncab, _⟩, hpair_eq⟩
          have hab : a ≠ b := fun h => hncab (h ▸ conf3_refl a)
          have ha : a = x ∨ a = y := by
            have : a ∈ ({x, y} : Finset V3) := hpair_eq ▸ by simp
            simpa using this
          have hb : b = x ∨ b = y := by
            have : b ∈ ({x, y} : Finset V3) := hpair_eq ▸ by simp
            simpa using this
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hab
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hxO, hyO⟩, hnc, hu4⟩, rfl⟩
          · refine ⟨⟨⟨hyO, hxO⟩, fun h => hnc (conf3_symm h), ?_⟩, Finset.pair_comm a b⟩
            rwa [Finset.union_comm]
      rw [hEq, Finset.card_pair]
      intro h; exact hxy (congrArg Prod.fst h)
    calc ∑ pair ∈ Unord, (Ord.filter fun p => ({p.1, p.2} : Finset V3) = pair).card
        = ∑ _pair ∈ Unord, 2 := Finset.sum_congr rfl hfiber
      _ = 2 * Unord.card := by simp [mul_comm]
  have hord := nonconfusable_union_four_ordered_count
  change Ord.card = 486 at hord
  change Unord.card = 243
  omega

end InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.PlaneGeometry
