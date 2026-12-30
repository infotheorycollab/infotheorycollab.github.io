import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.CanonDepthOne
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.CanonSecond

/-! The symmetrized coordinate vector of the coupled copy relaxation. -/

open InfoTheory
open InfoTheory.Bridge
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped BigOperators

namespace InfoTheory.PaperProofs.VamosDepth2InformationRatio

noncomputable section

theorem coordinate_base (c : Case) (m : ℕ) : coordinate c .base m =
    2 + (stabilizer c.dealer).foldl (fun z p => min z (permute p m)) m := rfl

theorem coordinate_depthOne (c : Case) (m : ℕ) :
    coordinate c .depthOne m = 258 + canonicalCopy c .depthOne m := rfl

theorem coordinate_first (c : Case) (m : ℕ) :
    coordinate c .first m = 68100 + canonicalCopy c .first m := rfl

theorem coordinate_second (c : Case) (m : ℕ) :
    coordinate c .second m = 69124 + canonicalCopy c .second m := rfl

open Classical in
/-- Read a function of masks at a coordinate of one block. -/
def pickMask (c : Case) (b : Block) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if h : ∃ m < 2 ^ (c.layout b).width, coordinate c b m = n then f h.choose else 0

theorem pickMask_eq {c : Case} {b : Block} {f : ℕ → ℝ}
    (hf : ∀ m₁ < 2 ^ (c.layout b).width, ∀ m₂ < 2 ^ (c.layout b).width,
      coordinate c b m₁ = coordinate c b m₂ → f m₁ = f m₂)
    {m : ℕ} (hm : m < 2 ^ (c.layout b).width) :
    pickMask c b f (coordinate c b m) = f m := by
  have hex : ∃ m' < 2 ^ (c.layout b).width, coordinate c b m' = coordinate c b m := ⟨m, hm, rfl⟩
  unfold pickMask
  rw [dite_eq_left hex]
  exact hf _ hex.choose_spec.1 _ hm hex.choose_spec.2

/-- The vector `(M, ḡ, h̄_d1, h̄₁, h̄₂)` with one coordinate for each symmetry orbit.
Coordinate zero is the affine constant and coordinate one is the share cost. -/
def symVec {k : ℕ} (c : Case) (M : ℝ) (P : ProbDist (Fin 8 → Fin k)) (n : ℕ) : ℝ :=
  if n = 0 then 1
  else if n = 1 then M
  else if n < 258 then gBar c P (n - 2)
  else if n < 68100 then pickMask c .depthOne (hd1Bar c P) n
  else if n < 69124 then pickMask c .first (h1Bar c P) n
  else pickMask c .second (h2Bar c P) n

theorem symVec_zero {k : ℕ} (c : Case) (M : ℝ) (P : ProbDist (Fin 8 → Fin k)) :
    symVec c M P 0 = 1 := rfl

theorem symVec_one {k : ℕ} (c : Case) (M : ℝ) (P : ProbDist (Fin 8 → Fin k)) :
    symVec c M P 1 = M := rfl

theorem symVec_base {k : ℕ} (c : Case) (M : ℝ) (P : ProbDist (Fin 8 → Fin k)) {m : ℕ}
    (hm : m < 256) : symVec c M P (coordinate c .base m) = gBar c P m := by
  have hle : (stabilizer c.dealer).foldl (fun z p => min z (permute p m)) m ≤ m :=
    foldl_min_le_init (fun p => permute p m) (stabilizer c.dealer) m
  rw [coordinate_base, ← gBar_canon c P m]
  generalize (stabilizer c.dealer).foldl (fun z p => min z (permute p m)) m = u at hle ⊢
  unfold symVec
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem symVec_depthOne {k : ℕ} (c : Case) (hc : c.depthOneCopies ≠ 0) (M : ℝ)
    (P : ProbDist (Fin 8 → Fin k)) {m : ℕ} (hm : m < 2 ^ (c.layout .depthOne).width) :
    symVec c M P (coordinate c .depthOne m) = hd1Bar c P m := by
  have hlt := canonicalCopy_lt_depthOne c m
  have hco := coordinate_depthOne c m
  unfold symVec
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  refine pickMask_eq (fun m₁ h₁ m₂ h₂ h => hd1Bar_eq_of_canon c hc P h₁ h₂ ?_) hm
  rw [coordinate_depthOne, coordinate_depthOne] at h
  omega

theorem symVec_first {k : ℕ} (c : Case) (M : ℝ) (P : ProbDist (Fin 8 → Fin k)) {m : ℕ}
    (hm : m < 2 ^ (c.layout .first).width) :
    symVec c M P (coordinate c .first m) = h1Bar c P m := by
  have hlt := canonicalCopy_lt_first c m
  have hco := coordinate_first c m
  unfold symVec
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  refine pickMask_eq (fun m₁ h₁ m₂ h₂ h => h1Bar_eq_of_canon c P h₁ h₂ ?_) hm
  rw [coordinate_first, coordinate_first] at h
  omega

theorem symVec_second {k : ℕ} (c : Case) (M : ℝ) (P : ProbDist (Fin 8 → Fin k)) {m : ℕ}
    (hm : m < 2 ^ (c.layout .second).width) :
    symVec c M P (coordinate c .second m) = h2Bar c P m := by
  have hco := coordinate_second c m
  unfold symVec
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  refine pickMask_eq (fun m₁ h₁ m₂ h₂ h => h2Bar_eq_of_canon c P h₁ h₂ ?_) hm
  rw [coordinate_second, coordinate_second] at h
  omega

/-- The averaged entropy profile of each block. -/
def blockBar {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) : Block → ℕ → ℝ
  | .base => gBar c P
  | .depthOne => hd1Bar c P
  | .first => h1Bar c P
  | .second => h2Bar c P

/-- Every admissible coordinate reads the averaged entropy profile of its block. -/
theorem symVec_block {k : ℕ} (c : Case) (M : ℝ) (P : ProbDist (Fin 8 → Fin k)) {b : Block}
    (hb : b ≠ .depthOne ∨ c.depthOneCopies ≠ 0) {m : ℕ} (hm : m < 2 ^ (c.layout b).width) :
    symVec c M P (coordinate c b m) = blockBar c P b m := by
  cases b with
  | base => exact symVec_base c M P hm
  | depthOne => exact symVec_depthOne c (hb.resolve_left fun h => h rfl) M P hm
  | first => exact symVec_first c M P hm
  | second => exact symVec_second c M P hm

theorem inRange_spec {c : Case} {b : Block} {m : ℕ} (h : inRange c b m = true) :
    (b ≠ .depthOne ∨ c.depthOneCopies ≠ 0) ∧ m < 2 ^ (c.layout b).width := by
  unfold inRange at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨by simpa using h1, by simpa using h2⟩

/-! ### Shannon inequalities for averaged entropy profiles -/

/-- A set function on masks with the monotonicity and submodularity rows. -/
structure MaskPolymatroid (w : ℕ) (f : ℕ → ℝ) : Prop where
  mono : ∀ a b, maskSubset w a ⊆ maskSubset w b → f a ≤ f b
  submod : ∀ m i j, f m + f (m ||| i ||| j) ≤ f (m ||| i) + f (m ||| j)

theorem maskPolymatroid_maskEnt {w : ℕ} {A : Type*} [Fintype A] (Q : ProbDist (Fin w → A)) :
    MaskPolymatroid w (maskEnt Q) := by
  have hp := subsetEntropy_isPolymatroid Q
  refine ⟨fun a b h => hp.2.1 _ _ h, fun m i j => ?_⟩
  have h1 := hp.2.2 (maskSubset w (m ||| i)) (maskSubset w (m ||| j))
  have hu : maskSubset w (m ||| i) ∪ maskSubset w (m ||| j) = maskSubset w (m ||| i ||| j) := by
    rw [maskSubset_union, maskSubset_union, maskSubset_union, maskSubset_union]
    ext t
    simp only [Finset.mem_union]
    tauto
  have hi : maskSubset w m ⊆ maskSubset w (m ||| i) ∩ maskSubset w (m ||| j) := by
    rw [maskSubset_union, maskSubset_union]
    exact Finset.subset_inter Finset.subset_union_left Finset.subset_union_left
  have h2 := hp.2.1 _ _ hi
  rw [hu] at h1
  unfold maskEnt
  linarith

theorem MaskPolymatroid.div {w : ℕ} {f : ℕ → ℝ} (h : MaskPolymatroid w f) {a : ℝ} (ha : 0 ≤ a) :
    MaskPolymatroid w fun m => f m / a := by
  refine ⟨fun x y hxy => div_le_div_of_nonneg_right (h.mono x y hxy) ha, fun m i j => ?_⟩
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (h.submod m i j) ha

theorem MaskPolymatroid.avg {w e : ℕ} {F : List ℕ → ℕ → ℝ} (h : ∀ p, MaskPolymatroid w (F p)) :
    MaskPolymatroid w fun m => avgStab e fun p => F p m := by
  refine ⟨fun x y hxy => avgStab_le fun p _ => (h p).mono x y hxy, fun m i j => ?_⟩
  rw [← avgStab_add, ← avgStab_add]
  exact avgStab_le fun p _ => (h p).submod m i j

theorem MaskPolymatroid.sum {w : ℕ} {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℝ}
    (h : ∀ i, MaskPolymatroid w (F i)) : MaskPolymatroid w fun m => ∑ i ∈ s, F i m := by
  refine ⟨fun x y hxy => Finset.sum_le_sum fun i _ => (h i).mono x y hxy, fun m i j => ?_⟩
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ => (h u).submod m i j

theorem maskPolymatroid_blockBar {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k))
    (hpos : 0 < maskEnt P (2 ^ c.dealer)) (b : Block) :
    MaskPolymatroid (c.layout b).width (blockBar c P b) := by
  cases b with
  | base => exact MaskPolymatroid.avg fun p => (maskPolymatroid_maskEnt (relabelByList p P)).div hpos.le
  | depthOne =>
    exact MaskPolymatroid.div (MaskPolymatroid.sum (pagePerms c) fun ps =>
      MaskPolymatroid.avg fun p => (maskPolymatroid_maskEnt
        (flatCopyDistPerm (c.layout .depthOne) ps (relabelByList p P))).div hpos.le)
      (Nat.cast_nonneg _)
  | first =>
    exact MaskPolymatroid.avg fun p => (maskPolymatroid_maskEnt
      (flatCopyDist (c.layout .first) (relabelByList p P))).div hpos.le
  | second =>
    exact MaskPolymatroid.avg fun p => (maskPolymatroid_maskEnt
      (flatCopyDist (c.layout .second) (flatCopyDist (c.layout .first) (relabelByList p P)))).div hpos.le

end

end InfoTheory.PaperProofs.VamosDepth2InformationRatio
