import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Optimal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Reduction of a codebook in `ℝⁿ` to a constellation in `ℝ^{M-1}`, and almost orthonormal frames
extracted from near-optimal constellations with bounded coefficients. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

variable {M : ℕ}

/-- Every subspace of dimension at most `d` lies in the range of an isometry from `ℝ^d`. -/
lemma exists_isometry_range {n d : ℕ} (hd : d ≤ n) (V : Submodule ℝ (Euc n)) (hV : Module.finrank ℝ V ≤ d) :
    ∃ ι : Euc d →ₗᵢ[ℝ] Euc n, V ≤ LinearMap.range ι.toLinearMap := by
  classical
  set r := Module.finrank ℝ V
  let b := stdOrthonormalBasis ℝ V
  let v : Fin n → Euc n := fun i => if h : i.1 < r then (b ⟨i.1, h⟩ : Euc n) else 0
  let s : Set (Fin n) := {i | i.1 < r}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    have h1 : Orthonormal ℝ fun i => (b i : Euc n) :=
      b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
    have h2 := h1.comp (fun i : s => (⟨i.1.1, i.2⟩ : Fin r)) fun x y h => by
      apply Subtype.ext; apply Fin.ext; simpa using h
    convert h2 using 1
    funext i
    have hi : i.1.1 < r := i.2
    show (if h : i.1.1 < r then (b ⟨i.1.1, h⟩ : Euc n) else 0) = _
    rw [dif_pos hi]; rfl
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let e : Fin d → Fin n := Fin.castLE hd
  let f : Euc d →ₗ[ℝ] Euc n := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ (fun j => B (e j))
  have hf : ∀ j, f (EuclideanSpace.basisFun (Fin d) ℝ j) = B (e j) := fun j => by
    have := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr_basis ℝ (fun j => B (e j)) j
    simpa [f] using this
  let ι := f.isometryOfOrthonormal (v := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
    (by simpa using (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal) (by
      have := B.orthonormal.comp e (Fin.castLE_injective hd)
      convert this using 1
      funext j; simpa using hf j)
  refine ⟨ι, fun x hx => ?_⟩
  have hsum := b.sum_repr ⟨x, hx⟩
  have hsum' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : Euc n) := by
    calc x = ((∑ i, b.repr ⟨x, hx⟩ i • b i : V) : Euc n) := (congrArg Subtype.val hsum).symm
      _ = _ := by rw [Submodule.coe_sum]; rfl
  rw [hsum']
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have hi : i.1 < r := i.2
  refine ⟨EuclideanSpace.basisFun (Fin d) ℝ ⟨i.1, hi.trans_le hV⟩, ?_⟩
  show f _ = _
  rw [hf, hB (e ⟨i.1, hi.trans_le hV⟩) (by show i.1 < r; exact hi)]
  simp [v, e, hi]

/-- Reduction of a constellation to its affine hull plus an orthogonal offset. -/
theorem exists_reduction_dim [NeZero M] {n d : ℕ} (hn : d ≤ n) (c : Fin M → Euc n) (hdim : affDim c ≤ d) :
    ∃ (ι : Euc d →ₗᵢ[ℝ] Euc n) (u : Euc n) (C : Fin M → Euc d),
      (∀ x, ⟪u, ι x⟫ = 0) ∧ (∀ m, c m = u + ι (C m)) ∧ ∀ m, ‖C m‖ ^ 2 ≤ ‖c m‖ ^ 2 := by
  obtain ⟨ι, hι⟩ := exists_isometry_range hn _ hdim
  let ad := ContinuousLinearMap.adjoint ι.toContinuousLinearMap
  have had : ∀ x, ad (ι x) = x := fun x => by
    refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]; exact ι.inner_map_map x y
  have horth : ∀ y x, ⟪y - ι (ad y), ι x⟫ = 0 := fun y x => by
    rw [inner_sub_left, ι.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
    exact sub_self _
  have hc : ∀ m, c m = (c 0 - ι (ad (c 0))) + ι (ad (c m)) := by
    intro m
    have hmem : c m - c 0 ∈ vectorSpan ℝ (Set.range c) :=
      vsub_mem_vectorSpan ℝ ⟨m, rfl⟩ ⟨0, rfl⟩
    obtain ⟨x, hx⟩ := hι hmem
    have hx' : ι x = c m - c 0 := hx
    have : ι (ad (c m)) - ι (ad (c 0)) = c m - c 0 := by
      rw [← ι.map_sub, ← map_sub, ← hx', had]
    have h2 : c m = c 0 + (ι (ad (c m)) - ι (ad (c 0))) := by rw [this]; abel
    calc c m = c 0 + (ι (ad (c m)) - ι (ad (c 0))) := h2
      _ = _ := by abel
  refine ⟨ι, c 0 - ι (ad (c 0)), fun m => ad (c m), horth _, hc, fun m => ?_⟩
  conv_rhs => rw [hc m]
  rw [norm_add_sq_real, horth, ι.norm_map]
  nlinarith [sq_nonneg ‖c 0 - ι (ad (c 0))‖]

lemma affDim_le [NeZero M] {n : ℕ} (c : Fin M → Euc n) : affDim c ≤ M - 1 :=
  finrank_vectorSpan_range_le ℝ c (by
    rw [Fintype.card_fin]; have := Nat.pos_of_ne_zero (NeZero.ne M); omega)

/-- Reduction of a user's codebook to a constellation in `ℝ^{M-1}` plus an orthogonal offset. -/
theorem exists_reduction [NeZero M] {n : ℕ} (hn : M - 1 ≤ n) (c : Fin M → Euc n) :
    ∃ (ι : Euc (M - 1) →ₗᵢ[ℝ] Euc n) (u : Euc n) (C : Fin M → Euc (M - 1)),
      (∀ x, ⟪u, ι x⟫ = 0) ∧ (∀ m, c m = u + ι (C m)) ∧ ∀ m, ‖C m‖ ^ 2 ≤ ‖c m‖ ^ 2 :=
  exists_reduction_dim hn c (affDim_le c)

/-- Orthonormal vectors inside the affine directions of a constellation. -/
lemma exists_frame [NeZero M] {d R : ℕ} (C : Fin M → Euc d) (hR : R ≤ affDim C) :
    ∃ α : Fin R → Fin M → ℝ, (∀ r, ∑ m, α r m = 0) ∧
      ∀ r r', ⟪∑ m, α r m • C m, ∑ m, α r' m • C m⟫ = if r = r' then (1:ℝ) else 0 := by
  classical
  let V := vectorSpan ℝ (Set.range C)
  let b := stdOrthonormalBasis ℝ V
  have hrep : ∀ x ∈ V, ∃ a : Fin M → ℝ, ∑ m, a m = 0 ∧ ∑ m, a m • C m = x := by
    intro x hx
    rw [show V = _ from vectorSpan_range_eq_span_range_vsub_right ℝ C 0, Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨g, hg⟩ := hx
    refine ⟨fun m => g m - if m = 0 then ∑ l, g l else 0, by simp, ?_⟩
    rw [← hg]
    simp [sub_smul, smul_sub, Finset.sum_smul, ite_smul]
  choose! g hg1 hg2 using hrep
  refine ⟨fun r => g (b (Fin.castLE hR r)), fun r => hg1 _ (b _).2, fun r r' => ?_⟩
  rw [hg2 _ (b _).2, hg2 _ (b _).2]
  have := b.orthonormal
  rw [orthonormal_iff_ite] at this
  have h := this (Fin.castLE hR r) (Fin.castLE hR r')
  refine Eq.trans (b := if Fin.castLE hR r = Fin.castLE hR r' then (1:ℝ) else 0) h ?_
  exact if_congr (Fin.castLE_injective hR).eq_iff rfl rfl

/-- Data attached to a near-optimal constellation. -/
def GoodFrame {d R : ℕ} (C : Fin M → Euc d) (a₀ t : ℝ) (α : Fin R → Fin M → ℝ) : Prop :=
  (∀ r, ∑ m, α r m = 0) ∧ (∀ r m, |α r m| ≤ a₀) ∧
    ∀ r r', |⟪∑ m, α r m • C m, ∑ m, α r' m • C m⟫ - if r = r' then (1:ℝ) else 0| ≤ t

theorem local_data [NeZero M] (hM : 2 ≤ M) {A : ℝ} (hA : 0 < A) {t : ℝ} (ht : 0 < t) :
    ∃ κ > 0, ∃ a₀ ≥ 0, ∀ C ∈ {C ∈ Ball M (A + κ) | PcStar M A - κ ≤ Pc C},
      Function.Injective C ∧ ∃ α : Fin (R1 M A) → Fin M → ℝ, GoodFrame C a₀ t α := by
  classical
  have hcpt : IsCompact (Optimal M A) :=
    (isCompact_Ball A).inter_right (isClosed_eq continuous_Pc continuous_const)
  have hloc : ∀ C ∈ Optimal M A, ∃ α : Fin (R1 M A) → Fin M → ℝ, (∀ r, ∑ m, α r m = 0) ∧
      ∀ r r', ⟪∑ m, α r m • C m, ∑ m, α r' m • C m⟫ = if r = r' then (1:ℝ) else 0 := fun C hC =>
    exists_frame C (Nat.sInf_le ⟨C, hC, rfl⟩)
  choose! α hα0 hα1 using hloc
  let U : (Fin M → Euc (M - 1)) → Set (Fin M → Euc (M - 1)) := fun p => {C | ∀ r r',
    |⟪∑ m, α p r m • C m, ∑ m, α p r' m • C m⟫ - if r = r' then (1:ℝ) else 0| < t}
  have hUo : ∀ p, IsOpen (U p) := fun p => by
    have : U p = ⋂ r, ⋂ r', {C | |⟪∑ m, α p r m • C m, ∑ m, α p r' m • C m⟫ - if r = r' then (1:ℝ) else 0| < t} := by
      ext; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun r => isOpen_iInter_of_finite fun r' => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨s, hs, hcov⟩ := hcpt.elim_nhds_subcover U fun p hp => (hUo p).mem_nhds (by
    intro r r'; rw [hα1 p hp, sub_self, abs_zero]; exact ht)
  let I : Set (Fin M → Euc (M - 1)) := {C | ∀ p : {p : Fin M × Fin M // p.1 ≠ p.2}, C p.1.1 ≠ C p.1.2}
  have hIo : IsOpen I := by
    have : I = ⋂ p : {p : Fin M × Fin M // p.1 ≠ p.2}, {C | C p.1.1 ≠ C p.1.2} := by ext; simp [I]
    rw [this]
    exact isOpen_iInter_of_finite fun p => isOpen_ne_fun (by fun_prop) (by fun_prop)
  obtain ⟨κ, hκ, hsub⟩ := near_optimal (M := M) (A := A) (r := PcStar M A) (U := (⋃ p ∈ s, U p) ∩ I)
    ((isOpen_biUnion fun p _ => hUo p).inter hIo) (by
      rintro C ⟨hC, hge⟩
      have hO : C ∈ Optimal M A := ⟨hC, le_antisymm (Pc_le_PcStar hC) hge⟩
      exact ⟨hcov hO, fun p => (optimal_injective hM hA hO).ne p.2⟩)
  let a₀ : ℝ := ∑ p ∈ s, ∑ r, ∑ m, |α p r m|
  refine ⟨κ, hκ, a₀, by positivity, fun C hC => ?_⟩
  obtain ⟨h1, h2⟩ := hsub hC
  refine ⟨fun a b hab => by_contra fun hne => h2 ⟨(a, b), hne⟩ hab, ?_⟩
  simp only [Set.mem_iUnion, exists_prop] at h1
  obtain ⟨p, hp, hpC⟩ := h1
  refine ⟨α p, hα0 p (hs p hp), fun r m => ?_, fun r r' => (hpC r r').le⟩
  calc |α p r m| ≤ ∑ m, |α p r m| :=
        Finset.single_le_sum (f := fun m => |α p r m|) (fun _ _ => abs_nonneg _) (Finset.mem_univ m)
    _ ≤ ∑ r, ∑ m, |α p r m| := Finset.single_le_sum (f := fun r => ∑ m, |α p r m|) (fun _ _ => by positivity) (Finset.mem_univ r)
    _ ≤ a₀ := Finset.single_le_sum (f := fun p => ∑ r, ∑ m, |α p r m|) (fun _ _ => by positivity) hp

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
