import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.Obstruction
import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.Protocol
import Mathlib.Tactic

/-! Complete Theorem 3: degree bound for the gated inner-product witness,
exact `d = 1` (zero gate-width) and `d ≥ 2` rank-one distances,
quantum lower bound via Cleve--van Dam--Nielsen--Tapp (1999) as an explicit
cited hypothesis, and the critical threshold bracket `2^{-d}/64 ≤ τ*(d) ≤ 2^{1-d}`
with `τ*(1) = 1`. -/

open Finset Matrix
open scoped RealInnerProductSpace Classical

namespace InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank

/-- Split a word of length `m + q` into its left block (`Word m`) and right gate block (`Word q`). -/
def splitWord (m q : ℕ) : Word (m + q) ≃ Word m × Word q where
  toFun y := (fun i => y (Fin.castAdd q i), fun j => y (Fin.natAdd m j))
  invFun p := Fin.addCases p.1 p.2
  left_inv y := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp
    · simp
  right_inv := by
    rintro ⟨z, w⟩
    ext i <;> simp

/-- The `m`-bit inner product function `IP_m(x, z) = ∑_{i=1}^m x_i z_i (mod 2)`. -/
def innerProduct (m : ℕ) (x z : Word m) : ZMod 2 :=
  dotProduct x z

/-- The Theorem 3 witness `f_{d,m} : Word m → Word (m + (d - 1)) → ZMod 2`. -/
def obstructionFn (d m : ℕ) (x : Word m) (y : Word (m + (d - 1))) : ZMod 2 :=
  gatedInnerProduct x (splitWord m (d - 1) y)

/-- Theorem 3(1): `deg_{F₂}(f_{d,m}(x, ·)) ≤ d` for every `d ≥ 1`, `m`, and `x`. -/
theorem obstructionFn_degree {d m : ℕ} (hd : 1 ≤ d) (x : Word m) :
    obstructionFn d m x ∈ booleanDegreeSpace (m + (d - 1)) d := by
  let q := d - 1
  let gateSet : Finset (Fin (m + q)) := univ.image (Fin.natAdd m)
  have hgate_card : gateSet.card = q := by
    rw [Finset.card_image_of_injective _ (Fin.natAdd_injective q m), Finset.card_univ, Fintype.card_fin]
  have heq : obstructionFn d m x =
      ∑ i : Fin m, x i • monomial (insert (Fin.castAdd q i) gateSet) := by
    funext y
    simp only [obstructionFn, gatedInnerProduct, splitWord, Equiv.coe_fn_mk, dotProduct,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hnotmem : Fin.castAdd q i ∉ gateSet := by
      simp only [gateSet, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j hj
      have hval := congrArg Fin.val hj
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    have hmono : monomial (insert (Fin.castAdd q i) gateSet) y =
        y (Fin.castAdd q i) * ∏ j : Fin q, y (Fin.natAdd m j) := by
      unfold monomial
      rw [Finset.prod_insert hnotmem, Finset.prod_image]
      intro a _ b _ hab
      exact Fin.natAdd_injective q m hab
    rw [hmono, mul_assoc]
  rw [heq]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨insert (Fin.castAdd q i) gateSet, ?_, rfl⟩
  have hcard : (insert (Fin.castAdd q i) gateSet).card ≤ d := by
    calc (insert (Fin.castAdd q i) gateSet).card
        ≤ gateSet.card + 1 := Finset.card_insert_le _ _
      _ = q + 1 := by rw [hgate_card]
      _ = d := by omega
  exact hcard

/-- Linear isometry of `Rows` induced by an equivalence of finite index sets. -/
private noncomputable def rowsEquiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    Rows α ≃ₗᵢ[ℝ] Rows β where
  toFun v := WithLp.toLp 2 (fun b => v (e.symm b))
  invFun w := WithLp.toLp 2 (fun a => w (e a))
  left_inv v := by ext a; simp
  right_inv w := by ext b; simp
  map_add' _ _ := by ext b; simp
  map_smul' _ _ := by ext b; simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp e.symm (fun a => v a ^ 2)

private theorem projectionError_map_rowsEquiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (W : Submodule ℝ (Rows α)) (s : Rows α) :
    projectionError (W.map (rowsEquiv e).toLinearMap) (rowsEquiv e s) =
      projectionError W s := by
  let L := rowsEquiv e
  have hproj : (W.map L.toLinearMap).starProjection (L s) = L (W.starProjection s) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact Submodule.mem_map_of_mem (W.starProjection_apply_mem s)
    · rintro _ ⟨u, hu, rfl⟩
      rw [← map_sub]
      change ⟪L (s - W.starProjection s), L u⟫ = 0
      rw [L.inner_map_map]
      exact W.starProjection_inner_eq_zero s u hu
  unfold projectionError
  rw [hproj, ← map_sub, L.norm_map, Fintype.card_congr e]

/-- Theorem 3(2) for `d ≥ 2`: there exists a 1-dimensional subspace `V ⊆ Rows (Word (m + (d - 1)))`
such that EVERY row of `f_{d,m}` has exact squared `L²` distance `2^{1-d}`. -/
theorem obstructionFn_dist_ge_two {d m : ℕ} (hd : 2 ≤ d) :
    ∃ V : Submodule ℝ (Rows (Word (m + (d - 1)))),
      Module.finrank ℝ V = 1 ∧
      ∀ x : Word m,
        projectionError V (WithLp.toLp 2 fun y => binarySign (obstructionFn d m x y)) =
          (2 : ℝ)⁻¹ ^ (d - 1) := by
  let q := d - 1
  have hq : 0 < q := by omega
  let L := rowsEquiv (splitWord m q).symm
  let V : Submodule ℝ (Rows (Word (m + q))) := (gateComplementLine m q).map L.toLinearMap
  refine ⟨V, ?_, ?_⟩
  · rw [LinearEquiv.finrank_map_eq L.toLinearEquiv]
    exact gateComplementLine_rank_one hq
  · intro x
    have hrow : WithLp.toLp 2 (fun y => binarySign (obstructionFn d m x y)) =
        L (gatedSignRow (q := q) x) := by
      ext y
      simp [L, rowsEquiv, gatedSignRow, obstructionFn, q]
    rw [hrow, projectionError_map_rowsEquiv, gatedSignRow_error]
    rw [one_div, inv_pow]

/-- Theorem 3(2) for `d = 1` (zero gate-width): with `V = span {rowOne}` (`dim V = 1`),
every row of `f_{1,m}` has squared `L²` distance `≤ 1`, and every nonzero `x` achieves exact
distance `1 = 2^{1-1}` (so `max_x dist₂(S_x, V)² = 1` whenever `m ≥ 1`). -/
theorem obstructionFn_dist_one {m : ℕ} (hm : 1 ≤ m) :
    ∃ V : Submodule ℝ (Rows (Word (m + 0))),
      Module.finrank ℝ V = 1 ∧
      (∀ x : Word m,
        projectionError V (WithLp.toLp 2 fun y => binarySign (obstructionFn 1 m x y)) ≤ 1) ∧
      (∃ x : Word m,
        projectionError V (WithLp.toLp 2 fun y => binarySign (obstructionFn 1 m x y)) = 1) := by
  let V : Submodule ℝ (Rows (Word (m + 0))) := Submodule.span ℝ {rowOne}
  have h1ne : (rowOne : Rows (Word (m + 0))) ≠ 0 := by
    intro h0
    have := congrArg (fun v : Rows (Word (m + 0)) => v 0) h0
    simp [rowOne] at this
  have hV_dim : Module.finrank ℝ V = 1 := finrank_span_singleton h1ne
  have hrow_eq : ∀ x : Word m,
      WithLp.toLp 2 (fun y => binarySign (obstructionFn 1 m x y)) = walshRow x := by
    intro x; ext y
    simp [obstructionFn, gatedInnerProduct, splitWord, walshRow, walshCharacter]
  refine ⟨V, hV_dim, ?_, ?_⟩
  · intro x
    have h0mem : (0 : Rows (Word (m + 0))) ∈ V := V.zero_mem
    have hle := projectionError_le_of_mem V (WithLp.toLp 2 fun y => binarySign (obstructionFn 1 m x y)) 0 h0mem
    have hmean : uniformMean (fun z : Word (m + 0) =>
        ((WithLp.toLp 2 fun y => binarySign (obstructionFn 1 m x y)) z - (0 : Rows (Word (m + 0))) z) ^ 2) = 1 := by
      unfold uniformMean
      have hsq : ∀ z : Word (m + 0),
          ((WithLp.toLp 2 fun y => binarySign (obstructionFn 1 m x y)) z - (0 : Rows (Word (m + 0))) z) ^ 2 = 1 := by
        intro z
        change (binarySign (obstructionFn 1 m x z) - 0) ^ 2 = 1
        rw [sub_zero]; exact binarySign_sq _
      simp_rw [hsq]
      simp [Fintype.card_ne_zero]
    rwa [hmean] at hle
  · -- Witness x = Pi.single ⟨0, hm⟩ 1 ≠ 0
    let x₀ : Word m := Pi.single ⟨0, hm⟩ 1
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have hv := congrFun h0 ⟨0, hm⟩
      simp [x₀] at hv
    refine ⟨x₀, ?_⟩
    rw [hrow_eq x₀]
    -- walshRow x₀ is orthogonal to rowOne, so starProjection onto span{rowOne} is 0
    have hproj0 : V.starProjection (walshRow x₀) = 0 := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero V.zero_mem
      intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [sub_zero, real_inner_smul_right]
      suffices ⟪walshRow x₀, (rowOne : Rows (Word (m + 0)))⟫ = 0 by simp [this]
      rw [PiLp.inner_apply]
      have hsum : ∑ z : Word m, (rowOne : Rows (Word m)) z * walshCharacter x₀ z = 0 := by
        have : ∀ z : Word m, (rowOne : Rows (Word m)) z * walshCharacter x₀ z = walshCharacter x₀ z := by
          intro z; simp [rowOne]
        simp_rw [this, walsh_sum, hx₀_ne, ite_false]
      simpa [RCLike.inner_apply, walshRow] using hsum
    unfold projectionError
    rw [hproj0, sub_zero, EuclideanSpace.real_norm_sq_eq]
    have h1 : ∀ z : Word m, (walshRow x₀).ofLp z ^ 2 = 1 := fun z => by
      change walshCharacter x₀ z ^ 2 = 1
      exact binarySign_sq _
    simp_rw [h1]
    simp

/-- Unified Theorem 3(2) for all `d ≥ 1` and `m ≥ 1`:
there exists a 1-dimensional subspace `V` with `max_x dist₂(S_x, V)² = 2^{1-d}`. -/
theorem obstructionFn_dist_exact {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∃ V : Submodule ℝ (Rows (Word (m + (d - 1)))),
      Module.finrank ℝ V = 1 ∧
      (∀ x : Word m,
        projectionError V (WithLp.toLp 2 fun y => binarySign (obstructionFn d m x y)) ≤
          (2 : ℝ)⁻¹ ^ (d - 1)) ∧
      (∃ x : Word m,
        projectionError V (WithLp.toLp 2 fun y => binarySign (obstructionFn d m x y)) =
          (2 : ℝ)⁻¹ ^ (d - 1)) := by
  by_cases hd1 : d = 1
  · subst hd1
    simpa using obstructionFn_dist_one hm
  · obtain ⟨V, hdim, hall⟩ := obstructionFn_dist_ge_two (m := m) (by omega : 2 ≤ d)
    exact ⟨V, hdim, fun x => (hall x).le, ⟨0, hall 0⟩⟩

/-- Theorem 3(3): `Q*(f_{d,m}) ≥ Q*(IP_m)` via input restriction to `w = 1^{d-1}`. -/
theorem QuantumCommModel.obstruction_ge_IP (M : QuantumCommModel) (d m : ℕ) :
    M.QStar (innerProduct m) ≤ M.QStar (obstructionFn d m) := by
  let ψ : Word m → Word (m + (d - 1)) := fun z =>
    (splitWord m (d - 1)).symm (z, fun _ => 1)
  have hrestrict : (fun x z => obstructionFn d m x (ψ z)) = innerProduct m := by
    funext x z
    simp only [obstructionFn, ψ, Equiv.apply_symm_apply, innerProduct]
    exact gatedInnerProduct_restrict x z
  have hmono := M.mono_restrict (obstructionFn d m) id ψ
  simpa only [id_eq, hrestrict] using hmono

/-- Cited Cleve--van Dam--Nielsen--Tapp (1999) lower bound hypothesis:
`Q*(IP_m) = Ω(m)` (i.e. `∃ c > 0, ∀ m ≥ 1, c * m ≤ Q*(IP_m)`). -/
def CleveInnerProductLowerBound (M : QuantumCommModel) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → c * (m : ℝ) ≤ M.QStar (innerProduct m)

/-- Admissible rank-1 squared-`L²` tolerance `τ ≥ 0` at degree `d` (Section V):
there exists a finite constant `C` bounding `Q*(f)` for all nonempty finite `X`, `n ≥ 1`,
and degree-`≤ d` functions within squared `L²` distance `τ` of a 1-dimensional subspace. -/
def AdmissibleRankOneTolerance (M : QuantumCommModel) (d : ℕ) (τ : ℝ) : Prop :=
  0 ≤ τ ∧ ∃ C : ℝ,
    ∀ (X : Type) [Fintype X] [Nonempty X] (n : ℕ), 1 ≤ n →
      ∀ (f : X → Word n → ZMod 2),
        (∀ x, f x ∈ booleanDegreeSpace n d) →
        (∃ V : Submodule ℝ (Rows (Word n)),
          Module.finrank ℝ V = 1 ∧
          ∀ x, projectionError V (WithLp.toLp 2 fun z => binarySign (f x z)) ≤ τ) →
        M.QStar f ≤ C

/-- Critical rank-1 squared-`L²` threshold `τ*(d)` (Section V). -/
noncomputable def criticalThreshold (M : QuantumCommModel) (d : ℕ) : ℝ :=
  sSup {τ : ℝ | AdmissibleRankOneTolerance M d τ}

/-- Theorem 3 threshold bracket and exact `d = 1` value:
Assuming Cleve--van Dam--Nielsen--Tapp (1999), `2^{-d}/64 ≤ τ*(d) ≤ 2^{1-d}` for all `d ≥ 1`,
and `τ*(1) = 1`. -/
theorem QuantumCommModel.theorem3_threshold_bracket (M : QuantumCommModel)
    (hCleve : CleveInnerProductLowerBound M) :
    (∀ d : ℕ, 1 ≤ d →
      (2 : ℝ)⁻¹ ^ d / 64 ≤ criticalThreshold M d ∧
      criticalThreshold M d ≤ (2 : ℝ)⁻¹ ^ (d - 1)) ∧
    criticalThreshold M 1 = 1 := by
  have hub : ∀ d : ℕ, 1 ≤ d → ∀ τ : ℝ, AdmissibleRankOneTolerance M d τ →
      τ ≤ (2 : ℝ)⁻¹ ^ (d - 1) := by
    intro d hd τ ⟨_, C, hC⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨c, hc0, hIP⟩ := hCleve
    -- Choose m ≥ 1 with c * m > C
    let m : ℕ := max 1 (⌈C / c⌉₊ + 1)
    have hm1 : 1 ≤ m := le_max_left _ _
    have hm_gt : C < c * (m : ℝ) := by
      have hle : C / c ≤ (⌈C / c⌉₊ : ℝ) := Nat.le_ceil _
      have hm_ge : (⌈C / c⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by
        have : ⌈C / c⌉₊ + 1 ≤ m := le_max_right _ _
        exact_mod_cast this
      have hdiv : C / c < (m : ℝ) := by linarith
      linarith [(div_lt_iff₀ hc0).mp hdiv]
    obtain ⟨V, hVdim, hVerr, _⟩ := obstructionFn_dist_exact hd hm1
    have hbound := hC (Word m) (m + (d - 1)) (by omega) (obstructionFn d m)
      (fun x => obstructionFn_degree hd x)
      ⟨V, hVdim, fun x => (hVerr x).trans hgt.le⟩
    have hlb : c * (m : ℝ) ≤ M.QStar (obstructionFn d m) :=
      (hIP m hm1).trans (M.obstruction_ge_IP d m)
    linarith
  have hlower : ∀ d : ℕ, 1 ≤ d → AdmissibleRankOneTolerance M d ((2 : ℝ)⁻¹ ^ d / 64) := by
    intro d hd
    refine ⟨by positivity, 100 * (2 : ℝ) ^ (d - 1) * Real.logb 2 3, ?_⟩
    intro X _ _ n _ f hdeg ⟨V, hVdim, hVerr⟩
    have h := M.theorem1_bound hd f hdeg V hVerr
    rw [hVdim] at h
    norm_num at h ⊢
    exact h
  have hbracket : ∀ d : ℕ, 1 ≤ d →
      (2 : ℝ)⁻¹ ^ d / 64 ≤ criticalThreshold M d ∧
      criticalThreshold M d ≤ (2 : ℝ)⁻¹ ^ (d - 1) := by
    intro d hd
    have hne : {τ : ℝ | AdmissibleRankOneTolerance M d τ}.Nonempty :=
      ⟨(2 : ℝ)⁻¹ ^ d / 64, hlower d hd⟩
    have hbdd : BddAbove {τ : ℝ | AdmissibleRankOneTolerance M d τ} :=
      ⟨(2 : ℝ)⁻¹ ^ (d - 1), fun τ hτ => hub d hd τ hτ⟩
    exact ⟨le_csSup hbdd (hlower d hd), csSup_le hne (fun τ hτ => hub d hd τ hτ)⟩
  refine ⟨hbracket, ?_⟩
  -- Exact value τ*(1) = 1
  apply le_antisymm
  · simpa using (hbracket 1 le_rfl).2
  · -- Every τ ∈ [0, 1) is admissible at d = 1 via Corollary 1(2)
    have hbdd : BddAbove {τ : ℝ | AdmissibleRankOneTolerance M 1 τ} :=
      ⟨1, fun τ hτ => by simpa using hub 1 le_rfl τ hτ⟩
    by_contra hlt
    push Not at hlt
    let τ₀ : ℝ := max 0 ((criticalThreshold M 1 + 1) / 2)
    have hτ₀_nn : 0 ≤ τ₀ := le_max_left _ _
    have hτ₀_lt1 : τ₀ < 1 := by
      dsimp [τ₀]
      exact max_lt (by norm_num) (by linarith)
    have hτ₀_gt : criticalThreshold M 1 < τ₀ := by
      dsimp [τ₀]
      exact lt_max_of_lt_right (by linarith)
    have hadm : AdmissibleRankOneTolerance M 1 τ₀ := by
      refine ⟨hτ₀_nn, (⌈Real.logb 2 (2 / (1 - τ₀))⌉₊ : ℝ), ?_⟩
      intro X _ _ n _ f hdeg ⟨V, hVdim, hVerr⟩
      have hcor := M.corollary1_degreeOne f hdeg V hτ₀_lt1 hVerr
      rw [hVdim, Nat.cast_one, mul_one] at hcor
      exact hcor.1.trans hcor.2
    have hle : τ₀ ≤ criticalThreshold M 1 := le_csSup hbdd hadm
    linarith

end InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank
