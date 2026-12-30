import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
# Projective Space Incidence Parameters and Lemma 1 (Point--Hyperplane Avoidance)

Formalizes the projective incidence parameters `N, D, λ` of `PG(d, q)` (Eqs. (4)–(6))
and Lemma 1 (`lem:avoidance`) of `paper/mr-lrc-field-size-bounds/main.tex`.
-/

namespace InfoTheory.PaperProofs.MrLrcFieldSizeBounds

open scoped BigOperators Matrix

section PGParams

/-- Number of points (and hyperplanes) in `PG(d, q)`: `N = (q^{d+1} - 1)/(q - 1)`. -/
def pgN (d q : ℕ) : ℕ := ∑ i ∈ Finset.range (d + 1), q ^ i

/-- Number of hyperplanes through a point in `PG(d, q)`: `D = (q^d - 1)/(q - 1)`. -/
def pgD (d q : ℕ) : ℕ := ∑ i ∈ Finset.range d, q ^ i

/-- Number of hyperplanes through two distinct points in `PG(d, q)`: `λ = (q^{d-1} - 1)/(q - 1)`. -/
def pgLam (d q : ℕ) : ℕ := ∑ i ∈ Finset.range (d - 1), q ^ i

lemma pgN_eq_one_add_mul_pgD (d q : ℕ) : pgN d q = 1 + q * pgD d q := by
  unfold pgN pgD
  rw [Finset.sum_range_succ', pow_zero, add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']

lemma pgD_eq_one_add_mul_pgLam {d : ℕ} (hd : 1 ≤ d) (q : ℕ) :
    pgD d q = 1 + q * pgLam d q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simpa [pgD, pgLam, pgN] using pgN_eq_one_add_mul_pgD k q

lemma mul_sub_one_pgN (d q : ℕ) (hq : 1 ≤ q) :
    (q - 1) * pgN d q = q ^ (d + 1) - 1 := by
  induction d with
  | zero => simp [pgN]
  | succ d ih =>
    unfold pgN
    rw [Finset.sum_range_succ, mul_add]
    change (q - 1) * pgN d q + (q - 1) * q ^ (d + 1) = q ^ (d + 2) - 1
    rw [ih]
    have h1 : 1 ≤ q ^ (d + 1) := Nat.one_le_pow _ _ hq
    have h2 : (q - 1) * q ^ (d + 1) = q ^ (d + 2) - q ^ (d + 1) := by
      rw [Nat.sub_mul, one_mul, ← pow_succ']
    rw [h2]
    have h3 : q ^ (d + 1) ≤ q ^ (d + 2) := Nat.pow_le_pow_right hq (by omega)
    omega

lemma pgN_eq_div (d q : ℕ) (hq : 2 ≤ q) :
    pgN d q = (q ^ (d + 1) - 1) / (q - 1) := by
  have hpos : 0 < q - 1 := by omega
  rw [← mul_sub_one_pgN d q (by omega), Nat.mul_div_cancel_left _ hpos]

lemma pgD_eq_div (d q : ℕ) (hq : 2 ≤ q) :
    pgD d q = (q ^ d - 1) / (q - 1) := by
  cases d with
  | zero => simp [pgD]
  | succ k => simpa [pgD, pgN] using pgN_eq_div k q hq

lemma pgLam_eq_div {d : ℕ} (hd : 1 ≤ d) (q : ℕ) (hq : 2 ≤ q) :
    pgLam d q = (q ^ (d - 1) - 1) / (q - 1) := by
  simpa [pgLam, pgD] using pgD_eq_div (d - 1) q hq

/-- Eq. (5a): `D - λ = q^{d - 1}` (written as `D = λ + q^{d - 1}`). -/
lemma pgD_eq_pgLam_add_pow {d : ℕ} (hd : 1 ≤ d) (q : ℕ) :
    pgD d q = pgLam d q + q ^ (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp [pgD, pgLam, Finset.sum_range_succ]

/-- Eq. (5b): `D^2 = N * λ + q^{d - 1}`. -/
lemma pgD_sq_eq {d : ℕ} (hd : 1 ≤ d) (q : ℕ) :
    pgD d q ^ 2 = pgN d q * pgLam d q + q ^ (d - 1) := by
  have h1 := pgN_eq_one_add_mul_pgD d q
  have h2 := pgD_eq_one_add_mul_pgLam hd q
  have h3 := pgD_eq_pgLam_add_pow hd q
  zify at h1 h2 h3 ⊢
  nlinarith

lemma pgLam_pos {d q : ℕ} (hd : 2 ≤ d) : 0 < pgLam d q := by
  unfold pgLam
  have h0 : 0 ∈ Finset.range (d - 1) := Finset.mem_range.mpr (by omega)
  calc 0 < q ^ 0 := by simp
    _ ≤ ∑ i ∈ Finset.range (d - 1), q ^ i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0

/-- Eq. (6a): `D / λ ≤ q + 1` for `d ≥ 2, q ≥ 2`. -/
lemma pgD_div_pgLam_le {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) :
    (pgD d q : ℝ) / (pgLam d q : ℝ) ≤ (q + 1 : ℝ) := by
  have hlam : (0 : ℝ) < pgLam d q := Nat.cast_pos.mpr (pgLam_pos hd)
  rw [div_le_iff₀ hlam]
  have hD : (pgD d q : ℝ) = 1 + (q : ℝ) * pgLam d q := by
    exact_mod_cast pgD_eq_one_add_mul_pgLam (by omega) q
  have hlam1 : (1 : ℝ) ≤ pgLam d q := by
    exact_mod_cast (pgLam_pos (q := q) hd)
  nlinarith

/-- Eq. (6b): `N / λ < (q + 1)^2` for `d ≥ 2, q ≥ 2`. -/
lemma pgN_div_pgLam_lt {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) :
    (pgN d q : ℝ) / (pgLam d q : ℝ) < ((q + 1 : ℝ)) ^ 2 := by
  have hlam : (0 : ℝ) < pgLam d q := Nat.cast_pos.mpr (pgLam_pos hd)
  rw [div_lt_iff₀ hlam]
  have hN : (pgN d q : ℝ) = 1 + (q : ℝ) * pgD d q := by
    exact_mod_cast pgN_eq_one_add_mul_pgD d q
  have hD : (pgD d q : ℝ) = 1 + (q : ℝ) * pgLam d q := by
    exact_mod_cast pgD_eq_one_add_mul_pgLam (by omega) q
  have hlam1 : (1 : ℝ) ≤ pgLam d q := by
    exact_mod_cast (pgLam_pos (q := q) hd)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith

end PGParams

section PGModel

open scoped Classical

variable {F : Type*} [Field F]

/-- Points of `PG(d, F)`: 1-dimensional subspaces of `F^{d+1}`. -/
abbrev PGPoint (d : ℕ) (F : Type*) [Field F] :=
  {p : Submodule F (Fin (d + 1) → F) // Module.finrank F p = 1}

/-- Hyperplanes of `PG(d, F)`: `d`-dimensional subspaces of `F^{d+1}`. -/
abbrev PGHyperplane (d : ℕ) (F : Type*) [Field F] :=
  {π : Submodule F (Fin (d + 1) → F) // Module.finrank F π = d}

/-- Orthogonal complement of a subspace `W ≤ F^m` with respect to the standard dot product. -/
def dotOrth {m : ℕ} (W : Submodule F (Fin m → F)) : Submodule F (Fin m → F) where
  carrier := {v | ∀ w ∈ W, v ⬝ᵥ w = 0}
  add_mem' ha hb w hw := by simp [add_dotProduct, ha w hw, hb w hw]
  zero_mem' w _ := by simp
  smul_mem' c v hv w hw := by simp [smul_dotProduct, hv w hw]

lemma mem_dotOrth {m : ℕ} {W : Submodule F (Fin m → F)} {v : Fin m → F} :
    v ∈ dotOrth W ↔ ∀ w ∈ W, v ⬝ᵥ w = 0 := Iff.rfl

/-- Orthogonal complement of a single vector `v` is the kernel of `w ↦ v ⬝ᵥ w`. -/
def dotLin {m : ℕ} (v : Fin m → F) : (Fin m → F) →ₗ[F] F where
  toFun w := v ⬝ᵥ w
  map_add' x y := dotProduct_add v x y
  map_smul' c x := by simp [dotProduct_smul]

lemma dotOrth_span_singleton {m : ℕ} (v : Fin m → F) :
    dotOrth (Submodule.span F {v}) = LinearMap.ker (dotLin v) := by
  ext w
  simp only [mem_dotOrth, LinearMap.mem_ker, dotLin, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro h
    rw [dotProduct_comm]
    exact h v (Submodule.subset_span (Set.mem_singleton v))
  · intro h u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [dotProduct_comm, smul_dotProduct, h, smul_zero]

lemma dotLin_surjective_of_ne_zero {m : ℕ} {v : Fin m → F} (hv : v ≠ 0) :
    Function.Surjective (dotLin v) := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  rcases hex with ⟨i, hi⟩
  intro c
  refine ⟨fun j => if j = i then c * (v i)⁻¹ else 0, ?_⟩
  simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    rw [mul_left_comm, mul_inv_cancel₀ hi, mul_one]
  · intro j _ hji; simp [hji]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

lemma finrank_dotOrth_of_finrank_one {m : ℕ} (p : Submodule F (Fin m → F))
    (hp : Module.finrank F p = 1) :
    Module.finrank F (dotOrth p) = m - 1 := by
  have hne : p ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hp; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v, hv_mem, hv_ne⟩
  have hp_eq : p = Submodule.span F {v} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hv_mem
    · rw [finrank_span_singleton hv_ne, hp]
  rw [hp_eq, dotOrth_span_singleton]
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin v)
  have hsurj : LinearMap.range (dotLin v) = ⊤ :=
    LinearMap.range_eq_top.mpr (dotLin_surjective_of_ne_zero hv_ne)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  omega

/-- Number of 1-dimensional subspaces of an `m`-dimensional vector space over `F`
equals `pgD m (card F)`. -/
lemma card_one_dim_subspaces [Fintype F] {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (m : ℕ) (hm : Module.finrank F V = m) :
    Nat.card {p : Submodule F V // Module.finrank F p = 1} = pgD m (Fintype.card F) := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 0 < q - 1 := by omega
  haveI : Fintype {p : Submodule F V // Module.finrank F p = 1} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  -- Count nonzero vectors in `V` in two ways:
  -- LHS: `q^m - 1`, RHS: `(q - 1) * card {p // finrank p = 1}`
  have hVcard : Fintype.card V = q ^ m := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V), hm]
  let nz : Finset V := Finset.univ.erase 0
  have hnz_card : nz.card = q ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hVcard]
  -- Map each nonzero vector `v` to `span F {v}`
  let f : V → Submodule F V := fun v => Submodule.span F {v}
  have hf_mem : ∀ v ∈ nz, Module.finrank F (f v) = 1 := by
    intro v hv
    exact finrank_span_singleton (Finset.mem_erase.mp hv).1
  -- Fiber of each 1-dim subspace `p` has cardinality `q - 1`
  have hfiber : ∀ p : {p : Submodule F V // Module.finrank F p = 1},
      (nz.filter (fun v => f v = p.1)).card = q - 1 := by
    intro p
    have hp_card : Fintype.card p.1 = q := by
      rw [Module.card_eq_pow_finrank (K := F) (V := p.1), p.2, pow_one]
    have heq : nz.filter (fun v => f v = p.1) =
        (Finset.univ : Finset p.1).image Subtype.val \ {0} := by
      ext v
      simp only [Finset.mem_filter, nz, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton, Subtype.exists, exists_and_right,
        exists_eq_right]
      constructor
      · rintro ⟨hv0, hfv⟩
        refine ⟨⟨?_, trivial⟩, hv0⟩
        rw [← hfv]
        exact Submodule.subset_span (Set.mem_singleton v)
      · rintro ⟨⟨hv_mem, _⟩, hv0⟩
        refine ⟨hv0, ?_⟩
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_singleton_le_iff_mem]; exact hv_mem
        · rw [finrank_span_singleton hv0, p.2]
    rw [heq, Finset.card_sdiff, Finset.singleton_inter_of_mem, Finset.card_singleton]
    · rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, hp_card]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨0, p.1.zero_mem, rfl⟩
  -- Partition `nz` by fibers over `{p // finrank p = 1}`
  have hpart : nz.card = ∑ p : {p : Submodule F V // Module.finrank F p = 1},
      (nz.filter (fun v => f v = p.1)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Subtype.exists]
      constructor
      · intro hv
        exact ⟨f v, hf_mem v hv, hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    · intro p _ p' _ hpp'
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter] at hv1 hv2
      exact hpp' (Subtype.ext (hv1.2.symm.trans hv2.2))
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ (q - 1)] at hpart
  rw [hnz_card] at hpart
  have hgeom : (q - 1) * pgD m q = q ^ m - 1 := by
    cases m with
    | zero => simp [pgD]
    | succ k => simpa [pgD, pgN] using mul_sub_one_pgN k q (by omega)
  rw [← hgeom] at hpart
  exact Nat.eq_of_mul_eq_mul_left hq1 hpart.symm

/-- Every hyperplane `π` of `F^{d+1}` has 1-dimensional orthogonal complement `dotOrth π`. -/
lemma finrank_dotOrth_eq_sub {m : ℕ} (W : Submodule F (Fin m → F)) :
    Module.finrank F (dotOrth W) = m - Module.finrank F W := by
  -- Define `Φ : (Fin m → F) →ₗ[F] (W →ₗ[F] F)` by `(Φ v) w = v ⬝ᵥ w.1`.
  let Φ : (Fin m → F) →ₗ[F] (W →ₗ[F] F) :=
    { toFun := fun v =>
        { toFun := fun w => v ⬝ᵥ w.1
          map_add' := fun x y => dotProduct_add v x.1 y.1
          map_smul' := fun c x => by simp [dotProduct_smul] }
      map_add' := fun u v => by ext w; simp [add_dotProduct]
      map_smul' := fun c v => by ext w; simp [smul_dotProduct] }
  have hker : LinearMap.ker Φ = dotOrth W := by
    ext v
    simp only [LinearMap.mem_ker, mem_dotOrth, LinearMap.ext_iff, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Subtype.forall, Φ]
  -- `Φ` is surjective because `v ↦ dotLin v` is an isomorphism `(Fin m → F) ≃ₗ Dual F (Fin m → F)`
  -- and restriction `Dual F (Fin m → F) → Dual F W` is surjective!
  have hsurj : Function.Surjective Φ := by
    intro ψ
    -- Extend `ψ : W →ₗ F` to `ψ' : (Fin m → F) →ₗ F`
    rcases Submodule.exists_isCompl W with ⟨W', hcompl⟩
    let ψ' : (Fin m → F) →ₗ[F] F :=
      ψ.comp (Submodule.projectionOnto W W' hcompl)
    let v : Fin m → F := fun i => ψ' (Pi.single i 1)
    refine ⟨v, ?_⟩
    ext ⟨w, hw⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, v]
    have hw_eq : w = ∑ i : Fin m, w i • Pi.single i (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hψ' : ψ' w = ψ ⟨w, hw⟩ := by
      dsimp [ψ']
      rw [Submodule.projectionOnto_apply_left hcompl ⟨w, hw⟩]
    rw [← hψ']
    conv_rhs => rw [hw_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_fin_fun] at hrn
  have hdual : Module.finrank F (W →ₗ[F] F) = Module.finrank F W :=
    Subspace.dual_finrank_eq
  rw [hdual] at hrn
  omega

lemma dotOrth_dotOrth {m : ℕ} (W : Submodule F (Fin m → F)) :
    dotOrth (dotOrth W) = W := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro w hw v hv
    rw [dotProduct_comm]
    exact hv w hw
  · rw [finrank_dotOrth_eq_sub, finrank_dotOrth_eq_sub]
    have hle : Module.finrank F W ≤ m := by
      simpa using Submodule.finrank_le W
    omega

lemma dotOrth_antitone {m : ℕ} {U V : Submodule F (Fin m → F)} (h : U ≤ V) :
    dotOrth V ≤ dotOrth U :=
  fun _ hv u hu => hv u (h hu)

/-- Duality equivalence between `PGPoint d F` and `PGHyperplane d F`. -/
def pgDuality (d : ℕ) (F : Type*) [Field F] : PGPoint d F ≃ PGHyperplane d F where
  toFun p := ⟨dotOrth p.1, by rw [finrank_dotOrth_eq_sub, p.2]; omega⟩
  invFun π := ⟨dotOrth π.1, by rw [finrank_dotOrth_eq_sub, π.2]; omega⟩
  left_inv p := Subtype.ext (dotOrth_dotOrth p.1)
  right_inv π := Subtype.ext (dotOrth_dotOrth π.1)

lemma pgDuality_le_iff {d : ℕ} (p : PGPoint d F) (π : PGHyperplane d F) :
    p.1 ≤ π.1 ↔ ((pgDuality d F).symm π).1 ≤ (pgDuality d F p).1 := by
  constructor
  · intro h
    exact dotOrth_antitone h
  · intro h
    have := dotOrth_antitone h
    dsimp [pgDuality] at this
    rwa [dotOrth_dotOrth, dotOrth_dotOrth] at this

/-- Number of points in `PG(d, F)` is `pgN d (card F)`. -/
lemma card_PGPoint [Fintype F] (d : ℕ) :
    Nat.card (PGPoint d F) = pgN d (Fintype.card F) := by
  simpa [pgD, pgN] using card_one_dim_subspaces (F := F) (V := Fin (d + 1) → F) (d + 1)
    (Module.finrank_fin_fun F)

/-- Number of hyperplanes in `PG(d, F)` is `pgN d (card F)`. -/
lemma card_PGHyperplane [Fintype F] (d : ℕ) :
    Nat.card (PGHyperplane d F) = pgN d (Fintype.card F) := by
  rw [← Nat.card_congr (pgDuality d F), card_PGPoint]

lemma map_comap_subtype_of_le {V : Type*} [AddCommGroup V] [Module F V]
    {W q : Submodule F V} (h : q ≤ W) :
    (q.comap W.subtype).map W.subtype = q := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨h hx, hx⟩⟩

/-- Number of hyperplanes through a fixed point `p ∈ PG(d, F)` is `pgD d (card F)`. -/
lemma card_hyperplanes_through_point [Fintype F] {d : ℕ} [Fintype (PGHyperplane d F)]
    (p : PGPoint d F) :
    (Finset.univ.filter (fun π : PGHyperplane d F => p.1 ≤ π.1)).card =
      pgD d (Fintype.card F) := by
  classical
  -- Bijection with 1-dim subspaces of `dotOrth p.1` (which has `finrank = d`)
  let W := (pgDuality d F p).1
  have hW : Module.finrank F W = d := (pgDuality d F p).2
  have hcardW := card_one_dim_subspaces (F := F) (V := W) d hW
  have : Fintype {q : Submodule F W // Module.finrank F q = 1} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hcardW
  rw [← hcardW]
  -- Construct explicit equivalence between `{π // p.1 ≤ π.1}` and `{q : Submodule F W // finrank q = 1}`
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨π, hπ⟩ =>
        let q := ((pgDuality d F).symm π).1
        have hqle : q ≤ W := (pgDuality_le_iff p π).mp (Finset.mem_filter.mp hπ).2
        ⟨q.comap W.subtype, by
          rw [← Submodule.finrank_map_subtype_eq W, map_comap_subtype_of_le hqle]
          exact ((pgDuality d F).symm π).2⟩
      invFun := fun q =>
        let q' : PGPoint d F := ⟨q.1.map W.subtype, by
          rw [Submodule.finrank_map_subtype_eq]
          exact q.2⟩
        ⟨pgDuality d F q', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [pgDuality_le_iff, Equiv.symm_apply_apply]
          exact Submodule.map_subtype_le W q.1⟩⟩
      left_inv := fun ⟨π, hπ⟩ => by
        apply Subtype.ext
        dsimp only
        have hqle : ((pgDuality d F).symm π).1 ≤ W :=
          (pgDuality_le_iff p π).mp (Finset.mem_filter.mp hπ).2
        have hmap : (((pgDuality d F).symm π).1.comap W.subtype).map W.subtype =
            ((pgDuality d F).symm π).1 :=
          map_comap_subtype_of_le hqle
        have hpt : (⟨(((pgDuality d F).symm π).1.comap W.subtype).map W.subtype,
            by rw [hmap]; exact ((pgDuality d F).symm π).2⟩ : PGPoint d F) =
            (pgDuality d F).symm π := Subtype.ext hmap
        convert Equiv.apply_symm_apply (pgDuality d F) π using 1
        congr 1
      right_inv := fun q => by
        apply Subtype.ext
        dsimp only
        simp only [Equiv.symm_apply_apply]
        exact Submodule.comap_map_eq_of_injective W.injective_subtype q.1 }

/-- Number of hyperplanes through two distinct points `p₁ ≠ p₂` in `PG(d, F)` is `pgLam d (card F)`. -/
lemma card_hyperplanes_through_two_points [Fintype F] {d : ℕ} (hd : 1 ≤ d) [Fintype (PGHyperplane d F)]
    {p₁ p₂ : PGPoint d F} (hne : p₁ ≠ p₂) :
    (Finset.univ.filter (fun π : PGHyperplane d F => p₁.1 ≤ π.1 ∧ p₂.1 ≤ π.1)).card =
      pgLam d (Fintype.card F) := by
  classical
  let W₁ := (pgDuality d F p₁).1
  let W₂ := (pgDuality d F p₂).1
  let W := W₁ ⊓ W₂
  -- `W₁ ≠ W₂` since `pgDuality` is injective, so `W₁ ⊔ W₂ = ⊤`, hence `finrank W = d - 1`
  have hWne : W₁ ≠ W₂ := fun heq => hne ((pgDuality d F).injective (Subtype.ext heq))
  have hsup : W₁ ⊔ W₂ = ⊤ := by
    have hlt : d < Module.finrank F (W₁ ⊔ W₂ : Submodule F (Fin (d + 1) → F)) := by
      by_contra hle
      push Not at hle
      have h1 : W₁ = W₁ ⊔ W₂ :=
        Submodule.eq_of_le_of_finrank_le le_sup_left (by rw [(pgDuality d F p₁).2]; exact hle)
      have h2 : W₂ = W₁ ⊔ W₂ :=
        Submodule.eq_of_le_of_finrank_le le_sup_right (by rw [(pgDuality d F p₂).2]; exact hle)
      exact hWne (h1.trans h2.symm)
    apply Submodule.eq_top_of_finrank_eq
    have hle' : Module.finrank F (W₁ ⊔ W₂ : Submodule F (Fin (d + 1) → F)) ≤ d + 1 := by
      simpa using Submodule.finrank_le (W₁ ⊔ W₂)
    rw [Module.finrank_fin_fun]
    omega
  have hW : Module.finrank F W = d - 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hsup, finrank_top, Module.finrank_fin_fun, (pgDuality d F p₁).2, (pgDuality d F p₂).2] at h1
    change d + 1 + Module.finrank F W = d + d at h1
    omega
  have hcardW := card_one_dim_subspaces (F := F) (V := W) (d - 1) hW
  have : Fintype {q : Submodule F W // Module.finrank F q = 1} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hcardW
  change _ = pgD (d - 1) (Fintype.card F)
  rw [← hcardW, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨π, hπ⟩ =>
        let q := ((pgDuality d F).symm π).1
        have hmem := (Finset.mem_filter.mp hπ).2
        have hqle : q ≤ W :=
          le_inf ((pgDuality_le_iff p₁ π).mp hmem.1) ((pgDuality_le_iff p₂ π).mp hmem.2)
        ⟨q.comap W.subtype, by
          rw [← Submodule.finrank_map_subtype_eq W, map_comap_subtype_of_le hqle]
          exact ((pgDuality d F).symm π).2⟩
      invFun := fun q =>
        let q' : PGPoint d F := ⟨q.1.map W.subtype, by
          rw [Submodule.finrank_map_subtype_eq]
          exact q.2⟩
        ⟨pgDuality d F q', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hleW : q'.1 ≤ W := Submodule.map_subtype_le W q.1
          exact ⟨(pgDuality_le_iff p₁ (pgDuality d F q')).mpr
              (by rw [Equiv.symm_apply_apply]; exact hleW.trans inf_le_left),
            (pgDuality_le_iff p₂ (pgDuality d F q')).mpr
              (by rw [Equiv.symm_apply_apply]; exact hleW.trans inf_le_right)⟩⟩⟩
      left_inv := fun ⟨π, hπ⟩ => by
        apply Subtype.ext
        dsimp only
        have hmem := (Finset.mem_filter.mp hπ).2
        have hqle : ((pgDuality d F).symm π).1 ≤ W :=
          le_inf ((pgDuality_le_iff p₁ π).mp hmem.1) ((pgDuality_le_iff p₂ π).mp hmem.2)
        have hmap : (((pgDuality d F).symm π).1.comap W.subtype).map W.subtype =
            ((pgDuality d F).symm π).1 :=
          map_comap_subtype_of_le hqle
        have hpt : (⟨(((pgDuality d F).symm π).1.comap W.subtype).map W.subtype,
            by rw [hmap]; exact ((pgDuality d F).symm π).2⟩ : PGPoint d F) =
            (pgDuality d F).symm π := Subtype.ext hmap
        convert Equiv.apply_symm_apply (pgDuality d F) π using 1
        congr 1
      right_inv := fun q => by
        apply Subtype.ext
        dsimp only
        simp only [Equiv.symm_apply_apply]
        exact Submodule.comap_map_eq_of_injective W.injective_subtype q.1 }

/-- First incidence moment over all hyperplanes of `PG(d, F)`:
`∑_{π} |π ∩ A| = D * |A|`. -/
lemma sum_incidences_all [Fintype F] {d : ℕ} [Fintype (PGHyperplane d F)]
    (A : Finset (PGPoint d F)) :
    ∑ π : PGHyperplane d F, (A.filter (fun p => p.1 ≤ π.1)).card =
      pgD d (Fintype.card F) * A.card := by
  classical
  have h1 : ∀ π : PGHyperplane d F,
      (A.filter (fun p => p.1 ≤ π.1)).card = ∑ p ∈ A, if p.1 ≤ π.1 then 1 else 0 :=
    fun π => by rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p ∈ A, ∑ π : PGHyperplane d F, (if p.1 ≤ π.1 then 1 else 0) =
      pgD d (Fintype.card F) := fun p _ => by
    rw [← Finset.card_filter]
    exact card_hyperplanes_through_point p
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Second incidence moment over all hyperplanes of `PG(d, F)`:
`∑_{π} |π ∩ A|^2 = λ * |A|^2 + q^{d - 1} * |A|`. -/
lemma sum_sq_incidences_all [Fintype F] {d : ℕ} (hd : 1 ≤ d) [Fintype (PGHyperplane d F)]
    (A : Finset (PGPoint d F)) :
    ∑ π : PGHyperplane d F, (A.filter (fun p => p.1 ≤ π.1)).card ^ 2 =
      pgLam d (Fintype.card F) * A.card ^ 2 + (Fintype.card F) ^ (d - 1) * A.card := by
  classical
  -- Expand `c_π^2 = ∑_{p₁ ∈ A} ∑_{p₂ ∈ A} 1_{p₁ ≤ π ∧ p₂ ≤ π}`
  have hsq : ∀ π : PGHyperplane d F,
      (A.filter (fun p => p.1 ≤ π.1)).card ^ 2 =
      ∑ p₁ ∈ A, ∑ p₂ ∈ A, if p₁.1 ≤ π.1 ∧ p₂.1 ≤ π.1 then 1 else 0 := by
    intro π
    rw [sq, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    split_ifs <;> simp_all
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hinner : ∀ p₁ ∈ A,
      ∑ π : PGHyperplane d F, ∑ p₂ ∈ A, (if p₁.1 ≤ π.1 ∧ p₂.1 ≤ π.1 then 1 else 0) =
      pgD d (Fintype.card F) + (A.card - 1) * pgLam d (Fintype.card F) := by
    intro p₁ hp₁
    rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase _ _ hp₁]
    have hdiag : ∑ π : PGHyperplane d F, (if p₁.1 ≤ π.1 ∧ p₁.1 ≤ π.1 then 1 else 0) =
        pgD d (Fintype.card F) := by
      simp_rw [and_self, ← Finset.card_filter]
      exact card_hyperplanes_through_point p₁
    have hoff : ∑ p₂ ∈ A.erase p₁, ∑ π : PGHyperplane d F,
        (if p₁.1 ≤ π.1 ∧ p₂.1 ≤ π.1 then 1 else 0) =
        (A.card - 1) * pgLam d (Fintype.card F) := by
      have hterm : ∀ p₂ ∈ A.erase p₁,
          ∑ π : PGHyperplane d F, (if p₁.1 ≤ π.1 ∧ p₂.1 ≤ π.1 then 1 else 0) =
          pgLam d (Fintype.card F) := by
        intro p₂ hp₂
        rw [← Finset.card_filter]
        exact card_hyperplanes_through_two_points hd (Ne.symm (Finset.ne_of_mem_erase hp₂))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hp₁, smul_eq_mul]
    rw [hdiag, hoff]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  cases hAc : A.card with
  | zero => simp
  | succ k =>
    have hD := pgD_eq_pgLam_add_pow hd (Fintype.card F)
    simp only [Nat.add_sub_cancel]
    rw [hD]
    ring

/-- **Lemma 1** (`lem:avoidance`, Point--Hyperplane Avoidance Bound):
If `A ⊆ PG(d, q)` and `B ⊆ PG(d, q)^*` are nonempty with no incidence between `A` and `B`, then
`λ |A| |B| + q^{d - 1} (|A| + |B|) ≤ N q^{d - 1}` and `λ |A| |B| < N q^{d - 1}`. -/
theorem lem1_avoidance [Fintype F] {d : ℕ} (hd : 2 ≤ d) [Fintype (PGHyperplane d F)]
    (A : Finset (PGPoint d F)) (B : Finset (PGHyperplane d F))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (havoid : ∀ p ∈ A, ∀ π ∈ B, ¬ (p.1 ≤ π.1)) :
    let q := Fintype.card F
    pgLam d q * A.card * B.card + q ^ (d - 1) * (A.card + B.card) ≤ pgN d q * q ^ (d - 1) ∧
    pgLam d q * A.card * B.card < pgN d q * q ^ (d - 1) := by
  classical
  let q := Fintype.card F
  let Bbar : Finset (PGHyperplane d F) := Finset.univ \ B
  have hNcard : (Finset.univ : Finset (PGHyperplane d F)).card = pgN d q := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_PGHyperplane]
  have hBbar_card : Bbar.card = pgN d q - B.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, hNcard]
  have hB_le_N : B.card ≤ pgN d q := by
    rw [← hNcard]; exact Finset.card_le_univ B
  let c : PGHyperplane d F → ℕ := fun π => (A.filter (fun p => p.1 ≤ π.1)).card
  have hc_zero : ∀ π ∈ B, c π = 0 := by
    intro π hπ
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    exact havoid p hp π hπ
  have hsum1 : ∑ π ∈ Bbar, c π = pgD d q * A.card := by
    have hsplit := Finset.sum_sdiff (f := c) (Finset.subset_univ B)
    have hB0 : ∑ π ∈ B, c π = 0 := Finset.sum_eq_zero hc_zero
    rw [hB0, add_zero] at hsplit
    rw [hsplit]
    exact sum_incidences_all A
  have hsum2 : ∑ π ∈ Bbar, c π ^ 2 = pgLam d q * A.card ^ 2 + q ^ (d - 1) * A.card := by
    have hsplit := Finset.sum_sdiff (f := fun π => c π ^ 2) (Finset.subset_univ B)
    have hB0 : ∑ π ∈ B, c π ^ 2 = 0 := Finset.sum_eq_zero fun π hπ => by simp [hc_zero π hπ]
    rw [hB0, add_zero] at hsplit
    rw [hsplit]
    exact sum_sq_incidences_all (by omega) A
  -- Cauchy--Schwarz on `Bbar`: `(∑_{π ∈ Bbar} c_π)^2 ≤ |Bbar| * ∑_{π ∈ Bbar} c_π^2`
  have hcs : (∑ π ∈ Bbar, (c π : ℤ)) ^ 2 ≤ (Bbar.card : ℤ) * ∑ π ∈ Bbar, (c π : ℤ) ^ 2 := by
    have hnn : 0 ≤ ∑ x ∈ Bbar, ∑ y ∈ Bbar, ((c x : ℤ) - (c y : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ x ∈ Bbar, ∑ y ∈ Bbar, ((c x : ℤ) - (c y : ℤ)) ^ 2 =
        2 * ((Bbar.card : ℤ) * ∑ x ∈ Bbar, (c x : ℤ) ^ 2 - (∑ x ∈ Bbar, (c x : ℤ)) ^ 2) := by
      have h1 : ∀ x ∈ Bbar, ∑ y ∈ Bbar, ((c x : ℤ) - (c y : ℤ)) ^ 2 =
          (Bbar.card : ℤ) * (c x : ℤ) ^ 2 - 2 * (c x : ℤ) * (∑ y ∈ Bbar, (c y : ℤ)) +
            ∑ y ∈ Bbar, (c y : ℤ) ^ 2 := by
        intro x _
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
      have h2 : ∑ x ∈ Bbar, 2 * (c x : ℤ) * (∑ y ∈ Bbar, (c y : ℤ)) =
          2 * (∑ x ∈ Bbar, (c x : ℤ)) ^ 2 := by
        calc ∑ x ∈ Bbar, 2 * (c x : ℤ) * (∑ y ∈ Bbar, (c y : ℤ))
            = (∑ x ∈ Bbar, 2 * (c x : ℤ)) * (∑ y ∈ Bbar, (c y : ℤ)) := (Finset.sum_mul ..).symm
          _ = (2 * ∑ x ∈ Bbar, (c x : ℤ)) * (∑ y ∈ Bbar, (c y : ℤ)) := by rw [← Finset.mul_sum]
          _ = 2 * (∑ x ∈ Bbar, (c x : ℤ)) ^ 2 := by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, h2]
      ring
    linarith
  have hsum1Z : ∑ π ∈ Bbar, (c π : ℤ) = (pgD d q : ℤ) * A.card := by exact_mod_cast hsum1
  have hsum2Z : ∑ π ∈ Bbar, (c π : ℤ) ^ 2 =
      (pgLam d q : ℤ) * (A.card : ℤ) ^ 2 + (q : ℤ) ^ (d - 1) * A.card := by
    exact_mod_cast hsum2
  have hBbarZ : (Bbar.card : ℤ) = (pgN d q : ℤ) - B.card := by
    rw [hBbar_card]; exact Nat.cast_sub hB_le_N
  rw [hsum1Z, hsum2Z, hBbarZ] at hcs
  have hDsq : (pgD d q : ℤ) ^ 2 = (pgN d q : ℤ) * pgLam d q + (q : ℤ) ^ (d - 1) := by
    exact_mod_cast pgD_sq_eq (by omega) q
  have hApos : (0 : ℤ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hmainZ : (pgLam d q : ℤ) * A.card * B.card + (q : ℤ) ^ (d - 1) * (A.card + B.card) ≤
      (pgN d q : ℤ) * (q : ℤ) ^ (d - 1) := by
    have hmul : (A.card : ℤ) * ((pgLam d q : ℤ) * A.card * B.card +
        (q : ℤ) ^ (d - 1) * (A.card + B.card)) ≤
        (A.card : ℤ) * ((pgN d q : ℤ) * (q : ℤ) ^ (d - 1)) := by
      nlinarith [hDsq, hcs]
    exact le_of_mul_le_mul_left hmul hApos
  have hmain : pgLam d q * A.card * B.card + q ^ (d - 1) * (A.card + B.card) ≤
      pgN d q * q ^ (d - 1) := by exact_mod_cast hmainZ
  refine ⟨hmain, ?_⟩
  have hqpos : 0 < q ^ (d - 1) := pow_pos Fintype.card_pos _
  have hABpos : 0 < A.card + B.card := Nat.add_pos_left hA.card_pos _
  have hterm : 0 < q ^ (d - 1) * (A.card + B.card) := Nat.mul_pos hqpos hABpos
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hterm) hmain

/-- Real-division form of Lemma 1 (Eq. (7)): `N / |B| > λ |A| / q^{d - 1}`. -/
lemma lem1_avoidance_div [Fintype F] {d : ℕ} (hd : 2 ≤ d) [Fintype (PGHyperplane d F)]
    (A : Finset (PGPoint d F)) (B : Finset (PGHyperplane d F))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (havoid : ∀ p ∈ A, ∀ π ∈ B, ¬ (p.1 ≤ π.1)) :
    let q := Fintype.card F
    (pgN d q : ℝ) / (B.card : ℝ) > (pgLam d q : ℝ) * (A.card : ℝ) / ((q : ℝ) ^ (d - 1)) := by
  have hlt := (lem1_avoidance hd A B hA hB havoid).2
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (d - 1) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  rw [gt_iff_lt, div_lt_div_iff₀ hqpos hBpos]
  have hltR : (pgLam d (Fintype.card F) : ℝ) * (A.card : ℝ) * (B.card : ℝ) <
      (pgN d (Fintype.card F) : ℝ) * ((Fintype.card F : ℝ) ^ (d - 1)) := by
    exact_mod_cast hlt
  linarith

end PGModel

end InfoTheory.PaperProofs.MrLrcFieldSizeBounds
