import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Appendix A: Deficiency-1 and Deficiency-2 Partial Spread Completion

Formalizes Lemma 5 (`lem:def1`) and Lemma 6 (`lem:def2`) of
`paper/quantum-mds-length-geometry-bounds/main.tex`:
- **Lemma 5(a) (`deficiency1_completion_unique`)**: Every partial `(2m₀ - 1)`-spread of
  deficiency 1 in a `4m₀`-dimensional vector space over a finite field `F` completes uniquely
  to a full `(2m₀ - 1)`-spread.
- **Lemma 5(b) (`d5_unique_tangent`)**: For `Q + 2` subspaces of dimension `2m₀` in `F^{8m₀}`
  with every 4 direct, each pair `{a, b}` lies in a unique symmetric `6m₀`-dimensional tangent
  space `Π_{a,b} = Π_{b,a}` disjoint from all `W_k` (`k ∉ {a, b}`).
- **Lemma 6(a) (`deficiency2_completion_unique`)**: For `Q = |F|^{2m₀} ≥ 4`, every partial
  `(2m₀ - 1)`-spread of deficiency 2 in `F^{4m₀}` completes uniquely (as an unordered pair)
  to a full spread.
- **Lemma 6(b) (`d6_unique_tangent_pair`)**: For `Q + 2` subspaces of dimension `2m₀` in `F^{10m₀}`
  with every 5 direct, each triple `{a, b, c}` lies in an exact unordered pair of
  `8m₀`-dimensional tangent spaces disjoint from all `W_k` (`k ∉ {a, b, c}`).
-/

namespace InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds

open scoped BigOperators Classical

section FiniteVectorSpaceHelpers

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Cardinality of a finite-dimensional subspace over a finite field `F`. -/
lemma card_submodule_eq_pow_finrank [Fintype F] [Fintype V] (W : Submodule F V) :
    Fintype.card W = (Fintype.card F) ^ Module.finrank F W :=
  Module.card_eq_pow_finrank (K := F) (V := W)

/-- Cardinality of the Finset of elements of a subspace `W`. -/
lemma card_filter_mem_submodule [Fintype F] [Fintype V] (W : Submodule F V) :
    (Finset.univ.filter (· ∈ W)).card = (Fintype.card F) ^ Module.finrank F W := by
  rw [← Fintype.card_subtype]
  exact card_submodule_eq_pow_finrank W

/-- Two complementary subspaces of half the ambient dimension satisfy `W₁ ⊔ W₂ = ⊤` when disjoint. -/
lemma sup_eq_top_of_disjoint_finrank [FiniteDimensional F V] {W₁ W₂ : Submodule F V} {d : ℕ}
    (hV : Module.finrank F V = 2 * d)
    (h1 : Module.finrank F W₁ = d) (h2 : Module.finrank F W₂ = d)
    (hdisj : W₁ ⊓ W₂ = ⊥) : W₁ ⊔ W₂ = ⊤ := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  rw [h1, h2, hdisj, finrank_bot, add_zero] at hsum
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- For `W₁ ⊕ W₂ = V` and any `u ∈ V`, there is a unique `w ∈ W₂` with `w - u ∈ W₁`. -/
lemma existsUnique_coset_inter {W₁ W₂ : Submodule F V}
    (hdisj : W₁ ⊓ W₂ = ⊥) (htop : W₁ ⊔ W₂ = ⊤) (u : V) :
    ∃! w : V, w ∈ W₂ ∧ w - u ∈ W₁ := by
  have hu : u ∈ W₁ ⊔ W₂ := by rw [htop]; trivial
  rcases Submodule.mem_sup.mp hu with ⟨x, hx, y, hy, hxy⟩
  refine ⟨y, ⟨hy, ?_⟩, ?_⟩
  · have : y - u = -x := by rw [← hxy]; abel
    rw [this]; exact W₁.neg_mem hx
  · rintro w ⟨hw₂, hwu⟩
    have hdiff : w - y ∈ W₁ ⊓ W₂ := by
      refine ⟨?_, W₂.sub_mem hw₂ hy⟩
      have : w - y = (w - u) + x := by rw [← hxy]; abel
      rw [this]; exact W₁.add_mem hwu hx
    rw [hdisj, Submodule.mem_bot] at hdiff
    exact sub_eq_zero.mp hdiff

/-- For `W₁ ⊕ W₂ = V` and any `c ∈ V`, there is a unique `x ∈ W₁` with `c - x ∈ W₂`. -/
lemma existsUnique_sum_decomp {W₁ W₂ : Submodule F V}
    (hdisj : W₁ ⊓ W₂ = ⊥) (htop : W₁ ⊔ W₂ = ⊤) (c : V) :
    ∃! x : V, x ∈ W₁ ∧ c - x ∈ W₂ := by
  have hc : c ∈ W₁ ⊔ W₂ := by rw [htop]; trivial
  rcases Submodule.mem_sup.mp hc with ⟨x, hx, y, hy, hxy⟩
  refine ⟨x, ⟨hx, ?_⟩, ?_⟩
  · have : c - x = y := by rw [← hxy]; abel
    rw [this]; exact hy
  · rintro x' ⟨hx', hcx'⟩
    have hdiff : x' - x ∈ W₁ ⊓ W₂ := by
      refine ⟨W₁.sub_mem hx' hx, ?_⟩
      have : x' - x = y - (c - x') := by rw [← hxy]; abel
      rw [this]; exact W₂.sub_mem hy hcx'
    rw [hdisj, Submodule.mem_bot] at hdiff
    exact sub_eq_zero.mp hdiff

/-- Cardinality of the union of nonzero vectors of pairwise disjoint subspaces of equal dimension `d`. -/
lemma card_biUnion_subspaces [Fintype F] [Fintype V] {ι : Type*} [Fintype ι]
    (W : ι → Submodule F V) (d : ℕ)
    (hdim : ∀ i, Module.finrank F (W i) = d)
    (hdisj : ∀ i j, i ≠ j → W i ⊓ W j = ⊥) :
    (Finset.univ.biUnion (fun i => Finset.univ.filter (fun v : V => v ∈ W i ∧ v ≠ 0))).card =
      Fintype.card ι * ((Fintype.card F) ^ d - 1) := by
  rw [Finset.card_biUnion]
  · have hcard : ∀ i : ι,
        (Finset.univ.filter (fun v : V => v ∈ W i ∧ v ≠ 0)).card = (Fintype.card F) ^ d - 1 := by
      intro i
      have h1 : Finset.univ.filter (fun v : V => v ∈ W i ∧ v ≠ 0) =
          (Finset.univ.filter (· ∈ W i)).erase 0 := by
        ext v; simp [and_comm]
      rw [h1, Finset.card_erase_of_mem (by simp [(W i).zero_mem]), card_filter_mem_submodule, hdim]
    rw [Finset.sum_congr rfl (fun i _ => hcard i), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    have hmem : v ∈ W i ⊓ W j := ⟨hvi.1, hvj.1⟩
    rw [hdisj i j hij, Submodule.mem_bot] at hmem
    exact hvi.2 hmem

/-- Dimension of a subspace lifted from `V ⧸ S` along `S.mkQ`. -/
lemma finrank_comap_mkQ [FiniteDimensional F V] (S : Submodule F V) (Rbar : Submodule F (V ⧸ S)) :
    Module.finrank F (Rbar.comap S.mkQ) = Module.finrank F Rbar + Module.finrank F S := by
  let P := Rbar.comap S.mkQ
  have hS_le : S ≤ P := fun x hx => by
    show S.mkQ x ∈ Rbar
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx]
    exact Rbar.zero_mem
  have h1 := LinearMap.finrank_range_add_finrank_ker (S.mkQ.domRestrict P)
  have hrange : LinearMap.range (S.mkQ.domRestrict P) = Rbar := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hx
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective S x
      exact ⟨v, hx, rfl⟩
  let e : LinearMap.ker (S.mkQ.domRestrict P) ≃ₗ[F] S :=
    { toFun := fun x => ⟨x.1.1, (Submodule.Quotient.mk_eq_zero S).mp x.2⟩
      invFun := fun x => ⟨⟨x.1, hS_le x.2⟩, (Submodule.Quotient.mk_eq_zero S).mpr x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hrange, e.finrank_eq] at h1
  exact h1.symm

/-- Dimension of the image of `P ≥ S` under `S.mkQ`. -/
lemma finrank_map_mkQ_of_le [FiniteDimensional F V] {S P : Submodule F V} (hS_le : S ≤ P) :
    Module.finrank F (P.map S.mkQ) + Module.finrank F S = Module.finrank F P := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (S.mkQ.domRestrict P)
  have hrange : LinearMap.range (S.mkQ.domRestrict P) = P.map S.mkQ := by
    ext x; simp [Submodule.mem_map]
  let e : LinearMap.ker (S.mkQ.domRestrict P) ≃ₗ[F] S :=
    { toFun := fun x => ⟨x.1.1, (Submodule.Quotient.mk_eq_zero S).mp x.2⟩
      invFun := fun x => ⟨⟨x.1, hS_le x.2⟩, (Submodule.Quotient.mk_eq_zero S).mpr x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hrange, e.finrank_eq] at h1
  exact h1

/-- Preimage of image under `S.mkQ` for a subspace `P ≥ S`. -/
lemma comap_map_mkQ_of_le {S P : Submodule F V} (hS_le : S ≤ P) :
    (P.map S.mkQ).comap S.mkQ = P := by
  ext v
  simp only [Submodule.mem_comap, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, hqw⟩
    have hsub : v - w ∈ S := by
      rw [← Submodule.Quotient.mk_eq_zero S]
      change S.mkQ (v - w) = 0
      rw [map_sub, hqw, sub_self]
    have : v = w + (v - w) := by abel
    rw [this]; exact P.add_mem hw (hS_le hsub)
  · intro hv; exact ⟨v, hv, rfl⟩

/-- Image of preimage under `S.mkQ` is the identity. -/
lemma map_comap_mkQ (S : Submodule F V) (Rbar : Submodule F (V ⧸ S)) :
    (Rbar.comap S.mkQ).map S.mkQ = Rbar :=
  Submodule.map_comap_eq_self
    (by rw [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective S)]; exact le_top)

/-- `S ≤ Rbar.comap S.mkQ` for any subspace `Rbar` of `V ⧸ S`. -/
lemma le_comap_mkQ (S : Submodule F V) (Rbar : Submodule F (V ⧸ S)) :
    S ≤ Rbar.comap S.mkQ := by
  intro x hx
  show S.mkQ x ∈ Rbar
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx]
  exact Rbar.zero_mem

/-- Dimension of the image of `W` under `S.mkQ` when `S ⊓ W = ⊥`. -/
lemma finrank_map_mkQ_of_disjoint [FiniteDimensional F V] {S W : Submodule F V}
    (hdisj : S ⊓ W = ⊥) : Module.finrank F (W.map S.mkQ) = Module.finrank F W := by
  have hker : LinearMap.ker (S.mkQ.domRestrict W) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hkv
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hkv
    have : v ∈ S ⊓ W := ⟨hkv, hv⟩
    rw [hdisj, Submodule.mem_bot] at this
    exact Subtype.ext this
  have h1 := LinearMap.finrank_range_add_finrank_ker (S.mkQ.domRestrict W)
  have hrange : LinearMap.range (S.mkQ.domRestrict W) = W.map S.mkQ := by
    ext x; simp [Submodule.mem_map]
  rw [hrange, hker, finrank_bot, add_zero] at h1
  exact h1

end FiniteVectorSpaceHelpers

/-! ### Lemma 5 (`lem:def1`): Deficiency-1 Partial Spread Completion -/

section Lemma5

variable {F : Type*} [Field F] [Fintype F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

/-- **Lemma 5(a) (`lem:def1`)**: Every partial `(d - 1)`-spread `{W_1, ..., W_Q}` of deficiency 1
in a `2d`-dimensional `F`-vector space `V` (where `Q = |F|^d`) completes uniquely to a full
`(d - 1)`-spread. Setting `d = 2m₀` gives the exact statement of Lemma 5(a). -/
theorem deficiency1_completion_unique
    {d : ℕ} (hV : Module.finrank F V = 2 * d)
    {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = (Fintype.card F) ^ d)
    (W : ι → Submodule F V)
    (hdim : ∀ i, Module.finrank F (W i) = d)
    (hdisj : ∀ i j, i ≠ j → W i ⊓ W j = ⊥) :
    ∃! R : Submodule F V, Module.finrank F R = d ∧ ∀ i, R ⊓ W i = ⊥ := by
  set Q := (Fintype.card F) ^ d with hQ_def
  have hF_ge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hQ_pos : 1 ≤ Q := Nat.one_le_pow d _ (by omega)
  have hcardV : Fintype.card V = Q * Q := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V), hV, two_mul, pow_add]
  let covered : Finset V :=
    Finset.univ.biUnion (fun i => Finset.univ.filter (fun v : V => v ∈ W i))
  let U : Finset V := Finset.univ \ covered
  have hU_mem : ∀ v : V, v ∈ U ↔ ∀ i, v ∉ W i := by
    intro v; simp [U, covered]
  have hcov_card : covered.card = 1 + Q * (Q - 1) := by
    have hsplit : covered = insert (0 : V)
        (Finset.univ.biUnion (fun i => Finset.univ.filter (fun v : V => v ∈ W i ∧ v ≠ 0))) := by
      ext v
      simp only [covered, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
        Finset.mem_insert]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hv : v = 0
        · exact Or.inl hv
        · exact Or.inr ⟨i, hi, hv⟩
      · rintro (rfl | ⟨i, hi, _⟩)
        · have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
          exact ⟨Classical.arbitrary ι, (W _).zero_mem⟩
        · exact ⟨i, hi⟩
    rw [hsplit, Finset.card_insert_of_notMem]
    · rw [card_biUnion_subspaces W d hdim hdisj, hι]; ring
    · simp
  have hU_card : U.card = Q - 1 := by
    have hsub : covered ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcardV, hcov_card]
    have : Q * Q = Q * (Q - 1) + Q := by
      cases Q with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    omega
  have hU_sub : ∀ u ∈ U, ∀ v ∈ U, u - v ∈ insert (0 : V) U := by
    intro u hu v hv
    by_cases huv : u = v
    · simp [huv]
    · rw [Finset.mem_insert]
      right
      rw [hU_mem]
      intro i hi
      let coset : Finset V := Finset.univ.filter (fun w : V => w - u ∈ W i)
      have hcoset_card : coset.card = Q := by
        have hbij : coset = (Finset.univ.filter (· ∈ W i)).image (· + u) := by
          ext w
          simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hw; exact ⟨w - u, hw, sub_add_cancel w u⟩
          · rintro ⟨x, hx, rfl⟩; simpa using hx
        rw [hbij, Finset.card_image_of_injective _ (add_left_injective u),
          card_filter_mem_submodule, hdim]
      have hex : ∀ j : ι, j ≠ i → ∃ w : V, w ∈ coset ∧ w ∈ W j ∧ w ≠ 0 := by
        intro j hji
        have htop := sup_eq_top_of_disjoint_finrank hV (hdim i) (hdim j) (hdisj i j hji.symm)
        obtain ⟨w, ⟨hwj, hwu⟩, _⟩ := existsUnique_coset_inter (hdisj i j hji.symm) htop u
        refine ⟨w, by simp [coset, hwu], hwj, ?_⟩
        intro hw0
        subst hw0
        have : -u ∈ W i := by simpa using hwu
        exact (hU_mem u).mp hu i (by simpa using (W i).neg_mem this)
      choose f hf_coset hf_mem hf_ne using hex
      let others : Finset ι := Finset.univ.erase i
      let hit : Finset V := others.attach.image (fun j => f j.1 (Finset.ne_of_mem_erase j.2))
      have hhit_sub : hit ⊆ coset := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
        exact hf_coset j.1 (Finset.ne_of_mem_erase j.2)
      have hhit_card : hit.card = Q - 1 := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, hι]
        · intro j₁ j₂ hjeq
          dsimp only at hjeq
          ext
          by_contra hne
          have hm1 := hf_mem j₁.1 (Finset.ne_of_mem_erase j₁.2)
          have hm2 := hf_mem j₂.1 (Finset.ne_of_mem_erase j₂.2)
          rw [hjeq] at hm1
          have hbot : f j₂.1 (Finset.ne_of_mem_erase j₂.2) ∈ W j₁.1 ⊓ W j₂.1 := ⟨hm1, hm2⟩
          rw [hdisj j₁.1 j₂.1 hne, Submodule.mem_bot] at hbot
          exact hf_ne j₂.1 (Finset.ne_of_mem_erase j₂.2) hbot
      have hu_in : u ∈ coset \ hit := by
        rw [Finset.mem_sdiff]
        refine ⟨by simp [coset, (W i).zero_mem], ?_⟩
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        exact (hU_mem u).mp hu j.1 (hj ▸ hf_mem j.1 (Finset.ne_of_mem_erase j.2))
      have hv_in : v ∈ coset \ hit := by
        rw [Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and]
          have : v - u = -(u - v) := by abel
          rw [this]; exact (W i).neg_mem hi
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
          exact (hU_mem v).mp hv j.1 (hj ▸ hf_mem j.1 (Finset.ne_of_mem_erase j.2))
      have hdiff_card : (coset \ hit).card = 1 := by
        rw [Finset.card_sdiff_of_subset hhit_sub, hcoset_card, hhit_card]; omega
      have hpair : ({u, v} : Finset V) ⊆ coset \ hit := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2 : 2 ≤ (coset \ hit).card := by
        calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
          _ ≤ (coset \ hit).card := Finset.card_le_card hpair
      omega
  have hU_smul : ∀ (a : F), ∀ u ∈ insert (0 : V) U, a • u ∈ insert (0 : V) U := by
    intro a u hu
    by_cases ha : a = 0
    · simp [ha]
    · simp only [Finset.mem_insert] at hu ⊢
      rcases hu with rfl | huU
      · simp
      · right
        rw [hU_mem]
        intro i hi
        have : u ∈ W i := by
          have := (W i).smul_mem a⁻¹ hi
          simpa [smul_smul, inv_mul_cancel₀ ha] using this
        exact (hU_mem u).mp huU i this
  have hU_add : ∀ u ∈ insert (0 : V) U, ∀ v ∈ insert (0 : V) U, u + v ∈ insert (0 : V) U := by
    intro u hu v hv
    have hneg : -v ∈ insert (0 : V) U := by
      have := hU_smul (-1 : F) v hv
      simpa using this
    simp only [Finset.mem_insert] at hu hneg
    rcases hu with rfl | huU
    · simpa using hv
    · rcases hneg with hv0 | hnvU
      · have : v = 0 := neg_eq_zero.mp hv0
        simp [this, huU]
      · have := hU_sub u huU (-v) hnvU
        simpa [sub_neg_eq_add] using this
  let R₀ : Submodule F V :=
    { carrier := {v : V | v ∈ insert (0 : V) U}
      zero_mem' := Finset.mem_insert_self 0 U
      add_mem' := fun {x y} hx hy => hU_add x hx y hy
      smul_mem' := fun c {x} hx => hU_smul c x hx }
  have hR₀_card : (Finset.univ.filter (· ∈ R₀)).card = Q := by
    have h0_not : (0 : V) ∉ U := by
      rw [hU_mem]
      push Not
      have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      exact ⟨Classical.arbitrary ι, (W _).zero_mem⟩
    have hfilt : Finset.univ.filter (· ∈ R₀) = insert (0 : V) U := by
      ext v; simp [R₀]
    rw [hfilt, Finset.card_insert_of_notMem h0_not, hU_card]
    omega
  have hR₀_dim : Module.finrank F R₀ = d := by
    have hpow := card_filter_mem_submodule R₀
    rw [hR₀_card, hQ_def] at hpow
    exact Nat.pow_right_injective (by omega : 1 < Fintype.card F) hpow.symm
  have hR₀_disj : ∀ i, R₀ ⊓ W i = ⊥ := by
    intro i
    rw [eq_bot_iff]
    intro v ⟨hvR, hvW⟩
    simp only [Submodule.mem_bot]
    change v ∈ insert (0 : V) U at hvR
    rw [Finset.mem_insert] at hvR
    rcases hvR with rfl | hvU
    · rfl
    · exact absurd hvW ((hU_mem v).mp hvU i)
  refine ⟨R₀, ⟨hR₀_dim, hR₀_disj⟩, ?_⟩
  rintro R ⟨hR_dim, hR_disj⟩
  have hle : R ≤ R₀ := by
    intro v hv
    by_cases hv0 : v = 0
    · rw [hv0]; exact R₀.zero_mem
    · change v ∈ insert (0 : V) U
      rw [Finset.mem_insert]
      right
      rw [hU_mem]
      intro i hi
      have hbot : v ∈ R ⊓ W i := ⟨hv, hi⟩
      rw [hR_disj i, Submodule.mem_bot] at hbot
      exact hv0 hbot
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hR_dim, hR₀_dim])

/-- **Lemma 5(b) (`lem:def1`)**: For `Q + 2` subspaces of dimension `d` in a `4d`-dimensional
`F`-vector space `V` with every 4 direct, each pair of distinct indices `{a, b}` lies in a
unique `3d`-dimensional tangent space `P = Π_{a,b} = Π_{b,a}` containing `W_a ⊔ W_b` and disjoint
from every `W_k` (`k ∉ {a, b}`). Setting `d = 2m₀` yields Lemma 5(b). -/
theorem d5_unique_tangent
    {d : ℕ} (hV : Module.finrank F V = 4 * d)
    {n : ℕ} (hn : n = (Fintype.card F) ^ d + 2)
    (W : Fin n → Submodule F V)
    (hdim : ∀ i, Module.finrank F (W i) = d)
    (h4direct : ∀ a b c e : Fin n, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
      (W a ⊔ W b) ⊓ (W c ⊔ W e) = ⊥)
    (h3direct : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      (W a ⊔ W b) ⊓ W c = ⊥)
    (h2direct : ∀ a b : Fin n, a ≠ b → W a ⊓ W b = ⊥)
    {a b : Fin n} (hab : a ≠ b) :
    ∃! P : Submodule F V,
      W a ⊔ W b ≤ P ∧ Module.finrank F P = 3 * d ∧
      ∀ k : Fin n, k ≠ a → k ≠ b → P ⊓ W k = ⊥ := by
  set S := W a ⊔ W b
  have hS_dim : Module.finrank F S = 2 * d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (W a) (W b)
    rw [hdim a, hdim b, h2direct a b hab, finrank_bot, add_zero] at h
    show Module.finrank F ↥(W a ⊔ W b) = 2 * d; omega
  have hQ_dim : Module.finrank F (V ⧸ S) = 2 * d := by
    have h := Submodule.finrank_quotient_add_finrank S
    rw [hS_dim, hV] at h; omega
  let ι := {k : Fin n // k ≠ a ∧ k ≠ b}
  have hι_card : Fintype.card ι = (Fintype.card F) ^ d := by
    have h1 : Fintype.card ι = (Finset.univ.filter (fun k : Fin n => k ≠ a ∧ k ≠ b)).card :=
      Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun k : Fin n => k ≠ a ∧ k ≠ b) =
        (Finset.univ.erase a).erase b := by
      ext k; simp [and_comm]
    rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, hn]
    omega
  let Wbar : ι → Submodule F (V ⧸ S) := fun k => (W k.1).map S.mkQ
  have hWbar_dim : ∀ k : ι, Module.finrank F (Wbar k) = d := fun k => by
    rw [finrank_map_mkQ_of_disjoint (h3direct a b k.1 hab k.2.1.symm k.2.2.symm), hdim k.1]
  have hWbar_disj : ∀ k₁ k₂ : ι, k₁ ≠ k₂ → Wbar k₁ ⊓ Wbar k₂ = ⊥ := by
    intro k₁ k₂ hne
    have hne' : k₁.1 ≠ k₂.1 := fun h => hne (Subtype.ext h)
    rw [eq_bot_iff]
    intro x ⟨hx₁, hx₂⟩
    rcases Submodule.mem_map.mp hx₁ with ⟨v₁, hv₁, rfl⟩
    rcases Submodule.mem_map.mp hx₂ with ⟨v₂, hv₂, hv₂eq⟩
    have hsub : v₁ - v₂ ∈ S := by
      rw [← Submodule.Quotient.mk_eq_zero S]
      change S.mkQ (v₁ - v₂) = 0
      rw [map_sub, hv₂eq, sub_self]
    have hmem : v₁ - v₂ ∈ S ⊓ (W k₁.1 ⊔ W k₂.1) :=
      ⟨hsub, Submodule.sub_mem _ (Submodule.mem_sup_left hv₁) (Submodule.mem_sup_right hv₂)⟩
    rw [h4direct a b k₁.1 k₂.1 hab k₁.2.1.symm k₂.2.1.symm k₁.2.2.symm k₂.2.2.symm hne',
      Submodule.mem_bot] at hmem
    have hv12 : v₁ = v₂ := sub_eq_zero.mp hmem
    have hv_bot : v₁ ∈ W k₁.1 ⊓ W k₂.1 := ⟨hv₁, hv12 ▸ hv₂⟩
    rw [h2direct k₁.1 k₂.1 hne', Submodule.mem_bot] at hv_bot
    simp [hv_bot]
  obtain ⟨Rbar, ⟨hRbar_dim, hRbar_disj⟩, hRbar_uniq⟩ :=
    deficiency1_completion_unique hQ_dim hι_card Wbar hWbar_dim hWbar_disj
  refine ⟨Rbar.comap S.mkQ, ⟨le_comap_mkQ S Rbar, ?_, ?_⟩, ?_⟩
  · rw [finrank_comap_mkQ S Rbar, hRbar_dim, hS_dim]; omega
  · intro k hka hkb
    rw [eq_bot_iff]
    intro v ⟨hvR, hvW⟩
    have hqv : S.mkQ v ∈ Rbar ⊓ Wbar ⟨k, hka, hkb⟩ := ⟨hvR, Submodule.mem_map_of_mem hvW⟩
    rw [hRbar_disj ⟨k, hka, hkb⟩, Submodule.mem_bot] at hqv
    have hvS : v ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hqv
    have hbot : v ∈ S ⊓ W k := ⟨hvS, hvW⟩
    rw [h3direct a b k hab hka.symm hkb.symm, Submodule.mem_bot] at hbot
    exact hbot
  · rintro P ⟨hS_le, hP_dim, hP_disj⟩
    have hPbar_dim : Module.finrank F (P.map S.mkQ) = d := by
      have h1 := finrank_map_mkQ_of_le hS_le
      rw [hS_dim, hP_dim] at h1; omega
    have hPbar_disj : ∀ k : ι, P.map S.mkQ ⊓ Wbar k = ⊥ := by
      intro k
      rw [eq_bot_iff]
      intro x ⟨hx₁, hx₂⟩
      rcases Submodule.mem_map.mp hx₁ with ⟨v₁, hv₁, rfl⟩
      rcases Submodule.mem_map.mp hx₂ with ⟨v₂, hv₂, hv₂eq⟩
      have hsub : v₁ - v₂ ∈ S := by
        rw [← Submodule.Quotient.mk_eq_zero S]
        change S.mkQ (v₁ - v₂) = 0
        rw [map_sub, hv₂eq, sub_self]
      have hv₂P : v₂ ∈ P := by
        have : v₂ = v₁ - (v₁ - v₂) := by abel
        rw [this]; exact P.sub_mem hv₁ (hS_le hsub)
      have hv₂bot : v₂ ∈ P ⊓ W k.1 := ⟨hv₂P, hv₂⟩
      rw [hP_disj k.1 k.2.1 k.2.2, Submodule.mem_bot] at hv₂bot
      simp [← hv₂eq, hv₂bot]
    have hbar_eq : P.map S.mkQ = Rbar := hRbar_uniq (P.map S.mkQ) ⟨hPbar_dim, hPbar_disj⟩
    rw [← hbar_eq, comap_map_mkQ_of_le hS_le]

end Lemma5

/-! ### Lemma 6 (`lem:def2`): Deficiency-2 Partial Spread Completion -/

section Lemma6

variable {F : Type*} [Field F] [Fintype F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

/-- **Lemma 6(a) (`lem:def2`)**: For `Q = |F|^d ≥ 4`, every partial `(d - 1)`-spread
`{W_1, ..., W_{Q - 1}}` of deficiency 2 in a `2d`-dimensional `F`-vector space `V` completes
uniquely (as an unordered pair `{A, B}`) to a full spread. Setting `d = 2m₀` yields Lemma 6(a). -/
theorem deficiency2_completion_unique
    {d : ℕ} (hV : Module.finrank F V = 2 * d)
    (hQ4 : 4 ≤ (Fintype.card F) ^ d)
    {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = (Fintype.card F) ^ d - 1)
    (W : ι → Submodule F V)
    (hdim : ∀ i, Module.finrank F (W i) = d)
    (hdisj : ∀ i j, i ≠ j → W i ⊓ W j = ⊥) :
    ∃ A B : Submodule F V,
      Module.finrank F A = d ∧ Module.finrank F B = d ∧
      A ⊓ B = ⊥ ∧ (∀ i, A ⊓ W i = ⊥) ∧ (∀ i, B ⊓ W i = ⊥) ∧
      ∀ C : Submodule F V, Module.finrank F C = d → (∀ i, C ⊓ W i = ⊥) →
        C = A ∨ C = B := by
  set Q := (Fintype.card F) ^ d with hQ_def
  have hF_ge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hcardV : Fintype.card V = Q * Q := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V), hV, two_mul, pow_add]
  let covered : Finset V :=
    Finset.univ.biUnion (fun i => Finset.univ.filter (fun v : V => v ∈ W i))
  let U : Finset V := Finset.univ \ covered
  have hU_mem : ∀ v : V, v ∈ U ↔ ∀ i, v ∉ W i := by
    intro v; simp [U, covered]
  have hU_ne0 : ∀ v ∈ U, v ≠ 0 := by
    intro v hv h0; subst h0
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact (hU_mem 0).mp hv (Classical.arbitrary ι) (W _).zero_mem
  have hU_smul : ∀ (a : F), a ≠ 0 → ∀ v ∈ U, a • v ∈ U := by
    intro a ha v hv
    rw [hU_mem]
    intro i hi
    have : v ∈ W i := by
      have := (W i).smul_mem a⁻¹ hi
      simpa [smul_smul, inv_mul_cancel₀ ha] using this
    exact (hU_mem v).mp hv i this
  have hU_neg : ∀ v ∈ U, -v ∈ U := by
    intro v hv
    have := hU_smul (-1 : F) (by simp) v hv
    simpa using this
  have hcov_card : covered.card = 1 + (Q - 1) * (Q - 1) := by
    have hsplit : covered = insert (0 : V)
        (Finset.univ.biUnion (fun i => Finset.univ.filter (fun v : V => v ∈ W i ∧ v ≠ 0))) := by
      ext v
      simp only [covered, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
        Finset.mem_insert]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hv : v = 0
        · exact Or.inl hv
        · exact Or.inr ⟨i, hi, hv⟩
      · rintro (rfl | ⟨i, hi, _⟩)
        · have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
          exact ⟨Classical.arbitrary ι, (W _).zero_mem⟩
        · exact ⟨i, hi⟩
    rw [hsplit, Finset.card_insert_of_notMem]
    · rw [card_biUnion_subspaces W d hdim hdisj, hι]; ring
    · simp
  have hU_card : U.card = 2 * (Q - 1) := by
    have hsub : covered ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcardV, hcov_card]
    have hle : 1 + (Q - 1) * (Q - 1) ≤ Q * Q := by
      rcases Nat.exists_eq_add_of_le (by omega : 1 ≤ Q) with ⟨m, hm⟩
      rw [hm]; simp; nlinarith
    zify [hle, (by omega : 1 ≤ Q)]
    ring
  -- Step 1: Unique pair-sum in U for any nonzero c ∈ W_i
  have hstep1 : ∀ (i : ι) (c : V), c ∈ W i → c ≠ 0 →
      (U.filter (fun v => c - v ∈ U)).card = 2 ∧
      ∀ v₁ v₂ w₁ w₂ : V, v₁ ∈ U → w₁ ∈ U → v₂ ∈ U → w₂ ∈ U →
        v₁ + w₁ = c → v₂ + w₂ = c → (v₂ = v₁ ∧ w₂ = w₁) ∨ (v₂ = w₁ ∧ w₂ = v₁) := by
    intro i c hci hc0
    have hcount_j : ∀ j : ι, j ≠ i → (U.filter (fun v => c - v ∈ W j)).card = 2 := by
      intro j hji
      let Wj0 : Finset V := Finset.univ.filter (fun x : V => x ∈ W j ∧ x ≠ 0)
      have hWj0_card : Wj0.card = Q - 1 := by
        have h1 : Wj0 = (Finset.univ.filter (· ∈ W j)).erase 0 := by ext x; simp [Wj0, and_comm]
        rw [h1, Finset.card_erase_of_mem (by simp [(W j).zero_mem]), card_filter_mem_submodule, hdim]
      have hbij : (U.filter (fun v => c - v ∈ W j)).card =
          (Wj0.filter (fun x => c - x ∈ U)).card := by
        refine Finset.card_bij (fun v _ => c - v) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Wj0, Finset.mem_univ, true_and] at hv ⊢
          refine ⟨⟨hv.2, ?_⟩, by simpa [sub_sub_cancel] using hv.1⟩
          intro h0
          have hvc : v = c := (sub_eq_zero.mp h0).symm
          exact (hU_mem v).mp hv.1 i (hvc ▸ hci)
        · intro v₁ _ v₂ _ h; exact sub_right_injective h
        · intro x hx
          simp only [Finset.mem_filter, Wj0, Finset.mem_univ, true_and] at hx
          exact ⟨c - x, Finset.mem_filter.mpr ⟨hx.2, by simpa [sub_sub_cancel] using hx.1.1⟩,
            sub_sub_cancel c x⟩
      rw [hbij]
      let others : Finset ι := (Finset.univ.erase i).erase j
      have hothers_card : others.card = Q - 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hι]
        omega
      have hex_k : ∀ k : ι, k ≠ i → k ≠ j → ∃! x : V, x ∈ Wj0 ∧ c - x ∈ W k := by
        intro k hki hkj
        have htop := sup_eq_top_of_disjoint_finrank hV (hdim j) (hdim k) (hdisj j k hkj.symm)
        obtain ⟨x, ⟨hxj, hcxk⟩, huniq⟩ := existsUnique_sum_decomp (hdisj j k hkj.symm) htop c
        have hx0 : x ≠ 0 := by
          intro h0; subst h0
          have : c ∈ W i ⊓ W k := ⟨hci, by simpa using hcxk⟩
          rw [hdisj i k hki.symm, Submodule.mem_bot] at this
          exact hc0 this
        refine ⟨x, ⟨by simp [Wj0, hxj, hx0], hcxk⟩, ?_⟩
        rintro x' ⟨hx', hcx'⟩
        simp only [Wj0, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
        exact huniq x' ⟨hx'.1, hcx'⟩
      have hcomp : Wj0 \ Wj0.filter (fun x => c - x ∈ U) =
          others.biUnion (fun k => Wj0.filter (fun x => c - x ∈ W k)) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion, others,
          Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨hx, hnot⟩
          have hxW : x ∈ W j ∧ x ≠ 0 := by simpa [Wj0] using hx
          have hnotU : c - x ∉ U := fun h => hnot ⟨hx, h⟩
          rw [hU_mem] at hnotU; push Not at hnotU
          rcases hnotU with ⟨k, hcxk⟩
          have hki : k ≠ i := by
            intro h
            rw [h] at hcxk
            have : x ∈ W i ⊓ W j := ⟨by
              have : x = c - (c - x) := by abel
              rw [this]; exact (W i).sub_mem hci hcxk, hxW.1⟩
            rw [hdisj i j hji.symm, Submodule.mem_bot] at this
            exact hxW.2 this
          have hkj : k ≠ j := by
            intro h
            rw [h] at hcxk
            have : c ∈ W i ⊓ W j := ⟨hci, by
              have : c = (c - x) + x := by abel
              rw [this]; exact (W j).add_mem hcxk hxW.1⟩
            rw [hdisj i j hji.symm, Submodule.mem_bot] at this
            exact hc0 this
          exact ⟨k, ⟨hkj, hki⟩, hx, hcxk⟩
        · rintro ⟨k, ⟨hkj, hki⟩, hx, hcxk⟩
          exact ⟨hx, fun h => (hU_mem (c - x)).mp h.2 k hcxk⟩
      have hbiUnion_card :
          (others.biUnion (fun k => Wj0.filter (fun x => c - x ∈ W k))).card = Q - 3 := by
        rw [Finset.card_biUnion]
        · have h1 : ∀ k ∈ others, (Wj0.filter (fun x => c - x ∈ W k)).card = 1 := by
            intro k hk
            simp only [others, Finset.mem_erase, Finset.mem_univ, and_true] at hk
            obtain ⟨x, hx, huniq⟩ := hex_k k hk.2 hk.1
            rw [Finset.card_eq_one]
            refine ⟨x, ?_⟩
            ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun hy => huniq y hy, fun hy => hy ▸ hx⟩
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hothers_card]
        · intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [Finset.mem_filter] at hx₁ hx₂
          have hbot : c - x ∈ W k₁ ⊓ W k₂ := ⟨hx₁.2, hx₂.2⟩
          rw [hdisj k₁ k₂ hne, Submodule.mem_bot] at hbot
          have hxc : x = c := (sub_eq_zero.mp hbot).symm
          have hbot2 : c ∈ W i ⊓ W j := ⟨hci, hxc ▸ (by simpa [Wj0] using hx₁.1 : x ∈ W j ∧ x ≠ 0).1⟩
          rw [hdisj i j hji.symm, Submodule.mem_bot] at hbot2
          exact hc0 hbot2
      have hsub : Wj0.filter (fun x => c - x ∈ U) ⊆ Wj0 := Finset.filter_subset _ _
      have hdiff := Finset.card_sdiff_of_subset hsub
      rw [hcomp, hbiUnion_card, hWj0_card] at hdiff
      have hle := Finset.card_le_card hsub
      rw [hWj0_card] at hle
      omega
    have hU_part : U \ U.filter (fun v => c - v ∈ U) =
        (Finset.univ.erase i).biUnion (fun j => U.filter (fun v => c - v ∈ W j)) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hv, hnot⟩
        have hnotU : c - v ∉ U := fun h => hnot ⟨hv, h⟩
        rw [hU_mem] at hnotU; push Not at hnotU
        rcases hnotU with ⟨j, hcvj⟩
        have hji : j ≠ i := by
          intro h
          rw [h] at hcvj
          have : v ∈ W i := by
            have : v = c - (c - v) := by abel
            rw [this]; exact (W i).sub_mem hci hcvj
          exact (hU_mem v).mp hv i this
        exact ⟨j, hji, hv, hcvj⟩
      · rintro ⟨j, _, hv, hcvj⟩
        exact ⟨hv, fun h => (hU_mem (c - v)).mp h.2 j hcvj⟩
    have hbiU_card :
        ((Finset.univ.erase i).biUnion (fun j => U.filter (fun v => c - v ∈ W j))).card =
          2 * (Q - 2) := by
      rw [Finset.card_biUnion]
      · rw [Finset.sum_congr rfl (fun j hj => hcount_j j (Finset.ne_of_mem_erase hj)),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          hι, smul_eq_mul]
        omega
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        simp only [Finset.mem_filter] at hv₁ hv₂
        have hbot : c - v ∈ W j₁ ⊓ W j₂ := ⟨hv₁.2, hv₂.2⟩
        rw [hdisj j₁ j₂ hne, Submodule.mem_bot] at hbot
        exact (hU_mem v).mp hv₁.1 i ((sub_eq_zero.mp hbot).symm ▸ hci)
    have hsub : U.filter (fun v => c - v ∈ U) ⊆ U := Finset.filter_subset _ _
    have hcard2 : (U.filter (fun v => c - v ∈ U)).card = 2 := by
      have hdiff := Finset.card_sdiff_of_subset hsub
      rw [hU_part, hbiU_card, hU_card] at hdiff
      have hle := Finset.card_le_card hsub
      rw [hU_card] at hle
      omega
    refine ⟨hcard2, ?_⟩
    intro v₁ v₂ w₁ w₂ hv₁ hw₁ hv₂ hw₂ hsum₁ hsum₂
    have hw₁' : w₁ = c - v₁ := eq_sub_of_add_eq' hsum₁
    have hw₂' : w₂ = c - v₂ := eq_sub_of_add_eq' hsum₂
    have hv₁_ne_w₁ : v₁ ≠ w₁ := by
      intro h
      rw [← h] at hsum₁
      by_cases h2 : (2 : F) = 0
      · have : v₁ + v₁ = 0 := by
          have := congr_arg (· • v₁) h2
          simpa [two_smul] using this
        rw [hsum₁] at this; exact hc0 this
      · have hv1_mem : v₁ ∈ W i := by
          have hsm : (2 : F) • v₁ = c := by rw [two_smul]; exact hsum₁
          have := (W i).smul_mem (2 : F)⁻¹ hci
          rw [← hsm, smul_smul, inv_mul_cancel₀ h2, one_smul] at this
          exact this
        exact (hU_mem v₁).mp hv₁ i hv1_mem
    have hpair_sub : ({v₁, w₁} : Finset V) ⊆ U.filter (fun v => c - v ∈ U) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact Finset.mem_filter.mpr ⟨hv₁, hw₁' ▸ hw₁⟩
      · rw [hx]; exact Finset.mem_filter.mpr ⟨hw₁, by
          have : c - w₁ = v₁ := (eq_sub_of_add_eq hsum₁).symm
          rw [this]; exact hv₁⟩
    have hpair_eq : ({v₁, w₁} : Finset V) = U.filter (fun v => c - v ∈ U) :=
      Finset.eq_of_subset_of_card_le hpair_sub (by rw [hcard2, Finset.card_pair hv₁_ne_w₁])
    have hv₂_in : v₂ ∈ ({v₁, w₁} : Finset V) := by
      rw [hpair_eq]
      exact Finset.mem_filter.mpr ⟨hv₂, hw₂' ▸ hw₂⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂_in
    rcases hv₂_in with hv₂eq | hv₂eq
    · left; exact ⟨hv₂eq, by rw [hw₂', hv₂eq, hw₁']⟩
    · right; exact ⟨hv₂eq, by rw [hw₂', hv₂eq]; exact (eq_sub_of_add_eq hsum₁).symm⟩
  -- Step 2: Coset count |A u| = Q
  let A : V → Finset V := fun u => insert (0 : V) (U.filter (fun v => v - u ∈ insert (0 : V) U))
  have hA_card : ∀ u ∈ U, (A u).card = Q := by
    intro u hu
    have h0_not : (0 : V) ∉ U.filter (fun v => v - u ∈ insert (0 : V) U) :=
      fun h => hU_ne0 0 (Finset.mem_filter.mp h).1 rfl
    rw [Finset.card_insert_of_notMem h0_not]
    have hcoset_i : ∀ i : ι, (U.filter (fun v => v - u ∈ W i ∧ v - u ≠ 0)).card = 1 := by
      intro i
      let coset : Finset V := Finset.univ.filter (fun w : V => w - u ∈ W i)
      have hcoset_card : coset.card = Q := by
        have hbij : coset = (Finset.univ.filter (· ∈ W i)).image (· + u) := by
          ext w
          simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hw => ⟨w - u, hw, sub_add_cancel w u⟩,
            fun ⟨x, hx, hxu⟩ => by rw [← hxu]; simpa using hx⟩
        rw [hbij, Finset.card_image_of_injective _ (add_left_injective u),
          card_filter_mem_submodule, hdim]
      have hex : ∀ j : ι, j ≠ i → ∃ w : V, w ∈ coset ∧ w ∈ W j ∧ w ≠ 0 := by
        intro j hji
        have htop := sup_eq_top_of_disjoint_finrank hV (hdim i) (hdim j) (hdisj i j hji.symm)
        obtain ⟨w, ⟨hwj, hwu⟩, _⟩ := existsUnique_coset_inter (hdisj i j hji.symm) htop u
        refine ⟨w, by simp [coset, hwu], hwj, ?_⟩
        intro hw0; subst hw0
        have : -u ∈ W i := by simpa using hwu
        exact (hU_mem u).mp hu i (by simpa using (W i).neg_mem this)
      choose f hf_coset hf_mem hf_ne using hex
      let others : Finset ι := Finset.univ.erase i
      let hit : Finset V := others.attach.image (fun j => f j.1 (Finset.ne_of_mem_erase j.2))
      have hhit_sub : hit ⊆ coset := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
        exact hf_coset j.1 (Finset.ne_of_mem_erase j.2)
      have hhit_card : hit.card = Q - 2 := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, hι]; omega
        · intro j₁ j₂ hjeq
          dsimp only at hjeq
          ext; by_contra hne
          have hm1 := hf_mem j₁.1 (Finset.ne_of_mem_erase j₁.2)
          have hm2 := hf_mem j₂.1 (Finset.ne_of_mem_erase j₂.2)
          rw [hjeq] at hm1
          have hbot : f j₂.1 (Finset.ne_of_mem_erase j₂.2) ∈ W j₁.1 ⊓ W j₂.1 := ⟨hm1, hm2⟩
          rw [hdisj j₁.1 j₂.1 hne, Submodule.mem_bot] at hbot
          exact hf_ne j₂.1 (Finset.ne_of_mem_erase j₂.2) hbot
      have hdiff_eq : coset \ hit = insert u (U.filter (fun v => v - u ∈ W i ∧ v - u ≠ 0)) := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter, coset,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hvu, hnot_hit⟩
          by_cases hvu0 : v = u
          · exact Or.inl hvu0
          · right
            refine ⟨?_, hvu, sub_ne_zero.mpr hvu0⟩
            rw [hU_mem]
            intro j hvj
            by_cases hji : j = i
            · rw [hji] at hvj
              have : u ∈ W i := by
                have : u = v - (v - u) := by abel
                rw [this]; exact (W i).sub_mem hvj hvu
              exact (hU_mem u).mp hu i this
            · have htop := sup_eq_top_of_disjoint_finrank hV (hdim i) (hdim j) (hdisj i j (Ne.symm hji))
              obtain ⟨_, _, huniq⟩ := existsUnique_coset_inter (hdisj i j (Ne.symm hji)) htop u
              have hv_eq : v = f j hji := by
                have hf1 := hf_coset j hji
                simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and] at hf1
                exact (huniq v ⟨hvj, hvu⟩).trans (huniq (f j hji) ⟨hf_mem j hji, hf1⟩).symm
              apply hnot_hit
              refine Finset.mem_image.mpr ⟨⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩,
                Finset.mem_attach _ _, hv_eq.symm⟩
        · rintro (hvu_eq | ⟨hvU, hvu, _⟩)
          · rw [hvu_eq]
            refine ⟨by simp [(W i).zero_mem], ?_⟩
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
            exact (hU_mem u).mp hu j.1 (hj ▸ hf_mem j.1 (Finset.ne_of_mem_erase j.2))
          · refine ⟨hvu, ?_⟩
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
            exact (hU_mem v).mp hvU j.1 (hj ▸ hf_mem j.1 (Finset.ne_of_mem_erase j.2))
      have hcard_diff : (coset \ hit).card = 2 := by
        rw [Finset.card_sdiff_of_subset hhit_sub, hcoset_card, hhit_card]; omega
      rw [hdiff_eq, Finset.card_insert_of_notMem (by simp)] at hcard_diff
      omega
    have hcomp : U \ U.filter (fun v => v - u ∈ insert (0 : V) U) =
        Finset.univ.biUnion (fun i => U.filter (fun v => v - u ∈ W i ∧ v - u ≠ 0)) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hv, hnot⟩
        have hnot1 : ¬(v - u = 0 ∨ v - u ∈ U) := fun h => hnot ⟨hv, h⟩
        push Not at hnot1
        have hnotU := hnot1.2
        rw [hU_mem] at hnotU; push Not at hnotU
        rcases hnotU with ⟨i, hi⟩
        exact ⟨i, hv, hi, hnot1.1⟩
      · rintro ⟨i, hv, hi, hne0⟩
        refine ⟨hv, fun h => ?_⟩
        rcases h.2 with h0 | hU
        · exact hne0 h0
        · exact (hU_mem (v - u)).mp hU i hi
    have hbiU_card :
        (Finset.univ.biUnion (fun i => U.filter (fun v => v - u ∈ W i ∧ v - u ≠ 0))).card =
          Q - 1 := by
      rw [Finset.card_biUnion]
      · rw [Finset.sum_congr rfl (fun i _ => hcoset_i i), Finset.sum_const, Finset.card_univ,
          hι, smul_eq_mul, mul_one]
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hvi hvj
        simp only [Finset.mem_filter] at hvi hvj
        have hbot : v - u ∈ W i ⊓ W j := ⟨hvi.2.1, hvj.2.1⟩
        rw [hdisj i j hij, Submodule.mem_bot] at hbot
        exact hvi.2.2 hbot
    have hsub := Finset.filter_subset (fun v => v - u ∈ insert (0 : V) U) U
    have hdiff := Finset.card_sdiff_of_subset hsub
    rw [hcomp, hbiU_card, hU_card] at hdiff
    have hle := Finset.card_le_card hsub
    rw [hU_card] at hle
    omega
  -- Step 3: For u ∈ U and v, w ∈ A u, we have v - w ∈ U ∪ {0}
  have hA_diff : ∀ u ∈ U, ∀ v ∈ A u, ∀ w ∈ A u, v - w ∈ insert (0 : V) U := by
    intro u hu v hv w hw
    by_cases hvw : v = w
    · simp [hvw]
    · simp only [A, Finset.mem_insert, Finset.mem_filter] at hv hw
      rcases hv with rfl | ⟨hvU, hvu⟩
      · rcases hw with rfl | ⟨hwU, _⟩
        · exact absurd rfl hvw
        · rw [zero_sub]; exact Finset.mem_insert_of_mem (hU_neg w hwU)
      · rcases hw with rfl | ⟨hwU, hwu⟩
        · rw [sub_zero]; exact Finset.mem_insert_of_mem hvU
        · by_cases hv_eq_u : v = u
          · rw [hv_eq_u]
            rcases hwu with h0 | hwuU
            · exact absurd (hv_eq_u.trans (sub_eq_zero.mp h0).symm) hvw
            · exact Finset.mem_insert_of_mem (by simpa [neg_sub] using hU_neg (w - u) hwuU)
          · by_cases hw_eq_u : w = u
            · rw [hw_eq_u]
              rcases hvu with h0 | hvuU
              · rw [h0]; exact Finset.mem_insert_self 0 U
              · exact Finset.mem_insert_of_mem hvuU
            · have hvuU : v - u ∈ U := by
                rcases hvu with h0 | h
                · exact absurd (sub_eq_zero.mp h0) hv_eq_u
                · exact h
              have hwuU : w - u ∈ U := by
                rcases hwu with h0 | h
                · exact absurd (sub_eq_zero.mp h0) hw_eq_u
                · exact h
              have huwU : u - w ∈ U := by simpa [neg_sub] using hU_neg (w - u) hwuU
              rw [Finset.mem_insert]
              right
              rw [hU_mem]
              intro i hci
              set c := v - w
              have hc0 : c ≠ 0 := sub_ne_zero.mpr hvw
              have h1 := (hstep1 i c hci hc0).2 v (v - u) (-w) (u - w)
                hvU (hU_neg w hwU) hvuU huwU (by show v + -w = v - w; abel)
                (by show (v - u) + (u - w) = v - w; abel)
              have hu_eq : u = v + w := by
                rcases h1 with ⟨heq, _⟩ | ⟨heq, _⟩
                · have : u = 0 := by
                    have := congr_arg (fun z => v - z) heq
                    simpa using this
                  exact absurd this (hU_ne0 u hu)
                · have h' : v + w = u := by
                    calc v + w = (v - u) + u + w := by abel
                      _ = (-w) + u + w := by rw [heq]
                      _ = u := by abel
                  exact h'.symm
              set x := -w
              have hxU : x ∈ U := hU_neg w hwU
              have hv_eq : v = u + x := by show v = u + -w; rw [hu_eq]; abel
              have hc_eq : c = u + (x + x) := by
                show v - w = u + (-w + -w); rw [hu_eq]; abel
              by_cases hchar2 : (2 : F) = 0
              · have hxx : x + x = 0 := by
                  have := congr_arg (· • x) hchar2
                  simpa [two_smul] using this
                rw [hxx, add_zero] at hc_eq
                exact (hU_mem u).mp hu i (hc_eq ▸ hci)
              · have h2xU : x + x ∈ U := by
                  have := hU_smul (2 : F) hchar2 x hxU
                  simpa [two_smul] using this
                have h2 := (hstep1 i c hci hc0).2 u (u + x) (x + x) x
                  hu h2xU (hv_eq ▸ hvU) hxU hc_eq.symm (by rw [hc_eq]; abel)
                have hux : u = x := by
                  rcases h2 with ⟨heq, _⟩ | ⟨heq, _⟩
                  · have : x = 0 := by
                      have := congr_arg (fun z => z - u) heq
                      simpa using this
                    exact absurd this (hU_ne0 x hxU)
                  · have := congr_arg (fun z => z - x) heq
                    simpa using this
                have hc3 : c = (3 : F) • u := by
                  rw [hc_eq, ← hux]
                  have h3 : (3 : F) = 1 + 1 + 1 := by ring
                  rw [h3, add_smul, add_smul, one_smul]; abel
                by_cases hchar3 : (3 : F) = 0
                · rw [hchar3, zero_smul] at hc3; exact hc0 hc3
                · exact (hU_mem ((3 : F) • u)).mp (hU_smul 3 hchar3 u hu) i (hc3 ▸ hci)
  -- For any u ∈ U, A u is a d-dimensional subspace of V inside U ∪ {0}
  have hA_submod : ∀ u ∈ U, ∃ R : Submodule F V,
      (∀ x : V, x ∈ R ↔ x ∈ A u) ∧ Module.finrank F R = d ∧ ∀ i, R ⊓ W i = ⊥ := by
    intro u hu
    have hA_eq_v : ∀ v ∈ A u, v ∈ U → A v = A u := by
      intro v hv hvU
      have hsub : A u ⊆ A v := by
        intro w hw
        by_cases hw0 : w = 0
        · rw [hw0]; exact Finset.mem_insert_self 0 _
        · have hwU : w ∈ U := by
            simp only [A, Finset.mem_insert, Finset.mem_filter] at hw
            rcases hw with rfl | ⟨hwU, _⟩
            · exact absurd rfl hw0
            · exact hwU
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwU, hA_diff u hu w hw v hv⟩)
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hA_card u hu, hA_card v hvU])).symm
    have hA_smul : ∀ (a : F), ∀ v ∈ A u, a • v ∈ A u := by
      intro a v hv
      by_cases ha : a = 0
      · simp [ha, A]
      · by_cases hv0 : v = 0
        · simp [hv0, A]
        · have hvU : v ∈ U := by
            simp only [A, Finset.mem_insert, Finset.mem_filter] at hv
            rcases hv with rfl | ⟨hvU, _⟩
            · exact absurd rfl hv0
            · exact hvU
          rw [← hA_eq_v v hv hvU]
          refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hU_smul a ha v hvU, ?_⟩)
          have hsub_eq : a • v - v = (a - 1) • v := by rw [sub_smul, one_smul]
          rw [hsub_eq]
          by_cases ha1 : a - 1 = 0
          · simp [ha1]
          · exact Finset.mem_insert_of_mem (hU_smul (a - 1) ha1 v hvU)
    have hA_add : ∀ v ∈ A u, ∀ w ∈ A u, v + w ∈ A u := by
      intro v hv w hw
      by_cases hv0 : v = 0
      · simpa [hv0] using hw
      · by_cases hw0 : w = 0
        · simpa [hw0] using hv
        · have hvU : v ∈ U := by
            simp only [A, Finset.mem_insert, Finset.mem_filter] at hv
            rcases hv with rfl | ⟨hvU, _⟩
            · exact absurd rfl hv0
            · exact hvU
          have hwU : w ∈ U := by
            simp only [A, Finset.mem_insert, Finset.mem_filter] at hw
            rcases hw with rfl | ⟨hwU, _⟩
            · exact absurd rfl hw0
            · exact hwU
          have hnw : -w ∈ A u := by
            have := hA_smul (-1 : F) w hw
            simpa using this
          have hsum_in_U0 : v + w ∈ insert (0 : V) U := by
            have := hA_diff u hu v hv (-w) hnw
            simpa [sub_neg_eq_add] using this
          rcases Finset.mem_insert.mp hsum_in_U0 with h0 | hvwU
          · rw [h0]; exact Finset.mem_insert_self 0 _
          · rw [← hA_eq_v v hv hvU]
            refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hvwU, ?_⟩)
            have : (v + w) - v = w := by abel
            rw [this]; exact Finset.mem_insert_of_mem hwU
    let R : Submodule F V :=
      { carrier := {x : V | x ∈ A u}
        zero_mem' := Finset.mem_insert_self 0 _
        add_mem' := fun {x y} hx hy => hA_add x hx y hy
        smul_mem' := fun c {x} hx => hA_smul c x hx }
    have hR_card : (Finset.univ.filter (· ∈ R)).card = Q := by
      have hfilt : Finset.univ.filter (· ∈ R) = A u := by ext x; simp [R]
      rw [hfilt, hA_card u hu]
    have hR_dim : Module.finrank F R = d := by
      have hpow := card_filter_mem_submodule R
      rw [hR_card, hQ_def] at hpow
      exact Nat.pow_right_injective (by omega : 1 < Fintype.card F) hpow.symm
    have hR_disj : ∀ i, R ⊓ W i = ⊥ := by
      intro i
      rw [eq_bot_iff]
      intro v ⟨hvR, hvW⟩
      simp only [Submodule.mem_bot]
      change v ∈ A u at hvR
      simp only [A, Finset.mem_insert, Finset.mem_filter] at hvR
      rcases hvR with rfl | ⟨hvU, _⟩
      · rfl
      · exact absurd hvW ((hU_mem v).mp hvU i)
    exact ⟨R, fun _ => Iff.rfl, hR_dim, hR_disj⟩
  have hU_nonempty : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₁, hu₁⟩ := hU_nonempty
  obtain ⟨R₁, hR₁_mem, hR₁_dim, hR₁_disj⟩ := hA_submod u₁ hu₁
  have hU_sdiff_nonempty : (U \ A u₁).Nonempty := by
    apply Finset.card_pos.mp
    have h1 : (U \ A u₁).card ≥ U.card - (A u₁).card := Finset.le_card_sdiff _ _
    rw [hU_card, hA_card u₁ hu₁] at h1
    omega
  obtain ⟨u₂, hu₂_sdiff⟩ := hU_sdiff_nonempty
  have hu₂ : u₂ ∈ U := (Finset.mem_sdiff.mp hu₂_sdiff).1
  have hu₂_not : u₂ ∉ A u₁ := (Finset.mem_sdiff.mp hu₂_sdiff).2
  obtain ⟨R₂, hR₂_mem, hR₂_dim, hR₂_disj⟩ := hA_submod u₂ hu₂
  have hR₁₂_disj : R₁ ⊓ R₂ = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hv₁, hv₂⟩
    simp only [Submodule.mem_bot]
    by_contra hv0
    have hvU : v ∈ U := by
      have h1 := (hR₁_mem v).mp hv₁
      simp only [A, Finset.mem_insert, Finset.mem_filter] at h1
      rcases h1 with rfl | ⟨h, _⟩
      · exact absurd rfl hv0
      · exact h
    have hsub1 : A u₁ ⊆ A v := by
      intro w hw
      by_cases hw0 : w = 0
      · rw [hw0]; exact Finset.mem_insert_self 0 _
      · have hwU : w ∈ U := by
          simp only [A, Finset.mem_insert, Finset.mem_filter] at hw
          rcases hw with rfl | ⟨h, _⟩
          · exact absurd rfl hw0
          · exact h
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwU, hA_diff u₁ hu₁ w hw v ((hR₁_mem v).mp hv₁)⟩)
    have hsub2 : A u₂ ⊆ A v := by
      intro w hw
      by_cases hw0 : w = 0
      · rw [hw0]; exact Finset.mem_insert_self 0 _
      · have hwU : w ∈ U := by
          simp only [A, Finset.mem_insert, Finset.mem_filter] at hw
          rcases hw with rfl | ⟨h, _⟩
          · exact absurd rfl hw0
          · exact h
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwU, hA_diff u₂ hu₂ w hw v ((hR₂_mem v).mp hv₂)⟩)
    have heq1 : A u₁ = A v := Finset.eq_of_subset_of_card_le hsub1 (by rw [hA_card u₁ hu₁, hA_card v hvU])
    have heq2 : A u₂ = A v := Finset.eq_of_subset_of_card_le hsub2 (by rw [hA_card u₂ hu₂, hA_card v hvU])
    have hu₂_in_Au₂ : u₂ ∈ A u₂ := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hu₂, by simp⟩)
    rw [heq2, ← heq1] at hu₂_in_Au₂
    exact hu₂_not hu₂_in_Au₂
  have hU_cover : ∀ v ∈ U, v ∈ R₁ ∨ v ∈ R₂ := by
    intro v hv
    by_contra hneither
    push Not at hneither
    let S₁ := Finset.univ.filter (fun x : V => x ∈ R₁ ∧ x ≠ 0)
    let S₂ := Finset.univ.filter (fun x : V => x ∈ R₂ ∧ x ≠ 0)
    have hR₁_sub : S₁ ⊆ U := by
      intro x hx
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have h1 := (hR₁_mem x).mp hx.1
      simp only [A, Finset.mem_insert, Finset.mem_filter] at h1
      rcases h1 with rfl | ⟨h, _⟩
      · exact absurd rfl hx.2
      · exact h
    have hR₂_sub : S₂ ⊆ U := by
      intro x hx
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have h1 := (hR₂_mem x).mp hx.1
      simp only [A, Finset.mem_insert, Finset.mem_filter] at h1
      rcases h1 with rfl | ⟨h, _⟩
      · exact absurd rfl hx.2
      · exact h
    have hS₁₂_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hbot : x ∈ R₁ ⊓ R₂ := ⟨hx₁.1, hx₂.1⟩
      rw [hR₁₂_disj, Submodule.mem_bot] at hbot
      exact hx₁.2 hbot
    have hS₁_card : S₁.card = Q - 1 := by
      have h1 : S₁ = (Finset.univ.filter (· ∈ R₁)).erase 0 := by ext x; simp [S₁, and_comm]
      rw [h1, Finset.card_erase_of_mem (by simp [R₁.zero_mem]), card_filter_mem_submodule, hR₁_dim]
    have hS₂_card : S₂.card = Q - 1 := by
      have h1 : S₂ = (Finset.univ.filter (· ∈ R₂)).erase 0 := by ext x; simp [S₂, and_comm]
      rw [h1, Finset.card_erase_of_mem (by simp [R₂.zero_mem]), card_filter_mem_submodule, hR₂_dim]
    have hv_not : v ∉ S₁ ∪ S₂ := by
      simp [S₁, S₂, hneither.1, hneither.2]
    have hsub : insert v (S₁ ∪ S₂) ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx12
      · exact hv
      · rcases Finset.mem_union.mp hx12 with h1 | h2
        · exact hR₁_sub h1
        · exact hR₂_sub h2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hS₁₂_disj,
      hS₁_card, hS₂_card, hU_card] at hle
    omega
  refine ⟨R₁, R₂, hR₁_dim, hR₂_dim, hR₁₂_disj, hR₁_disj, hR₂_disj, ?_⟩
  intro C hC_dim hC_disj
  have hC_ne : ∃ v ∈ C, v ≠ 0 := by
    have h1 : 1 < (Finset.univ.filter (· ∈ C)).card := by
      rw [card_filter_mem_submodule, hC_dim]; omega
    obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp h1
    by_cases hv0 : v = 0
    · exact ⟨w, (Finset.mem_filter.mp hw).2, fun hw0 => hvw (hv0.trans hw0.symm)⟩
    · exact ⟨v, (Finset.mem_filter.mp hv).2, hv0⟩
  obtain ⟨v, hvC, hv0⟩ := hC_ne
  have hvU : v ∈ U := by
    rw [hU_mem]; intro i hi
    have hbot : v ∈ C ⊓ W i := ⟨hvC, hi⟩
    rw [hC_disj i, Submodule.mem_bot] at hbot
    exact hv0 hbot
  have hC_le_Av : ∀ w ∈ C, w ∈ A v := by
    intro w hwC
    by_cases hw0 : w = 0
    · rw [hw0]; exact Finset.mem_insert_self 0 _
    · have hwU : w ∈ U := by
        rw [hU_mem]; intro i hi
        have hbot : w ∈ C ⊓ W i := ⟨hwC, hi⟩
        rw [hC_disj i, Submodule.mem_bot] at hbot
        exact hw0 hbot
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwU, ?_⟩)
      by_cases hwv : w - v = 0
      · simp [hwv]
      · refine Finset.mem_insert_of_mem ?_
        rw [hU_mem]; intro i hi
        have hbot : w - v ∈ C ⊓ W i := ⟨C.sub_mem hwC hvC, hi⟩
        rw [hC_disj i, Submodule.mem_bot] at hbot
        exact hwv hbot
  rcases hU_cover v hvU with hvR₁ | hvR₂
  · left
    have hAv_eq : A v = A u₁ := by
      have hsub : A u₁ ⊆ A v := by
        intro w hw
        by_cases hw0 : w = 0
        · rw [hw0]; exact Finset.mem_insert_self 0 _
        · have hwU : w ∈ U := by
            simp only [A, Finset.mem_insert, Finset.mem_filter] at hw
            rcases hw with rfl | ⟨h, _⟩
            · exact absurd rfl hw0
            · exact h
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwU, hA_diff u₁ hu₁ w hw v ((hR₁_mem v).mp hvR₁)⟩)
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hA_card u₁ hu₁, hA_card v hvU])).symm
    have hle : C ≤ R₁ := fun w hw => (hR₁_mem w).mpr (hAv_eq ▸ hC_le_Av w hw)
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hC_dim, hR₁_dim])
  · right
    have hAv_eq : A v = A u₂ := by
      have hsub : A u₂ ⊆ A v := by
        intro w hw
        by_cases hw0 : w = 0
        · rw [hw0]; exact Finset.mem_insert_self 0 _
        · have hwU : w ∈ U := by
            simp only [A, Finset.mem_insert, Finset.mem_filter] at hw
            rcases hw with rfl | ⟨h, _⟩
            · exact absurd rfl hw0
            · exact h
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwU, hA_diff u₂ hu₂ w hw v ((hR₂_mem v).mp hvR₂)⟩)
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hA_card u₂ hu₂, hA_card v hvU])).symm
    have hle : C ≤ R₂ := fun w hw => (hR₂_mem w).mpr (hAv_eq ▸ hC_le_Av w hw)
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hC_dim, hR₂_dim])

/-- **Lemma 6(b) (`lem:def2`)**: For `Q = |F|^d ≥ 4` and `Q + 2` subspaces of dimension `d`
in a `5d`-dimensional `F`-vector space `V` with every 5 direct, each triple `{a, b, c}` of
distinct indices lies in an exact unordered pair of `4d`-dimensional tangent spaces
`{H₁, H₂}` containing `W_a ⊔ W_b ⊔ W_c` and disjoint from all `W_k` (`k ∉ {a, b, c}`).
Setting `d = 2m₀` yields Lemma 6(b). -/
theorem d6_unique_tangent_pair
    {d : ℕ} (hV : Module.finrank F V = 5 * d)
    (hQ4 : 4 ≤ (Fintype.card F) ^ d)
    {n : ℕ} (hn : n = (Fintype.card F) ^ d + 2)
    (W : Fin n → Submodule F V)
    (hdim : ∀ i, Module.finrank F (W i) = d)
    (h5direct : ∀ a b c e f : Fin n,
      a ≠ b → a ≠ c → a ≠ e → a ≠ f → b ≠ c → b ≠ e → b ≠ f → c ≠ e → c ≠ f → e ≠ f →
      (W a ⊔ W b ⊔ W c) ⊓ (W e ⊔ W f) = ⊥)
    (h4direct : ∀ a b c e : Fin n,
      a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
      (W a ⊔ W b ⊔ W c) ⊓ W e = ⊥)
    (h3direct : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → (W a ⊔ W b) ⊓ W c = ⊥)
    (h2direct : ∀ a b : Fin n, a ≠ b → W a ⊓ W b = ⊥)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ H₁ H₂ : Submodule F V,
      H₁ ≠ H₂ ∧
      (W a ⊔ W b ⊔ W c ≤ H₁) ∧ (W a ⊔ W b ⊔ W c ≤ H₂) ∧
      Module.finrank F H₁ = 4 * d ∧ Module.finrank F H₂ = 4 * d ∧
      (∀ k : Fin n, k ≠ a → k ≠ b → k ≠ c → H₁ ⊓ W k = ⊥) ∧
      (∀ k : Fin n, k ≠ a → k ≠ b → k ≠ c → H₂ ⊓ W k = ⊥) ∧
      ∀ H : Submodule F V,
        W a ⊔ W b ⊔ W c ≤ H → Module.finrank F H = 4 * d →
        (∀ k : Fin n, k ≠ a → k ≠ b → k ≠ c → H ⊓ W k = ⊥) →
        H = H₁ ∨ H = H₂ := by
  set S := W a ⊔ W b ⊔ W c
  have hS_dim : Module.finrank F S = 3 * d := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W a) (W b)
    rw [hdim a, hdim b, h2direct a b hab, finrank_bot, add_zero] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (W a ⊔ W b) (W c)
    rw [h3direct a b c hab hac hbc, finrank_bot, add_zero, hdim c] at h2
    show Module.finrank F ↥(W a ⊔ W b ⊔ W c) = 3 * d; omega
  have hQ_dim : Module.finrank F (V ⧸ S) = 2 * d := by
    have h := Submodule.finrank_quotient_add_finrank S
    rw [hS_dim, hV] at h; omega
  let ι := {k : Fin n // k ≠ a ∧ k ≠ b ∧ k ≠ c}
  have hι_card : Fintype.card ι = (Fintype.card F) ^ d - 1 := by
    have h1 : Fintype.card ι =
        (Finset.univ.filter (fun k : Fin n => k ≠ a ∧ k ≠ b ∧ k ≠ c)).card :=
      Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun k : Fin n => k ≠ a ∧ k ≠ b ∧ k ≠ c) =
        ((Finset.univ.erase a).erase b).erase c := by
      ext k; simp [and_assoc, and_comm]
    rw [h1, h2,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, hn]
    omega
  let Wbar : ι → Submodule F (V ⧸ S) := fun k => (W k.1).map S.mkQ
  have hWbar_dim : ∀ k : ι, Module.finrank F (Wbar k) = d := fun k => by
    rw [finrank_map_mkQ_of_disjoint (h4direct a b c k.1 hab hac k.2.1.symm hbc k.2.2.1.symm k.2.2.2.symm),
      hdim k.1]
  have hWbar_disj : ∀ k₁ k₂ : ι, k₁ ≠ k₂ → Wbar k₁ ⊓ Wbar k₂ = ⊥ := by
    intro k₁ k₂ hne
    have hne' : k₁.1 ≠ k₂.1 := fun h => hne (Subtype.ext h)
    rw [eq_bot_iff]
    intro x ⟨hx₁, hx₂⟩
    rcases Submodule.mem_map.mp hx₁ with ⟨v₁, hv₁, rfl⟩
    rcases Submodule.mem_map.mp hx₂ with ⟨v₂, hv₂, hv₂eq⟩
    have hsub : v₁ - v₂ ∈ S := by
      rw [← Submodule.Quotient.mk_eq_zero S]
      change S.mkQ (v₁ - v₂) = 0
      rw [map_sub, hv₂eq, sub_self]
    have hmem : v₁ - v₂ ∈ S ⊓ (W k₁.1 ⊔ W k₂.1) :=
      ⟨hsub, Submodule.sub_mem _ (Submodule.mem_sup_left hv₁) (Submodule.mem_sup_right hv₂)⟩
    rw [h5direct a b c k₁.1 k₂.1 hab hac k₁.2.1.symm k₂.2.1.symm hbc k₁.2.2.1.symm k₂.2.2.1.symm
      k₁.2.2.2.symm k₂.2.2.2.symm hne', Submodule.mem_bot] at hmem
    have hv12 : v₁ = v₂ := sub_eq_zero.mp hmem
    have hv_bot : v₁ ∈ W k₁.1 ⊓ W k₂.1 := ⟨hv₁, hv12 ▸ hv₂⟩
    rw [h2direct k₁.1 k₂.1 hne', Submodule.mem_bot] at hv_bot
    simp [hv_bot]
  obtain ⟨Abar, Bbar, hA_dim, hB_dim, hAB_disj, hA_disj, hB_disj, hAB_uniq⟩ :=
    deficiency2_completion_unique hQ_dim hQ4 hι_card Wbar hWbar_dim hWbar_disj
  have hlift_disj : ∀ Rbar : Submodule F (V ⧸ S), (∀ k : ι, Rbar ⊓ Wbar k = ⊥) →
      ∀ k : Fin n, k ≠ a → k ≠ b → k ≠ c → (Rbar.comap S.mkQ) ⊓ W k = ⊥ := by
    intro Rbar hR_disj k hka hkb hkc
    rw [eq_bot_iff]
    intro v ⟨hvR, hvW⟩
    have hqv : S.mkQ v ∈ Rbar ⊓ Wbar ⟨k, hka, hkb, hkc⟩ := ⟨hvR, Submodule.mem_map_of_mem hvW⟩
    rw [hR_disj ⟨k, hka, hkb, hkc⟩, Submodule.mem_bot] at hqv
    have hvS : v ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hqv
    have hbot : v ∈ S ⊓ W k := ⟨hvS, hvW⟩
    rw [h4direct a b c k hab hac hka.symm hbc hkb.symm hkc.symm, Submodule.mem_bot] at hbot
    exact hbot
  have hAB_ne : Abar.comap S.mkQ ≠ Bbar.comap S.mkQ := by
    intro heq
    have h1 : Abar = Bbar := by
      rw [← map_comap_mkQ S Abar, heq, map_comap_mkQ S Bbar]
    rw [h1, inf_idem] at hAB_disj
    rw [hAB_disj, finrank_bot] at hB_dim
    have : d ≠ 0 := by intro hd0; subst hd0; simp at hQ4
    omega
  refine ⟨Abar.comap S.mkQ, Bbar.comap S.mkQ, hAB_ne,
    le_comap_mkQ S Abar, le_comap_mkQ S Bbar,
    by rw [finrank_comap_mkQ S Abar, hA_dim, hS_dim]; omega,
    by rw [finrank_comap_mkQ S Bbar, hB_dim, hS_dim]; omega,
    hlift_disj Abar hA_disj, hlift_disj Bbar hB_disj, ?_⟩
  intro H hS_le hH_dim hH_disj
  have hHbar_dim : Module.finrank F (H.map S.mkQ) = d := by
    have h1 := finrank_map_mkQ_of_le hS_le
    rw [hS_dim, hH_dim] at h1; omega
  have hHbar_disj : ∀ k : ι, H.map S.mkQ ⊓ Wbar k = ⊥ := by
    intro k
    rw [eq_bot_iff]
    intro x ⟨hx₁, hx₂⟩
    rcases Submodule.mem_map.mp hx₁ with ⟨v₁, hv₁, rfl⟩
    rcases Submodule.mem_map.mp hx₂ with ⟨v₂, hv₂, hv₂eq⟩
    have hsub : v₁ - v₂ ∈ S := by
      rw [← Submodule.Quotient.mk_eq_zero S]
      change S.mkQ (v₁ - v₂) = 0
      rw [map_sub, hv₂eq, sub_self]
    have hv₂H : v₂ ∈ H := by
      have : v₂ = v₁ - (v₁ - v₂) := by abel
      rw [this]; exact H.sub_mem hv₁ (hS_le hsub)
    have hv₂bot : v₂ ∈ H ⊓ W k.1 := ⟨hv₂H, hv₂⟩
    rw [hH_disj k.1 k.2.1 k.2.2.1 k.2.2.2, Submodule.mem_bot] at hv₂bot
    simp [← hv₂eq, hv₂bot]
  rcases hAB_uniq (H.map S.mkQ) hHbar_dim hHbar_disj with h1 | h2
  · left; rw [← comap_map_mkQ_of_le hS_le, h1]
  · right; rw [← comap_map_mkQ_of_le hS_le, h2]

end Lemma6

end InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds
