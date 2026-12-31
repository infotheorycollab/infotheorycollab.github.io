import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.K2mCapacity
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.SymmetricCapacity

/-!
# Diamond Graph `K_4 - e` Capacity Region (Theorem 9, Part 2) and Graph-Automorphism Relabeling

This module establishes:
1. `LinearSecAgg.relabel`: reusable graph-automorphism relabeling combinator preserving `L`,
   decodability (`relabel_isDecodable`), and key-shift security (`relabel_isSecure`).
2. `diamondGraph : Hypergraph 4`: the diamond graph `K_4 - e` on `{0, 1, 2, 3}` with outer
   cycle `{0, 1}, {1, 2}, {2, 3}, {0, 3}` and chord `{1, 3}`.
3. All converses of Theorem 9 Part 2 (`diamond_converses`):
   `R_1 ≥ 1`, `R_2 ≥ 1/3`, `R_1 + 2 R_2 ≥ 2`, and for every outer edge `e`,
   `R_e ≥ 1` and `R_e + R_{13} + R_2 ≥ 2`.
4. All three explicit `LinearSecAgg` achievability schemes of Theorem 9 Part 2 (Appendix C.3):
   - `diamondCorner1`: `(1, 1/2)` with `R_e = 1` on all 5 edges (`L = 2`, every finite field `F`).
   - `diamondCorner2_charNe2`: `(3/2, 1/3)` (`L = 6`, time-sharing `(4, 4, 4, 5)` with its `1 ↔ 3`
     mirror via `relabel` + `directSum`, over every finite field `F` with `[NeZero (2 : F)]`).
   - `diamondCorner2_4545`: `(5/3, 1/3)` (`L = 3`, every finite field `F` including `ZMod 2`).
5. `thm_c5_k4e_part2`: complete Theorem 9 Part 2 statement.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

/-! ### 1. Reusable Graph-Automorphism Relabeling `LinearSecAgg.relabel` -/

section Relabel

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {K U T : ℕ} {H : Hypergraph K}

/-- Transport an edge of `H` along an edge-preserving permutation `σ : Equiv.Perm (Fin K)`. -/
def edgePerm (σ : Equiv.Perm (Fin K)) (hσ : ∀ e, e ∈ H.edges ↔ e.map σ.toEmbedding ∈ H.edges) :
    ↥H.edges ≃ ↥H.edges where
  toFun e := ⟨e.1.map σ.toEmbedding, (hσ e.1).mp e.2⟩
  invFun e := ⟨e.1.map σ.symm.toEmbedding, by
    rw [hσ]
    have hmap : (e.1.map σ.symm.toEmbedding).map σ.toEmbedding = e.1 := by
      ext x; simp
    rw [hmap]; exact e.2⟩
  left_inv e := by ext x; simp
  right_inv e := by ext x; simp

lemma mem_edgePerm_iff (σ : Equiv.Perm (Fin K))
    (hσ : ∀ e, e ∈ H.edges ↔ e.map σ.toEmbedding ∈ H.edges)
    (e : ↥H.edges) (k : Fin K) :
    k ∈ (edgePerm σ hσ e).1 ↔ σ.symm k ∈ e.1 := by
  simp only [edgePerm, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨σ.symm k, h, σ.apply_symm_apply k⟩

lemma mem_edgePerm_symm_iff (σ : Equiv.Perm (Fin K))
    (hσ : ∀ e, e ∈ H.edges ↔ e.map σ.toEmbedding ∈ H.edges)
    (e : ↥H.edges) (k : Fin K) :
    k ∈ ((edgePerm σ hσ).symm e).1 ↔ σ k ∈ e.1 := by
  simp only [edgePerm, Equiv.coe_fn_symm_mk, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨σ k, h, σ.symm_apply_apply k⟩

/-- Relabel a `LinearSecAgg` by a graph automorphism `σ`: user `k` in the new scheme plays
    the role of user `σ.symm k` in `S`, and edge `e` holds the key of `(edgePerm σ hσ).symm e`. -/
abbrev LinearSecAgg.relabel (S : LinearSecAgg F H U T) (σ : Equiv.Perm (Fin K))
    (hσ : ∀ e, e ∈ H.edges ↔ e.map σ.toEmbedding ∈ H.edges) : LinearSecAgg F H U T where
  L := S.L
  hL := S.hL
  keyDim e := S.keyDim ((edgePerm σ hσ).symm e)
  xDim k := S.xDim (σ.symm k)
  yDim U1 hU1 k := S.yDim (U1.map σ.symm.toEmbedding) (by simpa using hU1) (σ.symm k)
  enc1 k w z := S.enc1 (σ.symm k) w (fun e =>
    let e' : {e' : ↥H.edges // k ∈ e'.1} := ⟨edgePerm σ hσ e.1, (mem_edgePerm_iff σ hσ e.1 k).mpr e.2⟩
    cast (congrArg (fun d => Fin d → F) (congrArg S.keyDim ((edgePerm σ hσ).symm_apply_apply e.1))) (z e'))
  enc2 U1 hU1 k hk w z := S.enc2 (U1.map σ.symm.toEmbedding) (by simpa using hU1) (σ.symm k)
    (Finset.mem_map.mpr ⟨k, hk, rfl⟩) w (fun e =>
    let e' : {e' : ↥H.edges // k ∈ e'.1} := ⟨edgePerm σ hσ e.1, (mem_edgePerm_iff σ hσ e.1 k).mpr e.2⟩
    cast (congrArg (fun d => Fin d → F) (congrArg S.keyDim ((edgePerm σ hσ).symm_apply_apply e.1))) (z e'))
  enc1_add := by
    intro k w₁ w₂ z₁ z₂
    have hcast : ∀ (a b : ℕ) (h : a = b) (f g : Fin a → F),
        cast (congrArg (fun d => Fin d → F) h) (f + g) =
        cast (congrArg (fun d => Fin d → F) h) f + cast (congrArg (fun d => Fin d → F) h) g := by
      rintro a _ rfl f g; rfl
    have harg : (fun e : {e : ↥H.edges // σ.symm k ∈ e.1} =>
        cast (congrArg (fun d => Fin d → F) (congrArg S.keyDim ((edgePerm σ hσ).symm_apply_apply e.1)))
          ((z₁ + z₂) ⟨edgePerm σ hσ e.1, (mem_edgePerm_iff σ hσ e.1 k).mpr e.2⟩)) =
        (fun e : {e : ↥H.edges // σ.symm k ∈ e.1} =>
          cast (congrArg (fun d => Fin d → F) (congrArg S.keyDim ((edgePerm σ hσ).symm_apply_apply e.1)))
            (z₁ ⟨edgePerm σ hσ e.1, (mem_edgePerm_iff σ hσ e.1 k).mpr e.2⟩)) +
        (fun e : {e : ↥H.edges // σ.symm k ∈ e.1} =>
          cast (congrArg (fun d => Fin d → F) (congrArg S.keyDim ((edgePerm σ hσ).symm_apply_apply e.1)))
            (z₂ ⟨edgePerm σ hσ e.1, (mem_edgePerm_iff σ hσ e.1 k).mpr e.2⟩)) := by
      funext e; exact hcast _ _ (congrArg S.keyDim ((edgePerm σ hσ).symm_apply_apply e.1)) _ _
    rw [harg, S.enc1_add]
  enc2_add := by
    intro U1 hU1 k hk w₁ w₂ z₁ z₂
    have hcast : ∀ (a b : ℕ) (h : a = b) (f g : Fin a → F),
        cast (congrArg (fun d => Fin d → F) h) (f + g) =
        cast (congrArg (fun d => Fin d → F) h) f + cast (congrArg (fun d => Fin d → F) h) g := by
      rintro a _ rfl f g; rfl
    have harg : (fun e : {e : ↥H.edges // σ.symm k ∈ e.1} =>
        cast (congrArg (fun d => Fin d → F) (congrArg S.keyDim ((edgePerm σ hσ).symm_apply_apply e.1)))
          ((z₁ + z₂) ⟨edgePerm σ hσ e.1, (mem_edgePerm_iff σ hσ e.1 k).mpr e.2⟩)) =
        (fun e : {e : ↥H.edges // σ.symm k ∈ e.1} =>
          cast (congrArg (fun d => Fin d → F) (congrArg S.keyDim ((edgePerm σ hσ).symm_apply_apply e.1)))
            (z₁ ⟨edgePerm σ hσ e.1, (mem_edgePerm_iff σ hσ e.1 k).mpr e.2⟩)) +
        (fun e : {e : ↥H.edges // σ.symm k ∈ e.1} =>
          cast (congrArg (fun d => Fin d → F) (congrArg S.keyDim ((edgePerm σ hσ).symm_apply_apply e.1)))
            (z₂ ⟨edgePerm σ hσ e.1, (mem_edgePerm_iff σ hσ e.1 k).mpr e.2⟩)) := by
      funext e; exact hcast _ _ (congrArg S.keyDim ((edgePerm σ hσ).symm_apply_apply e.1)) _ _
    rw [harg, S.enc2_add]

lemma LinearSecAgg.relabel_isDecodable (S : LinearSecAgg F H U T) (σ : Equiv.Perm (Fin K))
    (hσ : ∀ e, e ∈ H.edges ↔ e.map σ.toEmbedding ∈ H.edges)
    (hdec : ∀ (U1 U2 : Finset (Fin K)) (hU1 : U ≤ U1.card) (hsub : U2 ⊆ U1), U ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin (S.xDim k.1) → F) × (∀ k : ↥U2, Fin (S.yDim U1 hU1 k.1) → F)) → (Fin S.L → F),
        ∀ ω : S.toSecAggScheme.Omega,
          dec (S.toSecAggScheme.XSet U1 ω, S.toSecAggScheme.YSet U1 U2 hU1 hsub ω) = S.toSecAggScheme.Sigma U1 ω) :
    ∀ (U1 U2 : Finset (Fin K)) (hU1 : U ≤ U1.card) (hsub : U2 ⊆ U1), U ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin ((S.relabel σ hσ).xDim k.1) → F) ×
               (∀ k : ↥U2, Fin ((S.relabel σ hσ).yDim U1 hU1 k.1) → F)) → (Fin (S.relabel σ hσ).L → F),
        ∀ ω : (S.relabel σ hσ).toSecAggScheme.Omega,
          dec ((S.relabel σ hσ).toSecAggScheme.XSet U1 ω, (S.relabel σ hσ).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (S.relabel σ hσ).toSecAggScheme.Sigma U1 ω := by
  intro U1 U2 hU1 hsub hU2
  let U1' := U1.map σ.symm.toEmbedding
  let U2' := U2.map σ.symm.toEmbedding
  have hU1' : U ≤ U1'.card := by simpa [U1'] using hU1
  have hU2' : U ≤ U2'.card := by simpa [U2'] using hU2
  have hsub' : U2' ⊆ U1' := Finset.map_subset_map.mpr hsub
  obtain ⟨dec, hdec_eq⟩ := hdec U1' U2' hU1' hsub' hU2'
  refine ⟨fun p => dec (fun k => cast (congrArg (fun x => Fin (S.xDim x) → F) (σ.symm_apply_apply k.1))
      (p.1 ⟨σ k.1, by rcases Finset.mem_map.mp k.2 with ⟨x, hx, hxk⟩; simpa [← hxk] using hx⟩),
    fun k => cast (congrArg (fun x => Fin (S.yDim U1' hU1' x) → F) (σ.symm_apply_apply k.1))
      (p.2 ⟨σ k.1, by rcases Finset.mem_map.mp k.2 with ⟨x, hx, hxk⟩; simpa [← hxk] using hx⟩)), fun ω => ?_⟩
  let ω' : S.toSecAggScheme.Omega := fun i =>
    match i with
    | Sum.inl k => ω (Sum.inl (σ k))
    | Sum.inr e => cast (congrArg (fun d => Fin d → F) (congrArg S.keyDim ((edgePerm σ hσ).symm_apply_apply e)))
        (ω (Sum.inr (edgePerm σ hσ e)))
  have hX : (fun k : ↥U1' => cast (congrArg (fun x => Fin (S.xDim x) → F) (σ.symm_apply_apply k.1))
      ((S.relabel σ hσ).toSecAggScheme.XSet U1 ω ⟨σ k.1, by rcases Finset.mem_map.mp k.2 with ⟨x, hx, hxk⟩; simpa [← hxk] using hx⟩)) =
      S.toSecAggScheme.XSet U1' ω' := by
    have hcastX : ∀ {a b : Fin K} (h : a = b) (w : Fin S.L → F)
        (z1 : ∀ e : {e : ↥H.edges // a ∈ e.1}, Fin (S.keyDim e.1) → F)
        (z2 : ∀ e : {e : ↥H.edges // b ∈ e.1}, Fin (S.keyDim e.1) → F),
        (∀ e : ↥H.edges, ∀ (h1 : a ∈ e.1) (h2 : b ∈ e.1), z1 ⟨e, h1⟩ = z2 ⟨e, h2⟩) →
        cast (congrArg (fun x => Fin (S.xDim x) → F) h) (S.enc1 a w z1) = S.enc1 b w z2 := by
      rintro a _ rfl w z1 z2 hz
      have hzeq : z1 = z2 := funext fun e => hz e.1 e.2 e.2
      subst hzeq; rfl
    funext k
    exact hcastX (σ.symm_apply_apply k.1) (ω (Sum.inl (σ k.1))) _ _ (fun e h1 h2 => rfl)
  have hY : (fun k : ↥U2' => cast (congrArg (fun x => Fin (S.yDim U1' hU1' x) → F) (σ.symm_apply_apply k.1))
      ((S.relabel σ hσ).toSecAggScheme.YSet U1 U2 hU1 hsub ω ⟨σ k.1, by rcases Finset.mem_map.mp k.2 with ⟨x, hx, hxk⟩; simpa [← hxk] using hx⟩)) =
      S.toSecAggScheme.YSet U1' U2' hU1' hsub' ω' := by
    have hcastY : ∀ {a b : Fin K} (h : a = b) (ha : a ∈ U1') (hb : b ∈ U1') (w : Fin S.L → F)
        (z1 : ∀ e : {e : ↥H.edges // a ∈ e.1}, Fin (S.keyDim e.1) → F)
        (z2 : ∀ e : {e : ↥H.edges // b ∈ e.1}, Fin (S.keyDim e.1) → F),
        (∀ e : ↥H.edges, ∀ (h1 : a ∈ e.1) (h2 : b ∈ e.1), z1 ⟨e, h1⟩ = z2 ⟨e, h2⟩) →
        cast (congrArg (fun x => Fin (S.yDim U1' hU1' x) → F) h) (S.enc2 U1' hU1' a ha w z1) =
          S.enc2 U1' hU1' b hb w z2 := by
      rintro a _ rfl ha hb w z1 z2 hz
      have hzeq : z1 = z2 := funext fun e => hz e.1 e.2 e.2
      subst hzeq; rfl
    funext k
    exact hcastY (σ.symm_apply_apply k.1) _ _ (ω (Sum.inl (σ k.1))) _ _ (fun e h1 h2 => rfl)
  dsimp only
  rw [hX, hY, hdec_eq ω']
  funext l
  change ∑ k ∈ U1.map σ.symm.toEmbedding, (ω (Sum.inl (σ k)) : Fin S.L → F) l =
    ∑ k ∈ U1, (ω (Sum.inl k) : Fin S.L → F) l
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrFun (congrArg (fun x => (ω (Sum.inl x) : Fin S.L → F)) (σ.apply_symm_apply k)) l

lemma LinearSecAgg.relabel_isSecure (S : LinearSecAgg F H U T) (σ : Equiv.Perm (Fin K))
    (hσ : ∀ e, e ∈ H.edges ↔ e.map σ.toEmbedding ∈ H.edges)
    (hks : ∀ (U1 C : Finset (Fin K)) (hU1 : U ≤ U1.card), C.card ≤ T →
      ∀ (Δw : Fin K → Fin S.L → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin S.L, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : ↥H.edges, Fin (S.keyDim e) → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, S.enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ hk : k ∈ U1, S.enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0)) :
    ∀ (U1 C : Finset (Fin K)) (hU1 : U ≤ U1.card), C.card ≤ T →
      ∀ (Δw : Fin K → Fin (S.relabel σ hσ).L → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin (S.relabel σ hσ).L, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : ↥H.edges, Fin ((S.relabel σ hσ).keyDim e) → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, (S.relabel σ hσ).enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ hk : k ∈ U1, (S.relabel σ hσ).enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0) := by
  intro U1 C hU1 hCT Δw hC hSum
  let U1' := U1.map σ.symm.toEmbedding
  let C' := C.map σ.symm.toEmbedding
  have hU1' : U ≤ U1'.card := by simpa [U1'] using hU1
  have hCT' : C'.card ≤ T := by simpa [C'] using hCT
  let Δw' : Fin K → Fin S.L → F := fun k => Δw (σ k)
  have hC' : ∀ k ∈ C', Δw' k = 0 := by
    intro k hk; rcases Finset.mem_map.mp hk with ⟨x, hx, rfl⟩; simpa [Δw'] using hC x hx
  have hSum' : ∀ l : Fin S.L, ∑ k ∈ U1' \ C', Δw' k l = 0 := by
    intro l
    have hsdiff : U1' \ C' = (U1 \ C).map σ.symm.toEmbedding := by
      ext x; simp [U1', C', Finset.mem_sdiff, Finset.mem_map]
    rw [hsdiff, Finset.sum_map]
    simpa [Δw'] using hSum l
  obtain ⟨Δz', hΔz'C, hΔz'1, hΔz'2⟩ := hks U1' C' hU1' hCT' Δw' hC' hSum'
  refine ⟨fun e => Δz' ((edgePerm σ hσ).symm e), ?_, ?_, ?_⟩
  · intro e hnd
    apply hΔz'C
    rw [Finset.not_disjoint_iff] at hnd ⊢
    rcases hnd with ⟨x, hxe, hxC⟩
    exact ⟨σ.symm x, (mem_edgePerm_symm_iff σ hσ e (σ.symm x)).mpr (by simpa using hxe),
      Finset.mem_map.mpr ⟨x, hxC, rfl⟩⟩
  · intro k
    have hcast_eq : ∀ {a b : ↥H.edges} (h : a = b) (v : ∀ e : ↥H.edges, Fin (S.keyDim e) → F),
        cast (congrArg (fun d => Fin d → F) (congrArg S.keyDim h)) (v a) = v b := by
      rintro a _ rfl v; rfl
    have harg : (fun e : {e : ↥H.edges // σ.symm k ∈ e.1} =>
        cast (congrArg (fun d => Fin d → F) (congrArg S.keyDim ((edgePerm σ hσ).symm_apply_apply e.1)))
          (Δz' ((edgePerm σ hσ).symm (edgePerm σ hσ e.1)))) =
        (fun e : {e : ↥H.edges // σ.symm k ∈ e.1} => Δz' e.1) :=
      funext fun e => hcast_eq ((edgePerm σ hσ).symm_apply_apply e.1) Δz'
    dsimp only [LinearSecAgg.relabel]
    rw [harg]
    have hwk : Δw k = Δw' (σ.symm k) := by simp [Δw']
    rw [hwk]
    exact hΔz'1 (σ.symm k)
  · intro k hk
    have hcast_eq : ∀ {a b : ↥H.edges} (h : a = b) (v : ∀ e : ↥H.edges, Fin (S.keyDim e) → F),
        cast (congrArg (fun d => Fin d → F) (congrArg S.keyDim h)) (v a) = v b := by
      rintro a _ rfl v; rfl
    have harg : (fun e : {e : ↥H.edges // σ.symm k ∈ e.1} =>
        cast (congrArg (fun d => Fin d → F) (congrArg S.keyDim ((edgePerm σ hσ).symm_apply_apply e.1)))
          (Δz' ((edgePerm σ hσ).symm (edgePerm σ hσ e.1)))) =
        (fun e : {e : ↥H.edges // σ.symm k ∈ e.1} => Δz' e.1) :=
      funext fun e => hcast_eq ((edgePerm σ hσ).symm_apply_apply e.1) Δz'
    dsimp only [LinearSecAgg.relabel]
    rw [harg]
    have hwk : Δw k = Δw' (σ.symm k) := by simp [Δw']
    rw [hwk]
    exact hΔz'2 (σ.symm k) (Finset.mem_map.mpr ⟨k, hk, rfl⟩)

end Relabel

/-! ### 2. Diamond Graph `K_4 - e` Definition and Helpers -/

section DiamondHelpers

/-- The diamond graph `K_4 - e` on `Fin 4`: outer 4-cycle plus chord `{1, 3}`. -/
def diamondGraph : Hypergraph 4 where
  edges := {({0, 1} : Finset (Fin 4)), ({1, 2} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4)),
            ({0, 3} : Finset (Fin 4)), ({1, 3} : Finset (Fin 4))}
  nonempty := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact Finset.insert_nonempty _ _

def dEdge (j : Fin 5) : ↥diamondGraph.edges :=
  match j with
  | ⟨0, _⟩ => ⟨{0, 1}, by decide⟩
  | ⟨1, _⟩ => ⟨{1, 2}, by decide⟩
  | ⟨2, _⟩ => ⟨{2, 3}, by decide⟩
  | ⟨3, _⟩ => ⟨{0, 3}, by decide⟩
  | ⟨4, _⟩ => ⟨{1, 3}, by decide⟩

lemma dEdge_bij : Function.Bijective dEdge := by
  refine ⟨fun i j h => ?_, fun e => ?_⟩
  · fin_cases i <;> fin_cases j <;> (try rfl) <;> (exfalso; have := congrArg Subtype.val h; revert this; decide)
  · rcases e with ⟨e, he⟩
    simp only [diamondGraph, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩

lemma diamondGraph_is_graph : ∀ e ∈ diamondGraph.edges, e.card = 2 := by
  intro e he
  simp only [diamondGraph, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Read key vector of `dEdge j` when `k ∈ (dEdge j).1`. -/
def getDK {F : Type} {d : ℕ} {k : Fin 4}
    (z : ∀ e : {e : ↥diamondGraph.edges // k ∈ e.1}, Fin d → F) (j : Fin 5) (hj : k ∈ (dEdge j).1) :
    Fin d → F := z ⟨dEdge j, hj⟩

lemma dmem0_0 : (0 : Fin 4) ∈ (dEdge 0).1 := by decide
lemma dmem0_3 : (0 : Fin 4) ∈ (dEdge 3).1 := by decide
lemma dmem1_0 : (1 : Fin 4) ∈ (dEdge 0).1 := by decide
lemma dmem1_1 : (1 : Fin 4) ∈ (dEdge 1).1 := by decide
lemma dmem1_4 : (1 : Fin 4) ∈ (dEdge 4).1 := by decide
lemma dmem2_1 : (2 : Fin 4) ∈ (dEdge 1).1 := by decide
lemma dmem2_2 : (2 : Fin 4) ∈ (dEdge 2).1 := by decide
lemma dmem3_2 : (3 : Fin 4) ∈ (dEdge 2).1 := by decide
lemma dmem3_3 : (3 : Fin 4) ∈ (dEdge 3).1 := by decide
lemma dmem3_4 : (3 : Fin 4) ∈ (dEdge 4).1 := by decide

/-- Build a global key vector on `diamondGraph` from 5 edge vectors (possibly different lengths). -/
def mkDZ {F : Type} {d : ↥diamondGraph.edges → ℕ}
    (v0 : Fin (d (dEdge 0)) → F) (v1 : Fin (d (dEdge 1)) → F)
    (v2 : Fin (d (dEdge 2)) → F) (v3 : Fin (d (dEdge 3)) → F)
    (v4 : Fin (d (dEdge 4)) → F) : ∀ e : ↥diamondGraph.edges, Fin (d e) → F := fun e =>
  if h0 : e = dEdge 0 then h0 ▸ v0
  else if h1 : e = dEdge 1 then h1 ▸ v1
  else if h2 : e = dEdge 2 then h2 ▸ v2
  else if h3 : e = dEdge 3 then h3 ▸ v3
  else
    have h4 : e = dEdge 4 := by
      obtain ⟨j, rfl⟩ := dEdge_bij.2 e
      fin_cases j
      · exact absurd rfl h0
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact absurd rfl h3
      · rfl
    h4 ▸ v4

lemma mkDZ_0 {F : Type} {d : ↥diamondGraph.edges → ℕ}
    (v0 : Fin (d (dEdge 0)) → F) (v1 : Fin (d (dEdge 1)) → F)
    (v2 : Fin (d (dEdge 2)) → F) (v3 : Fin (d (dEdge 3)) → F)
    (v4 : Fin (d (dEdge 4)) → F) : mkDZ v0 v1 v2 v3 v4 (dEdge 0) = v0 := by simp [mkDZ]
lemma mkDZ_1 {F : Type} {d : ↥diamondGraph.edges → ℕ}
    (v0 : Fin (d (dEdge 0)) → F) (v1 : Fin (d (dEdge 1)) → F)
    (v2 : Fin (d (dEdge 2)) → F) (v3 : Fin (d (dEdge 3)) → F)
    (v4 : Fin (d (dEdge 4)) → F) : mkDZ v0 v1 v2 v3 v4 (dEdge 1) = v1 := by
  have h10 : dEdge 1 ≠ dEdge 0 := fun h => by have := dEdge_bij.1 h; exact absurd this (by decide)
  simp [mkDZ, h10]
lemma mkDZ_2 {F : Type} {d : ↥diamondGraph.edges → ℕ}
    (v0 : Fin (d (dEdge 0)) → F) (v1 : Fin (d (dEdge 1)) → F)
    (v2 : Fin (d (dEdge 2)) → F) (v3 : Fin (d (dEdge 3)) → F)
    (v4 : Fin (d (dEdge 4)) → F) : mkDZ v0 v1 v2 v3 v4 (dEdge 2) = v2 := by
  have h20 : dEdge 2 ≠ dEdge 0 := fun h => by have := dEdge_bij.1 h; exact absurd this (by decide)
  have h21 : dEdge 2 ≠ dEdge 1 := fun h => by have := dEdge_bij.1 h; exact absurd this (by decide)
  simp [mkDZ, h20, h21]
lemma mkDZ_3 {F : Type} {d : ↥diamondGraph.edges → ℕ}
    (v0 : Fin (d (dEdge 0)) → F) (v1 : Fin (d (dEdge 1)) → F)
    (v2 : Fin (d (dEdge 2)) → F) (v3 : Fin (d (dEdge 3)) → F)
    (v4 : Fin (d (dEdge 4)) → F) : mkDZ v0 v1 v2 v3 v4 (dEdge 3) = v3 := by
  have h30 : dEdge 3 ≠ dEdge 0 := fun h => by have := dEdge_bij.1 h; exact absurd this (by decide)
  have h31 : dEdge 3 ≠ dEdge 1 := fun h => by have := dEdge_bij.1 h; exact absurd this (by decide)
  have h32 : dEdge 3 ≠ dEdge 2 := fun h => by have := dEdge_bij.1 h; exact absurd this (by decide)
  simp [mkDZ, h30, h31, h32]
lemma mkDZ_4 {F : Type} {d : ↥diamondGraph.edges → ℕ}
    (v0 : Fin (d (dEdge 0)) → F) (v1 : Fin (d (dEdge 1)) → F)
    (v2 : Fin (d (dEdge 2)) → F) (v3 : Fin (d (dEdge 3)) → F)
    (v4 : Fin (d (dEdge 4)) → F) : mkDZ v0 v1 v2 v3 v4 (dEdge 4) = v4 := by
  have h40 : dEdge 4 ≠ dEdge 0 := fun h => by have := dEdge_bij.1 h; exact absurd this (by decide)
  have h41 : dEdge 4 ≠ dEdge 1 := fun h => by have := dEdge_bij.1 h; exact absurd this (by decide)
  have h42 : dEdge 4 ≠ dEdge 2 := fun h => by have := dEdge_bij.1 h; exact absurd this (by decide)
  have h43 : dEdge 4 ≠ dEdge 3 := fun h => by have := dEdge_bij.1 h; exact absurd this (by decide)
  simp [mkDZ, h40, h41, h42, h43]

/-- Reuse the 5-case classifier `c4Case` for size `≥ 3` subsets of `Fin 4`. -/
def dCase (A : Finset (Fin 4)) : Fin 5 :=
  if A = Finset.univ then 0
  else if A = ({0, 1, 2} : Finset (Fin 4)) then 1
  else if A = ({1, 2, 3} : Finset (Fin 4)) then 2
  else if A = ({0, 2, 3} : Finset (Fin 4)) then 3
  else 4

@[simp] lemma dCase_univ : dCase (Finset.univ : Finset (Fin 4)) = 0 := by decide
@[simp] lemma dCase_012 : dCase ({0, 1, 2} : Finset (Fin 4)) = 1 := by decide
@[simp] lemma dCase_123 : dCase ({1, 2, 3} : Finset (Fin 4)) = 2 := by decide
@[simp] lemma dCase_023 : dCase ({0, 2, 3} : Finset (Fin 4)) = 3 := by decide
@[simp] lemma dCase_013 : dCase ({0, 1, 3} : Finset (Fin 4)) = 4 := by decide

lemma d4_survivor_cases (A : Finset (Fin 4)) (hA : 3 ≤ A.card) :
    A = Finset.univ ∨ A = ({0, 1, 2} : Finset (Fin 4)) ∨ A = ({1, 2, 3} : Finset (Fin 4)) ∨
    A = ({0, 2, 3} : Finset (Fin 4)) ∨ A = ({0, 1, 3} : Finset (Fin 4)) := by
  have hle : A.card ≤ 4 := le_trans (Finset.card_le_univ A) (by decide)
  by_cases h4 : A.card = 4
  · left; exact Finset.eq_univ_of_card A (by simpa using h4)
  · have h3 : (Finset.univ \ A).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp; omega
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h3
    have hAeq : A = Finset.univ.erase d := by
      ext x; constructor
      · intro hx; exact Finset.mem_erase.mpr ⟨fun hxd => by
          have : d ∈ Finset.univ \ A := by rw [hd]; exact Finset.mem_singleton_self d
          exact (Finset.mem_sdiff.mp this).2 (hxd ▸ hx), Finset.mem_univ _⟩
      · intro hx; by_contra hna
        have : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hna⟩
        rw [hd] at this; exact (Finset.mem_erase.mp hx).1 (Finset.mem_singleton.mp this)
    subst hAeq
    fin_cases d
    · right; right; left; decide
    · right; right; right; left; decide
    · right; right; right; right; decide
    · right; left; decide

lemma dfin2_eq_01 (l : Fin 2) : l = 0 ∨ l = 1 := by fin_cases l <;> simp
lemma dfin3_eq_012 (l : Fin 3) : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp

lemma d4_sum_012 {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ k ∈ ({0, 1, 2} : Finset (Fin 4)), f k = f 0 + f 1 + f 2 := by
  simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]
lemma d4_sum_123 {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ k ∈ ({1, 2, 3} : Finset (Fin 4)), f k = f 1 + f 2 + f 3 := by
  simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]
lemma d4_sum_023 {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), f k = f 0 + f 2 + f 3 := by
  simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]
lemma d4_sum_013 {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ k ∈ ({0, 1, 3} : Finset (Fin 4)), f k = f 0 + f 1 + f 3 := by
  simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]

/-- The `1 ↔ 3` automorphism of `diamondGraph`. -/
def swap13 : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) (3 : Fin 4)

lemma swap13_preserves_diamond :
    ∀ e : Finset (Fin 4), e ∈ diamondGraph.edges ↔ e.map swap13.toEmbedding ∈ diamondGraph.edges := by
  intro e
  constructor
  · intro he
    simp only [diamondGraph, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro he
    have hmap : (e.map swap13.toEmbedding).map swap13.toEmbedding = e := by
      ext x; simp [swap13]
    rw [← hmap]
    simp only [diamondGraph, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with h | h | h | h | h <;> rw [h] <;> decide

end DiamondHelpers

/-! ### 3. Converses on `K_4 - e` at `(4, 3, 0)` -/

section DiamondConverses

/-- Helper: outer-edge cut bound `Re e ≥ 1` via `bipartition_cut_bound`. -/
private lemma diamond_outer_cut (sch : SecAggScheme diamondGraph 3 0)
    {R1 R2 : ℝ} {Re : ↥diamondGraph.edges → ℝ} (hach : sch.AchievesRates R1 R2 Re)
    (j : Fin 4) :
    1 ≤ Re (dEdge ⟨j.1, by omega⟩) := by
  have hLpos : (0 : ℝ) < sch.L := Nat.cast_pos.mpr sch.hL
  have hcut : ∀ (A P Q : Finset (Fin 4)), 3 ≤ A.card → P.Nonempty → Q.Nonempty →
      Disjoint P Q → P ∪ Q = A \ ∅ →
      (Finset.univ.filter fun e : ↥diamondGraph.edges =>
        Disjoint e.1 ∅ ∧ ¬Disjoint e.1 P ∧ ¬Disjoint e.1 Q) = {dEdge ⟨j.1, by omega⟩} →
      1 ≤ Re (dEdge ⟨j.1, by omega⟩) := by
    intro A P Q hA hP hQ hdisj hPQ hfilt
    have h1 := bipartition_cut_bound sch hach.1 ∅ (by simp) A hA P Q hP hQ hdisj hPQ
    rw [hfilt, Finset.sum_singleton] at h1
    have h2 := hach.2.2.2 (dEdge ⟨j.1, by omega⟩)
    rw [div_le_iff₀ hLpos] at h2
    have h3 : (sch.L : ℝ) ≤ Re (dEdge ⟨j.1, by omega⟩) * (sch.L : ℝ) := le_trans h1 h2
    nlinarith
  fin_cases j
  · exact hcut {0, 1, 2} {0} {1, 2} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hcut {0, 1, 2} {2} {0, 1} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hcut {0, 2, 3} {2} {0, 3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hcut {0, 2, 3} {0} {2, 3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Helper: for any singleton `{v}` and arbitrary conditioning variable `h`,
    `H2Cond (WSet {v}) h = H2Cond (W v) h`. -/
private lemma h2Cond_WSet_singleton {K U T : ℕ} {H : Hypergraph K} {β : Type*} [Fintype β] [DecidableEq β]
    (sch : SecAggScheme H U T) (v : Fin K) (h : sch.Omega → β) :
    H2Cond sch.dist (sch.WSet {v}) h = H2Cond sch.dist (sch.W v) h := by
  let g1 : (Fin sch.L → sch.F) → (↥({v} : Finset (Fin K)) → Fin sch.L → sch.F) := fun w _ => w
  let g2 : (↥({v} : Finset (Fin K)) → Fin sch.L → sch.F) → (Fin sch.L → sch.F) :=
    fun w => w ⟨v, Finset.mem_singleton_self v⟩
  have h1 : sch.WSet {v} = g1 ∘ sch.W v := by
    funext ω k; rcases k with ⟨k, hk⟩; obtain rfl := Finset.mem_singleton.mp hk; rfl
  have h2 : sch.W v = g2 ∘ sch.WSet {v} := rfl
  refine le_antisymm ?_ ?_
  · rw [h1]; exact H2Cond_comp_left_le sch.dist (sch.W v) g1 h
  · rw [h2]; exact H2Cond_comp_left_le sch.dist (sch.WSet {v}) g2 h

/-- Helper: for any singleton `{v}` and edge set `Eset`, conditioning on `(XSet {v}, D ∅, Z_{Eset})`
    is bounded by conditioning on `(X v, D ∅, Z_{Eset})`. -/
private lemma hqCond_singleton_le {K U T : ℕ} {H : Hypergraph K}
    (sch : SecAggScheme H U T) (v : Fin K) (Eset : Finset ↥H.edges) :
    HqCond sch.q sch.dist (sch.WSet {v})
      (fun ω => (sch.XSet {v} ω, sch.D ∅ ω, restrictTuple (fun e ω => sch.Z e ω) Eset ω)) ≤
    HqCond sch.q sch.dist (sch.W v)
      (fun ω => (sch.X v ω, sch.D ∅ ω, restrictTuple (fun e ω => sch.Z e ω) Eset ω)) := by
  classical
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  unfold HqCond
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hqpos)
  rw [h2Cond_WSet_singleton]
  let Zf := restrictTuple (fun e ω => sch.Z e ω) Eset
  let gXinv : (∀ k : ↥({v} : Finset (Fin K)), sch.XType k.1) → sch.XType v :=
    fun x => x ⟨v, Finset.mem_singleton_self v⟩
  have hfg : (fun ω => (sch.X v ω, sch.D ∅ ω, Zf ω)) =
      (fun t => (gXinv t.1, t.2.1, t.2.2)) ∘ (fun ω => (sch.XSet {v} ω, sch.D ∅ ω, Zf ω)) := rfl
  rw [hfg]
  exact H2Cond_comp_right_le sch.dist (sch.W v) (fun ω => (sch.XSet {v} ω, sch.D ∅ ω, Zf ω))
    (fun t => (gXinv t.1, t.2.1, t.2.2))

/-- Helper: outer-edge + chord + `R2` bound `Re e + Re e_{13} + R2 ≥ 2` via `thm_separator_smj_key`
    (Eq. (16)) + `keep_i_bound`. -/
private lemma diamond_outer_chord_bound (sch : SecAggScheme diamondGraph 3 0)
    {R1 R2 : ℝ} {Re : ↥diamondGraph.edges → ℝ} (hach : sch.AchievesRates R1 R2 Re)
    (j : Fin 4) :
    2 ≤ Re (dEdge ⟨j.1, by omega⟩) + Re (dEdge 4) + R2 := by
  have hLpos : (0 : ℝ) < sch.L := Nat.cast_pos.mpr sch.hL
  -- General helper: given cut-vertex `v ∈ {1, 3}`, dropout `d0 ∈ {3, 1}`, and `P 0 = {u0}`, `P 1 = {u1}`
  -- on `A = univ.erase d0` with `E0' = {e13}` and `J = {0}`, Eq. (16) gives
  -- `Re e + Re e13 ≥ 2 - (1/L) Hq(W_v | X_v, Z_e, Z_{13})`, and Keep-v on `A' = univ.erase u1`
  -- bounds `Hq(W_v | X_v, Z_e, Z_{13}) ≤ Hq(Y_v^{A'}) ≤ R2 * L`!
  have hcore : ∀ (v u0 u1 d0 : Fin 4),
      let A : Finset (Fin 4) := {u0, v, u1}
      let A' : Finset (Fin 4) := {u0, v, d0}
      3 ≤ A.card → A'.card = 3 →
      ({v} : Finset (Fin 4)) ⊆ A \ ∅ →
      (Finset.univ.biUnion (fun r : Fin 2 => if r = 0 then ({u0} : Finset (Fin 4)) else {u1})) = (A \ ∅) \ {v} →
      Disjoint ({u0} : Finset (Fin 4)) {u1} →
      (∀ e ∈ diamondGraph.edges, Disjoint e ∅ → ∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ →
        ¬Disjoint e (if r₁ = 0 then {u0} else {u1}) → Disjoint e (if r₂ = 0 then {u0} else {u1})) →
      (∀ e ∈ ({dEdge 4} : Finset ↥diamondGraph.edges), Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {v} ∧
        ∀ r : Fin 2, Disjoint e.1 (if r = 0 then {u0} else {u1})) →
      (({dEdge 4} : Finset ↥diamondGraph.edges) ∪
        ({(0 : Fin 2)} : Finset (Fin 2)).biUnion (fun r =>
          (Finset.univ.filter fun e : ↥diamondGraph.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {v}).filter
            (fun e => ¬Disjoint e.1 (if r = 0 then {u0} else {u1})))) =
        {dEdge ⟨j.1, by omega⟩, dEdge 4} →
      ((Finset.univ.filter fun e : ↥diamondGraph.edges => Disjoint e.1 ∅ ∧ v ∈ e.1) \
       ((Finset.univ.filter fun e : ↥diamondGraph.edges => Disjoint e.1 ∅ ∧ v ∈ e.1).filter
          fun e => e.1 ∩ A' = {v})) =
        {dEdge ⟨j.1, by omega⟩, dEdge 4} →
      insert v (∅ : Finset (Fin 4)) ⊆ A' →
      2 ≤ Re (dEdge ⟨j.1, by omega⟩) + Re (dEdge 4) + R2 := by
    intro v u0 u1 d0 A A' hA hA' hSsub hPunion hdisj01 hnoCross hE0' hEJ_eq hKeep_eq hvA'
    let P : Fin 2 → Finset (Fin 4) := fun r => if r = 0 then {u0} else {u1}
    have hPne : ∀ r : Fin 2, (P r).Nonempty := fun r => by fin_cases r <;> simp [P]
    have hPdisj : ∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ → Disjoint (P r₁) (P r₂) := by
      intro r₁ r₂ hne; fin_cases r₁ <;> fin_cases r₂
      · exact absurd rfl hne
      · simpa [P] using hdisj01
      · simpa [P] using hdisj01.symm
      · exact absurd rfl hne
    have hsmj := thm_separator_smj_key sch hach.1 hach A ∅ {v} hA (by simp) hSsub (by simp)
      (by omega : 2 ≤ 2) P hPne hPdisj hPunion hnoCross {0} (by simp) (by decide) {dEdge 4} hE0'
    dsimp only at hsmj
    have hne_e4 : dEdge ⟨j.1, by omega⟩ ≠ dEdge 4 := fun h => by
      have := dEdge_bij.1 h; have := congrArg Fin.val this; dsimp at this; omega
    rw [hEJ_eq, Finset.sum_pair hne_e4] at hsmj
    -- Upper bound `HqCond (WSet {v}) (XSet {v}, D ∅, Z_{e, e13}) ≤ R2 * L` via `keep_i_bound` on `A'`!
    have hkeep := sch.keep_i_bound hach.1.1 ∅ v (by simp) A' hA' hvA'
    dsimp only at hkeep
    rw [hKeep_eq] at hkeep
    -- Connect `HqCond (WSet {v}) (XSet {v}, D ∅, Z_{EJ'})` to `HqCond (W v) (X v, D ∅, Z_{EJ'})`:
    have hcond_le := hqCond_singleton_le sch v {dEdge ⟨j.1, by omega⟩, dEdge 4}
    have hY_le : Hq sch.q sch.dist (sch.Y A' (le_of_eq hA'.symm) v (hvA' (Finset.mem_insert_self v ∅))) ≤ R2 * (sch.L : ℝ) :=
      (div_le_iff₀ hLpos).mp (hach.2.2.1 A' (le_of_eq hA'.symm) v (hvA' (Finset.mem_insert_self v ∅)))
    have h1 : (1 / (sch.L : ℝ)) * HqCond sch.q sch.dist (sch.WSet {v})
        (fun ω => (sch.XSet {v} ω, sch.D ∅ ω,
          restrictTuple (fun e ω => sch.Z e ω) {dEdge ⟨j.1, by omega⟩, dEdge 4} ω)) ≤ R2 := by
      have hle : HqCond sch.q sch.dist (sch.WSet {v})
          (fun ω => (sch.XSet {v} ω, sch.D ∅ ω,
            restrictTuple (fun e ω => sch.Z e ω) {dEdge ⟨j.1, by omega⟩, dEdge 4} ω)) ≤ R2 * (sch.L : ℝ) :=
        le_trans hcond_le (le_trans hkeep hY_le)
      calc (1 / (sch.L : ℝ)) * _ ≤ (1 / (sch.L : ℝ)) * (R2 * (sch.L : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = R2 := by field_simp [ne_of_gt hLpos]
    have hcard : ((({v} : Finset (Fin 4)).card + ({(0 : Fin 2)} : Finset (Fin 2)).card : ℕ) : ℝ) = 2 := by norm_num
    rw [hcard] at hsmj
    linarith
  have hfin_ext : ∀ (S1 S2 : Finset ↥diamondGraph.edges),
      (∀ i : Fin 5, dEdge i ∈ S1 ↔ dEdge i ∈ S2) → S1 = S2 := by
    intro S1 S2 h; ext e; obtain ⟨i, rfl⟩ := dEdge_bij.2 e; exact h i
  fin_cases j
  · exact hcore 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro e he; simp only [diamondGraph, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by intro e he; rw [Finset.mem_singleton.mp he]; decide)
      (hfin_ext _ _ (fun i => by simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert, Finset.mem_univ, true_and, exists_eq_left]; fin_cases i <;> decide))
      (hfin_ext _ _ (fun i => by simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert, Finset.mem_univ, true_and]; fin_cases i <;> decide)) (by decide)
  · exact hcore 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro e he; simp only [diamondGraph, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by intro e he; rw [Finset.mem_singleton.mp he]; decide)
      (hfin_ext _ _ (fun i => by simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert, Finset.mem_univ, true_and, exists_eq_left]; fin_cases i <;> decide))
      (hfin_ext _ _ (fun i => by simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert, Finset.mem_univ, true_and]; fin_cases i <;> decide)) (by decide)
  · exact hcore 3 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro e he; simp only [diamondGraph, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by intro e he; rw [Finset.mem_singleton.mp he]; decide)
      (hfin_ext _ _ (fun i => by simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert, Finset.mem_univ, true_and, exists_eq_left]; fin_cases i <;> decide))
      (hfin_ext _ _ (fun i => by simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert, Finset.mem_univ, true_and]; fin_cases i <;> decide)) (by decide)
  · exact hcore 3 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro e he; simp only [diamondGraph, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by intro e he; rw [Finset.mem_singleton.mp he]; decide)
      (hfin_ext _ _ (fun i => by simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert, Finset.mem_univ, true_and, exists_eq_left]; fin_cases i <;> decide))
      (hfin_ext _ _ (fun i => by simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert, Finset.mem_univ, true_and]; fin_cases i <;> decide)) (by decide)

/-- All converses of Theorem 9 Part 2 on `K_4 - e` at `(4, 3, 0)`. -/
theorem diamond_converses (sch : SecAggScheme diamondGraph 3 0)
    {R1 R2 : ℝ} {Re : ↥diamondGraph.edges → ℝ} (hach : sch.AchievesRates R1 R2 Re) :
    1 ≤ R1 ∧ (1 : ℝ) / 3 ≤ R2 ∧ 2 ≤ R1 + 2 * R2 ∧
    ∀ j : Fin 4, 1 ≤ Re (dEdge ⟨j.1, by omega⟩) ∧
      2 ≤ Re (dEdge ⟨j.1, by omega⟩) + Re (dEdge 4) + R2 := by
  have huniv := sch.lem_prelim_universal_bounds hach (by omega) (by omega) (by omega)
  have hdeg := thm_separator_graph_degree_tradeoff diamondGraph_is_graph (by omega) (by omega)
    sch hach (0 : Fin 4) ∅ (by simp) (by simp) (by decide)
  have hδ : ((Finset.univ.filter fun e : ↥diamondGraph.edges => Disjoint e.1 ∅ ∧ (0 : Fin 4) ∈ e.1).card : ℝ) = 2 := by
    have : (Finset.univ.filter fun e : ↥diamondGraph.edges => Disjoint e.1 ∅ ∧ (0 : Fin 4) ∈ e.1).card = 2 := by decide
    exact_mod_cast this
  dsimp only at hdeg
  rw [hδ] at hdeg
  have hR2 : (1 : ℝ) / 3 ≤ R2 := by simpa using huniv.2.1
  have hdeg' : 2 ≤ R1 + 2 * R2 := by norm_num at hdeg; linarith
  refine ⟨huniv.1, hR2, hdeg', fun j =>
    ⟨diamond_outer_cut sch hach j, diamond_outer_chord_bound sch hach j⟩⟩

end DiamondConverses

/-! ### 4. Exact Corner 1 `(1, 1/2)` with `R_e = 1` on `K_4 - e` Over Every Finite Field `F` -/

section DiamondCorner1

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- Round-1 encoder of `K_4 - e` Corner 1 (`L = 2`, `xDim = 2`, `keyDim = 2`).
    Keys: `e01:(a0, u01)`, `e12:(b1, u12)`, `e23:(c2, u23)`, `e03:(d0, u03)`, `e13:(s13, s'13)`. -/
def dC1_enc1 (k : Fin 4) (w : Fin 2 → F)
    (z : ∀ e : {e : ↥diamondGraph.edges // k ∈ e.1}, Fin 2 → F) : Fin 2 → F :=
  match k with
  | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3; ![w 0 + e0 0, w 1 + e3 0]
  | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
              ![w 0 + (e0 1 - e0 0) + e4 0, w 1 + e1 0 + e4 0]
  | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2; ![w 0 + e2 0, w 1 + (e1 1 - e1 0)]
  | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
              ![w 0 + (e2 1 - e2 0) + e4 1, w 1 + (e3 1 - e3 0) + e4 1]

/-- Round-2 encoder of `K_4 - e` Corner 1 (`yDim = 1`). -/
def dC1_enc2 (A : Finset (Fin 4)) (_hA : 3 ≤ A.card) (k : Fin 4) (_hk : k ∈ A)
    (_w : Fin 2 → F) (z : ∀ e : {e : ↥diamondGraph.edges // k ∈ e.1}, Fin 2 → F) : Fin 1 → F :=
  match dCase A with
  | 0 => -- `[4]`
    match k with
    | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3; ![e3 1 - e0 1]
    | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
                ![e0 1 + e1 1 + e4 0 + e4 1]
    | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2; ![e2 1 - e1 1]
    | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
                ![-e2 1 - e3 1 - e4 0 - e4 1]
  | 1 => -- `{0, 1, 2}`
    match k with
    | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3; ![e3 0 - e0 1]
    | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
                ![e0 1 + e1 1 + e4 0]
    | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2; ![e2 0 - e1 1]
    | ⟨3, _⟩ => ![0]
  | 2 => -- `{1, 2, 3}` (0 ↔ 2 mirror of `{0, 1, 3}`)
    match k with
    | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
                ![(e0 1 - e0 0) - e1 1 + e4 0 + e4 1]
    | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2; ![e1 1 + e2 1]
    | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
                ![(e3 1 - e3 0) - e2 1 + e4 0 + e4 1]
    | ⟨0, _⟩ => ![0]
  | 3 => -- `{0, 2, 3}` (1 ↔ 3 mirror of `{0, 1, 2}`)
    match k with
    | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3; ![e0 0 - e3 1]
    | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2; ![(e1 1 - e1 0) - e2 1]
    | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
                ![e3 1 + e2 1 + e4 1]
    | ⟨1, _⟩ => ![0]
  | 4 => -- `{0, 1, 3}`
    match k with
    | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3; ![e0 1 + e3 1]
    | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
                ![e1 0 - e0 1 + e4 0 + e4 1]
    | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
                ![(e2 1 - e2 0) - e3 1 + e4 0 + e4 1]
    | ⟨2, _⟩ => ![0]

abbrev diamondCorner1 : LinearSecAgg F diamondGraph 3 0 where
  L := 2
  hL := by omega
  keyDim := fun _ => 2
  xDim := fun _ => 2
  yDim := fun _ _ _ => 1
  enc1 := dC1_enc1 F
  enc2 := dC1_enc2 F
  enc1_add := by
    intro k w₁ w₂ z₁ z₂; funext l
    fin_cases k <;> fin_cases l <;> simp [dC1_enc1, getDK, Pi.add_apply] <;> ring
  enc2_add := by
    intro A hA k hk w₁ w₂ z₁ z₂; funext l
    simp only [dC1_enc2]; generalize dCase A = c
    fin_cases c <;> fin_cases k <;> fin_cases l <;> simp [getDK, Pi.add_apply] <;> ring

lemma diamondCorner1_dec :
    ∀ (U1 U2 : Finset (Fin 4)) (hU1 : 3 ≤ U1.card) (hsub : U2 ⊆ U1), 3 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin 2 → F) × (∀ k : ↥U2, Fin 1 → F)) → (Fin 2 → F),
        ∀ ω : (diamondCorner1 F).toSecAggScheme.Omega,
          dec ((diamondCorner1 F).toSecAggScheme.XSet U1 ω, (diamondCorner1 F).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (diamondCorner1 F).toSecAggScheme.Sigma U1 ω := by
  intro U1 U2 hU1 hsub hU2
  rcases d4_survivor_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl
  · have hYrec : ∀ (p : ∀ k : ↥U2, Fin 1 → F), ∃ Yfull : Fin 4 → Fin 1 → F,
        ∀ ω : (diamondCorner1 F).toSecAggScheme.Omega,
          p = (diamondCorner1 F).toSecAggScheme.YSet Finset.univ U2 hU1 hsub ω →
          ∀ k : Fin 4, Yfull k = (diamondCorner1 F).toSecAggScheme.Y Finset.univ hU1 k (Finset.mem_univ k) ω := by
      intro p
      rcases d4_survivor_cases U2 hU2 with rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun k => p ⟨k, Finset.mem_univ k⟩, fun ω hp k => ?_⟩; subst hp; rfl
      · refine ⟨fun k => if h : k ∈ ({0, 1, 2} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨0, by decide⟩ + p ⟨1, by decide⟩ + p ⟨2, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · rfl
        · rfl
        · rfl
        · funext l; fin_cases l; simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, diamondCorner1, dC1_enc2, getDK, SecAggScheme.ZUser, SecAggScheme.Z]; ring
      · refine ⟨fun k => if h : k ∈ ({1, 2, 3} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨1, by decide⟩ + p ⟨2, by decide⟩ + p ⟨3, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · funext l; fin_cases l; simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, diamondCorner1, dC1_enc2, getDK, SecAggScheme.ZUser, SecAggScheme.Z]; ring
        · rfl
        · rfl
        · rfl
      · refine ⟨fun k => if h : k ∈ ({0, 2, 3} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨0, by decide⟩ + p ⟨2, by decide⟩ + p ⟨3, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · rfl
        · funext l; fin_cases l; simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, diamondCorner1, dC1_enc2, getDK, SecAggScheme.ZUser, SecAggScheme.Z]; ring
        · rfl
        · rfl
      · refine ⟨fun k => if h : k ∈ ({0, 1, 3} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨0, by decide⟩ + p ⟨1, by decide⟩ + p ⟨3, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · rfl
        · rfl
        · funext l; fin_cases l; simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, diamondCorner1, dC1_enc2, getDK, SecAggScheme.ZUser, SecAggScheme.Z]; ring
        · rfl
    choose Yfull hYfull using hYrec
    refine ⟨fun p =>
      let X := p.1; let Y := Yfull p.2
      ![(X ⟨0, by decide⟩ 0 + X ⟨1, by decide⟩ 0 + X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 0) - (Y 1 0 + Y 2 0),
        (X ⟨0, by decide⟩ 1 + X ⟨1, by decide⟩ 1 + X ⟨2, by decide⟩ 1 + X ⟨3, by decide⟩ 1) - (Y 0 0 + Y 1 0)], fun ω => ?_⟩
    funext l
    have hY := hYfull ((diamondCorner1 F).toSecAggScheme.YSet Finset.univ U2 hU1 hsub ω) ω rfl
    change _ = ∑ k : Fin 4, (ω (Sum.inl k) : Fin 2 → F) l
    rw [Fin.sum_univ_four]
    dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
    rw [hY 0, hY 1, hY 2]
    rcases dfin2_eq_01 l with rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.X, SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme,
        diamondCorner1, dC1_enc1, dC1_enc2, getDK] <;> abel
  · have hEq : U2 = ({0, 1, 2} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨0, by decide⟩ 0 + p.1 ⟨1, by decide⟩ 0 + p.1 ⟨2, by decide⟩ 0) - (p.2 ⟨1, by decide⟩ 0 + p.2 ⟨2, by decide⟩ 0),
        (p.1 ⟨0, by decide⟩ 1 + p.1 ⟨1, by decide⟩ 1 + p.1 ⟨2, by decide⟩ 1) - (p.2 ⟨0, by decide⟩ 0 + p.2 ⟨1, by decide⟩ 0)], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({0, 1, 2} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 2 → F) l; rw [d4_sum_012]
    rcases dfin2_eq_01 l with rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet, SecAggScheme.Y, SecAggScheme.ZUser,
        SecAggScheme.Z, LinearSecAgg.toSecAggScheme, diamondCorner1, dC1_enc1, dC1_enc2, getDK] <;> abel
  · have hEq : U2 = ({1, 2, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨1, by decide⟩ 0 + p.1 ⟨2, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0) - (p.2 ⟨1, by decide⟩ 0 + p.2 ⟨2, by decide⟩ 0),
        (p.1 ⟨1, by decide⟩ 1 + p.1 ⟨2, by decide⟩ 1 + p.1 ⟨3, by decide⟩ 1) - (p.2 ⟨2, by decide⟩ 0 + p.2 ⟨3, by decide⟩ 0)], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({1, 2, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 2 → F) l; rw [d4_sum_123]
    rcases dfin2_eq_01 l with rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet, SecAggScheme.Y, SecAggScheme.ZUser,
        SecAggScheme.Z, LinearSecAgg.toSecAggScheme, diamondCorner1, dC1_enc1, dC1_enc2, getDK] <;> abel
  · have hEq : U2 = ({0, 2, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨0, by decide⟩ 0 + p.1 ⟨2, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0) - (p.2 ⟨0, by decide⟩ 0 + p.2 ⟨3, by decide⟩ 0),
        (p.1 ⟨0, by decide⟩ 1 + p.1 ⟨2, by decide⟩ 1 + p.1 ⟨3, by decide⟩ 1) - (p.2 ⟨2, by decide⟩ 0 + p.2 ⟨3, by decide⟩ 0)], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 2 → F) l; rw [d4_sum_023]
    rcases dfin2_eq_01 l with rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet, SecAggScheme.Y, SecAggScheme.ZUser,
        SecAggScheme.Z, LinearSecAgg.toSecAggScheme, diamondCorner1, dC1_enc1, dC1_enc2, getDK] <;> abel
  · have hEq : U2 = ({0, 1, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨0, by decide⟩ 0 + p.1 ⟨1, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0) - (p.2 ⟨0, by decide⟩ 0 + p.2 ⟨3, by decide⟩ 0),
        (p.1 ⟨0, by decide⟩ 1 + p.1 ⟨1, by decide⟩ 1 + p.1 ⟨3, by decide⟩ 1) - (p.2 ⟨0, by decide⟩ 0 + p.2 ⟨1, by decide⟩ 0)], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({0, 1, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 2 → F) l; rw [d4_sum_013]
    rcases dfin2_eq_01 l with rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet, SecAggScheme.Y, SecAggScheme.ZUser,
        SecAggScheme.Z, LinearSecAgg.toSecAggScheme, diamondCorner1, dC1_enc1, dC1_enc2, getDK] <;> abel

lemma diamondCorner1_keyShift :
    ∀ (U1 C : Finset (Fin 4)) (hU1 : 3 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin 4 → Fin 2 → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin 2, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : ↥diamondGraph.edges, Fin 2 → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin 4, (diamondCorner1 F).enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin 4, ∀ hk : k ∈ U1, (diamondCorner1 F).enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0) := by
  intro U1 C hU1 hCT Δw _ hSum
  have hC : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCT)
  subst hC; simp only [Finset.sdiff_empty] at hSum
  let mkZ (s13 s'13 : F) : ∀ e : ↥diamondGraph.edges, Fin 2 → F :=
    mkDZ (d := fun _ => 2)
      ![-Δw 0 0, -Δw 0 0 - Δw 1 0 - s13]
      ![-Δw 1 1 - s13, -Δw 1 1 - Δw 2 1 - s13]
      ![-Δw 2 0, -Δw 2 0 - Δw 3 0 - s'13]
      ![-Δw 0 1, -Δw 0 1 - Δw 3 1 - s'13]
      ![s13, s'13]
  have henc1 : ∀ s13 s'13 k, (diamondCorner1 F).enc1 k (Δw k) (fun e => mkZ s13 s'13 e.1) = 0 := by
    intro s13 s'13 k; funext l
    fin_cases k <;> fin_cases l <;>
      simp [diamondCorner1, dC1_enc1, getDK, mkZ, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4] <;> ring
  rcases d4_survivor_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl
  · have hs0 := hSum 0; have hs1 := hSum 1; simp only [Fin.sum_univ_four] at hs0 hs1
    have h30 : Δw 3 0 = -(Δw 0 0 + Δw 1 0 + Δw 2 0) := by linear_combination hs0
    have h31 : Δw 3 1 = -(Δw 0 1 + Δw 1 1 + Δw 2 1) := by linear_combination hs1
    refine ⟨mkZ 0 ((Δw 0 0 + Δw 1 0) - (Δw 0 1 + Δw 3 1)), fun _ h => absurd (Finset.disjoint_empty_right _) h,
      henc1 _ _, fun k _ => ?_⟩
    funext l; fin_cases k <;> fin_cases l <;>
      simp [diamondCorner1, dC1_enc2, getDK, mkZ, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, h30, h31] <;> ring
  · have hs0 := hSum 0; have hs1 := hSum 1; rw [d4_sum_012] at hs0 hs1
    have h20 : Δw 2 0 = -(Δw 0 0 + Δw 1 0) := by linear_combination hs0
    have h21 : Δw 2 1 = -(Δw 0 1 + Δw 1 1) := by linear_combination hs1
    refine ⟨mkZ (Δw 0 1 - Δw 0 0 - Δw 1 0) 0, fun _ h => absurd (Finset.disjoint_empty_right _) h,
      henc1 _ _, fun k hk => ?_⟩
    funext l; fin_cases k <;> try (exfalso; revert hk; decide)
    all_goals fin_cases l <;>
      simp [diamondCorner1, dC1_enc2, getDK, mkZ, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, h20, h21] <;> ring
  · have hs0 := hSum 0; have hs1 := hSum 1; rw [d4_sum_123] at hs0 hs1
    have h30 : Δw 3 0 = -(Δw 1 0 + Δw 2 0) := by linear_combination hs0
    have h31 : Δw 3 1 = -(Δw 1 1 + Δw 2 1) := by linear_combination hs1
    refine ⟨mkZ (-(Δw 1 1 + Δw 2 1 + Δw 2 0 + Δw 3 0)) 0, fun _ h => absurd (Finset.disjoint_empty_right _) h,
      henc1 _ _, fun k hk => ?_⟩
    funext l; fin_cases k <;> try (exfalso; revert hk; decide)
    all_goals fin_cases l <;>
      simp [diamondCorner1, dC1_enc2, getDK, mkZ, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, h30, h31] <;> ring
  · have hs0 := hSum 0; have hs1 := hSum 1; rw [d4_sum_023] at hs0 hs1
    have h30 : Δw 3 0 = -(Δw 0 0 + Δw 2 0) := by linear_combination hs0
    have h31 : Δw 3 1 = -(Δw 0 1 + Δw 2 1) := by linear_combination hs1
    refine ⟨mkZ 0 (Δw 0 0 - Δw 0 1 - Δw 3 1), fun _ h => absurd (Finset.disjoint_empty_right _) h,
      henc1 _ _, fun k hk => ?_⟩
    funext l; fin_cases k <;> try (exfalso; revert hk; decide)
    all_goals fin_cases l <;>
      simp [diamondCorner1, dC1_enc2, getDK, mkZ, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, h30, h31] <;> ring
  · have hs0 := hSum 0; have hs1 := hSum 1; rw [d4_sum_013] at hs0 hs1
    have h30 : Δw 3 0 = -(Δw 0 0 + Δw 1 0) := by linear_combination hs0
    have h31 : Δw 3 1 = -(Δw 0 1 + Δw 1 1) := by linear_combination hs1
    refine ⟨mkZ (-(Δw 0 0 + Δw 1 0 + Δw 0 1 + Δw 3 1)) 0, fun _ h => absurd (Finset.disjoint_empty_right _) h,
      henc1 _ _, fun k hk => ?_⟩
    funext l; fin_cases k <;> try (exfalso; revert hk; decide)
    all_goals fin_cases l <;>
      simp [diamondCorner1, dC1_enc2, getDK, mkZ, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, h30, h31] <;> ring

end DiamondCorner1

/-! ### 5. Corner 2 `(4, 4, 4, 5)` (`L = 3`, `char ≠ 2`) and Time-Shared `(3/2, 1/3)` (`L = 6`) -/

section DiamondCorner2CharNe2

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [NeZero (2 : F)]

@[simp] private lemma vec4_3' {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
@[simp] private lemma vec5_3' {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 3 = d := rfl
@[simp] private lemma vec5_4' {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 4 = e := rfl

/-- Key dimensions `(3, 3, 4, 4, 3)` on `(e01, e12, e23, e03, e13)` for `(4, 4, 4, 5)`.
    We pad to a uniform `Fin 4 → F` per edge (unused coordinate ignored) to avoid dependent casts! -/
def dC2_enc1 (k : Fin 4) (w : Fin 3 → F)
    (z : ∀ e : {e : ↥diamondGraph.edges // k ∈ e.1}, Fin 4 → F) : Fin (if k = 3 then 5 else 4) → F :=
  let w3 := -(w 0 + w 1 + w 2)
  match k with
  | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3
              ![w 1 + e0 0, w 2 + e0 1, w3 + e3 0, w 2 + e3 1]
  | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
              ![w 0 - e1 1 + e0 2, w 2 - e0 1 + e1 2, w3 + e4 0, w 0 + e0 2 + e0 1 + e4 2]
  | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2
              ![w 1 + e1 0, w 0 + e1 1, w3 + e2 0, w 0 + e2 1]
  | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
              ![w 0 - e2 1 + e3 2, w 2 - e3 1 + e2 2, w 1 + e4 1, w 0 + e3 3 - e4 2, w 2 + e2 3 - e4 2]

def dC2_enc2 (A : Finset (Fin 4)) (_hA : 3 ≤ A.card) (k : Fin 4) (_hk : k ∈ A)
    (_w : Fin 3 → F) (z : ∀ e : {e : ↥diamondGraph.edges // k ∈ e.1}, Fin 4 → F) : Fin 1 → F :=
  match dCase A with
  | 0 => -- `[4]`
    match k with
    | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3
                let m0 := -e0 0 - e0 1 - e3 0
                ![m0 + (2 : F)⁻¹ * (2 * e0 2 + e0 1 + e3 2 + e3 3)]
    | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
                let m1 := e1 1 - e0 2 + e0 1 - e1 2 - e4 0
                ![e0 0 + m1 + e1 0 + e4 1]
    | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2
                let m2 := -e1 0 - e1 1 - e2 0
                ![m2 + (2 : F)⁻¹ * (2 * e1 2 + e1 1 + e2 2 + e2 3)]
    | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
                let m3 := e2 1 - e3 2 + e3 1 - e2 2 - e4 1
                ![e3 0 + e4 0 + e2 0 + m3]
  | 1 => -- `{0, 1, 2}`
    match k with
    | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3; ![-e0 0 - e0 1 - e3 0 + e0 2]
    | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
                ![e0 0 + (e1 1 - e0 2 + e0 1 - e1 2 - e4 0) + e1 0]
    | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2; ![e1 2 - e1 0 - e1 1 - e2 0]
    | ⟨3, _⟩ => ![0]
  | 2 => -- `{1, 2, 3}`
    match k with
    | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
                ![(e1 1 - e0 2 + e0 1 - e1 2 - e4 0) + e1 0 + e4 1]
    | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2
                ![e1 2 + e1 1 + (-e1 0 - e1 1 - e2 0) + e2 3]
    | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
                ![e4 0 + e2 0 + (e2 1 - e3 2 + e3 1 - e2 2 - e4 1)]
    | ⟨0, _⟩ => ![0]
  | 3 => -- `{0, 2, 3}`
    match k with
    | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3; ![-e0 0 - e0 1 - e3 0 + e3 2]
    | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2; ![-e1 0 - e1 1 - e2 0 + e2 2]
    | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
                ![e3 0 + e2 0 + (e2 1 - e3 2 + e3 1 - e2 2 - e4 1)]
    | ⟨1, _⟩ => ![0]
  | 4 => -- `{0, 1, 3}`
    match k with
    | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3
                ![-e0 0 - e0 1 - e3 0 + e0 2 + e0 1 + e3 3]
    | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
                ![e0 0 + (e1 1 - e0 2 + e0 1 - e1 2 - e4 0) + e4 1]
    | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
                ![e3 0 + e4 0 + (e2 1 - e3 2 + e3 1 - e2 2 - e4 1)]
    | ⟨2, _⟩ => ![0]

abbrev diamondCorner2_4445 : LinearSecAgg F diamondGraph 3 0 where
  L := 3
  hL := by omega
  keyDim := fun _ => 4
  xDim := fun k => if k = 3 then 5 else 4
  yDim := fun _ _ _ => 1
  enc1 := dC2_enc1 F
  enc2 := dC2_enc2 F
  enc1_add := by
    intro k w₁ w₂ z₁ z₂; funext l
    fin_cases k <;> fin_cases l <;> simp [dC2_enc1, getDK, Pi.add_apply] <;> ring
  enc2_add := by
    intro A hA k hk w₁ w₂ z₁ z₂; funext l
    simp only [dC2_enc2]; generalize dCase A = c
    fin_cases c <;> fin_cases k <;> fin_cases l <;> simp [getDK, Pi.add_apply] <;> ring

lemma diamondCorner2_4445_dec :
    ∀ (U1 U2 : Finset (Fin 4)) (hU1 : 3 ≤ U1.card) (hsub : U2 ⊆ U1), 3 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin (if k.1 = 3 then 5 else 4) → F) × (∀ k : ↥U2, Fin 1 → F)) → (Fin 3 → F),
        ∀ ω : (diamondCorner2_4445 F).toSecAggScheme.Omega,
          dec ((diamondCorner2_4445 F).toSecAggScheme.XSet U1 ω, (diamondCorner2_4445 F).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (diamondCorner2_4445 F).toSecAggScheme.Sigma U1 ω := by
  intro U1 U2 hU1 hsub hU2
  have h2ne : (2 : F) ≠ 0 := NeZero.ne 2
  rcases d4_survivor_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl
  · -- `U1 = Finset.univ`: note `Y0 + Y1 + Y2 + Y3 = -(s0 + s1 + s2)`? No: `Y0 + Y1 + Y2 + Y3` is
    -- determined by `X_{[4]}`! Specifically, `Y0 + Y1 + Y2 + Y3 = ...`!
    -- Wait: let's compute `s0, s1, s2` directly from `X` and `Y_k`:
    -- Let `B0 := X0[0]+X0[1]+X0[2] = -w00 - m0`, `B1 := X1[0]+X1[1]+X1[2] = -w11 - m1`,
    -- `B2 := X2[0]+X2[1]+X2[2] = -w22 - m2`, `B3 := X3[0]+X3[1]+X3[2] = -w33 - m3`.
    -- Notice:
    -- `S0 := X1[0]+X2[1]+(X3[0]+X2[3])+(X1[3]+X3[3])`? Let's check exact linear combinations:
    -- `X0[0]+X2[0]+X3[2] - B1 = (w01+w21+w31+w11) + (a0+b2+s31+m1) = Σ w_1 + Y1`!
    -- `X0[2]+X1[2]+X2[2] - B3 = (w03+w13+w23+w33) + (d0+s13+c2+m3) = -(Σ w_0 + Σ w_1 + Σ w_2) + Y3`!
    -- `2^{-1}*(2*(X1[0]+X2[1]) + (X1[3]+X3[3]) + (X3[0]+X2[3]) - X0[1]) - B0`? Let's check!
    -- `2*(X1[0]+X2[1]) + (X1[3]+X3[3]) + (X3[0]+X2[3]) - X0[1]` has:
    --   `w`: `2(w10+w20) + (w10+w30) + (w30+w20) - w02`? No, `+ X0[1]` has `+a'0`, wait:
    --   `2*(X1[0]+X2[1]) = 2*w10 + 2*w20 + 2*q01`
    --   `X1[3]+X3[3] = w10 + w30 + q01 + a'0 + q'03`
    --   `X3[0]+X2[3] = w30 + w20 + q03`
    --   Wait: `X1[0]+X2[1] = w10+w20+q01`, so `(X1[0]+X2[1]) + (X1[3]+X3[3]) + (X3[0]+X2[3]) = 2*w10 + 2*w20 + 2*w30 + 2*q01 + a'0 + q03 + q'03`!
    --   Multiply by `2^{-1}` and add `B0 + Y0`:
    --   `2^{-1} * ((X1[0]+X2[1]) + (X1[3]+X3[3]) + (X3[0]+X2[3])) - (B0 + Y0)`
    --   `= (w10 + w20 + w30 + w00) + 2^{-1}*(2*q01+a'0+q03+q'03) - (-m0 + m0 + 2^{-1}*(2*q01+a'0+q03+q'03)) = Σ w_0`!!
    --   AND symmetrically for `Σ w_2`:
    --   `X1[1]+X0[1] = w12+w02+r12`
    --   `X3[4]+X1[3]-X1[0]+X2[1] = w32 + r'23 + a'0 + b'2`? Wait:
    --   `X1[1]+X0[1] + X3[1]+X0[3] + (X3[4]+X1[3]-X1[0]) + (X1[1]+X0[1])`? Let's check `2*r12 + b'2 + r23 + r'23`:
    --   `X1[1]+X0[1] = w12+w02+r12`
    --   `X3[1]+X0[3] = w32+w02+r23`
    --   `X3[4] + X1[3] - X1[0] = (w32 + r'23 - t13) + (w10 + q01 + a'0 + t13) - (w10 - b'2 + q01) = w32 + r'23 + a'0 + b'2`
    --   Subtract `(X0[1] - X1[1])`? Wait: `X1[1] = w12 - a'0 + r12`!
    --   So `(X3[4] + X1[3] - X1[0]) + X1[1] = w32 + w12 + r'23 + b'2 + r12`!!
    --   Add `(X1[1]+X0[1]) + (X3[1]+X0[3])` = `2*w12 + 2*w02 + 2*w32 + 2*r12 + b'2 + r23 + r'23`!!
    --   Multiply by `2^{-1}` and subtract `(B2 + Y2)` = `w02 + w12 + w22 + w32 = Σ w_2`!!
    --   AND notice: `Σ w_0 + Σ w_1 + Σ w_2 + (-(Σ w_0 + Σ w_1 + Σ w_2)) = 0`!
    --   So ANY 3 of `{Y0, Y1, Y2, Y3}` recover 3 of `{Σ w_0, Σ w_1, Σ w_2, -(Σ w_0 + Σ w_1 + Σ w_2)}`,
    --   which recovers ALL THREE `{Σ w_0, Σ w_1, Σ w_2}`!!
    let f0 (X : ∀ k : ↥(Finset.univ : Finset (Fin 4)), Fin (if k.1 = 3 then 5 else 4) → F) (y0 : F) : F :=
      (2 : F)⁻¹ * ((X ⟨1, by decide⟩ 0 + X ⟨2, by decide⟩ 1) + (X ⟨1, by decide⟩ 3 + X ⟨3, by decide⟩ 3) +
        (X ⟨3, by decide⟩ 0 + X ⟨2, by decide⟩ 3)) - ((X ⟨0, by decide⟩ 0 + X ⟨0, by decide⟩ 1 + X ⟨0, by decide⟩ 2) + y0)
    let f1 (X : ∀ k : ↥(Finset.univ : Finset (Fin 4)), Fin (if k.1 = 3 then 5 else 4) → F) (y1 : F) : F :=
      (X ⟨0, by decide⟩ 0 + X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 2) -
        ((X ⟨1, by decide⟩ 0 + X ⟨1, by decide⟩ 1 + X ⟨1, by decide⟩ 2) + y1)
    let f2 (X : ∀ k : ↥(Finset.univ : Finset (Fin 4)), Fin (if k.1 = 3 then 5 else 4) → F) (y2 : F) : F :=
      (2 : F)⁻¹ * ((X ⟨1, by decide⟩ 1 + X ⟨0, by decide⟩ 1) + (X ⟨3, by decide⟩ 1 + X ⟨0, by decide⟩ 3) +
        (X ⟨3, by decide⟩ 4 + X ⟨1, by decide⟩ 3 - X ⟨1, by decide⟩ 0 + X ⟨1, by decide⟩ 1)) -
        ((X ⟨2, by decide⟩ 0 + X ⟨2, by decide⟩ 1 + X ⟨2, by decide⟩ 2) + y2)
    let f3 (X : ∀ k : ↥(Finset.univ : Finset (Fin 4)), Fin (if k.1 = 3 then 5 else 4) → F) (y3 : F) : F :=
      (X ⟨0, by decide⟩ 2 + X ⟨1, by decide⟩ 2 + X ⟨2, by decide⟩ 2) -
        ((X ⟨3, by decide⟩ 0 + X ⟨3, by decide⟩ 1 + X ⟨3, by decide⟩ 2) + y3)
    let getDW (ω : (diamondCorner2_4445 F).toSecAggScheme.Omega) (k : Fin 4) : Fin 3 → F := ω (Sum.inl k)
    have hf0 : ∀ ω : (diamondCorner2_4445 F).toSecAggScheme.Omega,
        f0 ((diamondCorner2_4445 F).toSecAggScheme.XSet Finset.univ ω)
           ((diamondCorner2_4445 F).toSecAggScheme.Y Finset.univ hU1 0 (by decide) ω 0) =
        ∑ k : Fin 4, getDW ω k 0 := by
      intro ω
      have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F),
          (2 : F)⁻¹ * ((dC2_enc1 F 1 (w 1) (fun e => z e.1) 0 + dC2_enc1 F 2 (w 2) (fun e => z e.1) 1) +
            (dC2_enc1 F 1 (w 1) (fun e => z e.1) 3 + dC2_enc1 F 3 (w 3) (fun e => z e.1) 3) +
            (dC2_enc1 F 3 (w 3) (fun e => z e.1) 0 + dC2_enc1 F 2 (w 2) (fun e => z e.1) 3)) -
          ((dC2_enc1 F 0 (w 0) (fun e => z e.1) 0 + dC2_enc1 F 0 (w 0) (fun e => z e.1) 1 +
            dC2_enc1 F 0 (w 0) (fun e => z e.1) 2) +
            dC2_enc2 F Finset.univ hU1 0 (by decide) (w 0) (fun e => z e.1) 0) =
          w 0 0 + w 1 0 + w 2 0 + w 3 0 := by
        intro w z; apply mul_left_cancel₀ h2ne
        simp [dC2_enc1, dC2_enc2, getDK, mul_sub, mul_add, mul_inv_cancel_left₀ h2ne, two_mul]; ring
      rw [Fin.sum_univ_four]
      exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
    have hf1 : ∀ ω : (diamondCorner2_4445 F).toSecAggScheme.Omega,
        f1 ((diamondCorner2_4445 F).toSecAggScheme.XSet Finset.univ ω)
           ((diamondCorner2_4445 F).toSecAggScheme.Y Finset.univ hU1 1 (by decide) ω 0) =
        ∑ k : Fin 4, getDW ω k 1 := by
      intro ω
      have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F),
          (dC2_enc1 F 0 (w 0) (fun e => z e.1) 0 + dC2_enc1 F 2 (w 2) (fun e => z e.1) 0 + dC2_enc1 F 3 (w 3) (fun e => z e.1) 2) -
          ((dC2_enc1 F 1 (w 1) (fun e => z e.1) 0 + dC2_enc1 F 1 (w 1) (fun e => z e.1) 1 + dC2_enc1 F 1 (w 1) (fun e => z e.1) 2) +
            dC2_enc2 F Finset.univ hU1 1 (by decide) (w 1) (fun e => z e.1) 0) =
          w 0 1 + w 1 1 + w 2 1 + w 3 1 := by
        intro w z; simp [dC2_enc1, dC2_enc2, getDK]; ring
      rw [Fin.sum_univ_four]
      exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
    have hf2 : ∀ ω : (diamondCorner2_4445 F).toSecAggScheme.Omega,
        f2 ((diamondCorner2_4445 F).toSecAggScheme.XSet Finset.univ ω)
           ((diamondCorner2_4445 F).toSecAggScheme.Y Finset.univ hU1 2 (by decide) ω 0) =
        ∑ k : Fin 4, getDW ω k 2 := by
      intro ω
      have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F),
          (2 : F)⁻¹ * ((dC2_enc1 F 1 (w 1) (fun e => z e.1) 1 + dC2_enc1 F 0 (w 0) (fun e => z e.1) 1) +
            (dC2_enc1 F 3 (w 3) (fun e => z e.1) 1 + dC2_enc1 F 0 (w 0) (fun e => z e.1) 3) +
            (dC2_enc1 F 3 (w 3) (fun e => z e.1) 4 + dC2_enc1 F 1 (w 1) (fun e => z e.1) 3 -
              dC2_enc1 F 1 (w 1) (fun e => z e.1) 0 + dC2_enc1 F 1 (w 1) (fun e => z e.1) 1)) -
          ((dC2_enc1 F 2 (w 2) (fun e => z e.1) 0 + dC2_enc1 F 2 (w 2) (fun e => z e.1) 1 + dC2_enc1 F 2 (w 2) (fun e => z e.1) 2) +
            dC2_enc2 F Finset.univ hU1 2 (by decide) (w 2) (fun e => z e.1) 0) =
          w 0 2 + w 1 2 + w 2 2 + w 3 2 := by
        intro w z; apply mul_left_cancel₀ h2ne
        simp [dC2_enc1, dC2_enc2, getDK, mul_sub, mul_add, mul_inv_cancel_left₀ h2ne, two_mul]; ring
      rw [Fin.sum_univ_four]
      exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
    have hf3 : ∀ ω : (diamondCorner2_4445 F).toSecAggScheme.Omega,
        f3 ((diamondCorner2_4445 F).toSecAggScheme.XSet Finset.univ ω)
           ((diamondCorner2_4445 F).toSecAggScheme.Y Finset.univ hU1 3 (by decide) ω 0) =
        -(∑ k : Fin 4, getDW ω k 0 + ∑ k : Fin 4, getDW ω k 1 + ∑ k : Fin 4, getDW ω k 2) := by
      intro ω
      have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F),
          (dC2_enc1 F 0 (w 0) (fun e => z e.1) 2 + dC2_enc1 F 1 (w 1) (fun e => z e.1) 2 + dC2_enc1 F 2 (w 2) (fun e => z e.1) 2) -
          ((dC2_enc1 F 3 (w 3) (fun e => z e.1) 0 + dC2_enc1 F 3 (w 3) (fun e => z e.1) 1 + dC2_enc1 F 3 (w 3) (fun e => z e.1) 2) +
            dC2_enc2 F Finset.univ hU1 3 (by decide) (w 3) (fun e => z e.1) 0) =
          -((w 0 0 + w 1 0 + w 2 0 + w 3 0) + (w 0 1 + w 1 1 + w 2 1 + w 3 1) + (w 0 2 + w 1 2 + w 2 2 + w 3 2)) := by
        intro w z; simp [dC2_enc1, dC2_enc2, getDK]; ring
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
      exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
    rcases d4_survivor_cases U2 hU2 with rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun p => ![f0 p.1 (p.2 ⟨0, by decide⟩ 0), f1 p.1 (p.2 ⟨1, by decide⟩ 0), f2 p.1 (p.2 ⟨2, by decide⟩ 0)], fun ω => ?_⟩
      funext l; change _ = ∑ k : Fin 4, getDW ω k l
      rcases dfin3_eq_012 l with rfl | rfl | rfl
      · exact hf0 ω
      · exact hf1 ω
      · exact hf2 ω
    · refine ⟨fun p => ![f0 p.1 (p.2 ⟨0, by decide⟩ 0), f1 p.1 (p.2 ⟨1, by decide⟩ 0), f2 p.1 (p.2 ⟨2, by decide⟩ 0)], fun ω => ?_⟩
      funext l; change _ = ∑ k : Fin 4, getDW ω k l
      rcases dfin3_eq_012 l with rfl | rfl | rfl
      · exact hf0 ω
      · exact hf1 ω
      · exact hf2 ω
    · refine ⟨fun p =>
        let s1 := f1 p.1 (p.2 ⟨1, by decide⟩ 0); let s2 := f2 p.1 (p.2 ⟨2, by decide⟩ 0); let s3 := f3 p.1 (p.2 ⟨3, by decide⟩ 0)
        ![-s3 - s1 - s2, s1, s2], fun ω => ?_⟩
      funext l; change _ = ∑ k : Fin 4, getDW ω k l
      rcases dfin3_eq_012 l with rfl | rfl | rfl
      · dsimp only [Matrix.cons_val_zero, SecAggScheme.YSet]; rw [hf1 ω, hf2 ω, hf3 ω]; ring
      · exact hf1 ω
      · exact hf2 ω
    · refine ⟨fun p =>
        let s0 := f0 p.1 (p.2 ⟨0, by decide⟩ 0); let s2 := f2 p.1 (p.2 ⟨2, by decide⟩ 0); let s3 := f3 p.1 (p.2 ⟨3, by decide⟩ 0)
        ![s0, -s3 - s0 - s2, s2], fun ω => ?_⟩
      funext l; change _ = ∑ k : Fin 4, getDW ω k l
      rcases dfin3_eq_012 l with rfl | rfl | rfl
      · exact hf0 ω
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, SecAggScheme.YSet]; rw [hf0 ω, hf2 ω, hf3 ω]; ring
      · exact hf2 ω
    · refine ⟨fun p =>
        let s0 := f0 p.1 (p.2 ⟨0, by decide⟩ 0); let s1 := f1 p.1 (p.2 ⟨1, by decide⟩ 0); let s3 := f3 p.1 (p.2 ⟨3, by decide⟩ 0)
        ![s0, s1, -s3 - s0 - s1], fun ω => ?_⟩
      funext l; change _ = ∑ k : Fin 4, getDW ω k l
      rcases dfin3_eq_012 l with rfl | rfl | rfl
      · exact hf0 ω
      · exact hf1 ω
      · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, SecAggScheme.YSet]; rw [hf0 ω, hf1 ω, hf3 ω]; ring
  · -- `U1 = {0, 1, 2}`:
    have hEq : U2 = ({0, 1, 2} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      ![(X ⟨1, by decide⟩ 0 + X ⟨2, by decide⟩ 1) - ((X ⟨0, by decide⟩ 0 + X ⟨0, by decide⟩ 1 + X ⟨0, by decide⟩ 2) + Y ⟨0, by decide⟩ 0),
        (X ⟨0, by decide⟩ 0 + X ⟨2, by decide⟩ 0) - ((X ⟨1, by decide⟩ 0 + X ⟨1, by decide⟩ 1 + X ⟨1, by decide⟩ 2) + Y ⟨1, by decide⟩ 0),
        (X ⟨1, by decide⟩ 1 + X ⟨0, by decide⟩ 1) - ((X ⟨2, by decide⟩ 0 + X ⟨2, by decide⟩ 1 + X ⟨2, by decide⟩ 2) + Y ⟨2, by decide⟩ 0)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F) (l : Fin 3),
        let X (k : Fin 4) := dC2_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 4) (hk : k ∈ ({0, 1, 2} : Finset (Fin 4))) := dC2_enc2 F {0, 1, 2} hU1 k hk (w k) (fun e => z e.1)
        ![(X 1 0 + X 2 1) - ((X 0 0 + X 0 1 + X 0 2) + Y 0 (by decide) 0),
          (X 0 0 + X 2 0) - ((X 1 0 + X 1 1 + X 1 2) + Y 1 (by decide) 0),
          (X 1 1 + X 0 1) - ((X 2 0 + X 2 1 + X 2 2) + Y 2 (by decide) 0)] l = w 0 l + w 1 l + w 2 l := by
      intro w z l; rcases dfin3_eq_012 l with rfl | rfl | rfl <;> simp [dC2_enc1, dC2_enc2, getDK] <;> ring
    funext l; change _ = ∑ k ∈ ({0, 1, 2} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [d4_sum_012]
    exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · -- `U1 = {1, 2, 3}`:
    have hEq : U2 = ({1, 2, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      let s1 := (X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 2) - ((X ⟨1, by decide⟩ 0 + X ⟨1, by decide⟩ 1 + X ⟨1, by decide⟩ 2) + Y ⟨1, by decide⟩ 0)
      let s2 := (X ⟨3, by decide⟩ 4 + X ⟨1, by decide⟩ 3 - X ⟨1, by decide⟩ 0 + X ⟨1, by decide⟩ 1) - ((X ⟨2, by decide⟩ 0 + X ⟨2, by decide⟩ 1 + X ⟨2, by decide⟩ 2) + Y ⟨2, by decide⟩ 0)
      let s3 := (X ⟨1, by decide⟩ 2 + X ⟨2, by decide⟩ 2) - ((X ⟨3, by decide⟩ 0 + X ⟨3, by decide⟩ 1 + X ⟨3, by decide⟩ 2) + Y ⟨3, by decide⟩ 0)
      ![-s3 - s1 - s2, s1, s2], fun ω => ?_⟩
    have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F) (l : Fin 3),
        let X (k : Fin 4) := dC2_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 4) (hk : k ∈ ({1, 2, 3} : Finset (Fin 4))) := dC2_enc2 F {1, 2, 3} hU1 k hk (w k) (fun e => z e.1)
        let s1 := (X 2 0 + X 3 2) - ((X 1 0 + X 1 1 + X 1 2) + Y 1 (by decide) 0)
        let s2 := (X 3 4 + X 1 3 - X 1 0 + X 1 1) - ((X 2 0 + X 2 1 + X 2 2) + Y 2 (by decide) 0)
        let s3 := (X 1 2 + X 2 2) - ((X 3 0 + X 3 1 + X 3 2) + Y 3 (by decide) 0)
        ![-s3 - s1 - s2, s1, s2] l = w 1 l + w 2 l + w 3 l := by
      intro w z l; rcases dfin3_eq_012 l with rfl | rfl | rfl <;> simp [dC2_enc1, dC2_enc2, getDK] <;> ring
    funext l; change _ = ∑ k ∈ ({1, 2, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [d4_sum_123]
    exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · -- `U1 = {0, 2, 3}`:
    have hEq : U2 = ({0, 2, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      let s0 := (X ⟨3, by decide⟩ 0 + X ⟨2, by decide⟩ 3) - ((X ⟨0, by decide⟩ 0 + X ⟨0, by decide⟩ 1 + X ⟨0, by decide⟩ 2) + Y ⟨0, by decide⟩ 0)
      let s2 := (X ⟨3, by decide⟩ 1 + X ⟨0, by decide⟩ 3) - ((X ⟨2, by decide⟩ 0 + X ⟨2, by decide⟩ 1 + X ⟨2, by decide⟩ 2) + Y ⟨2, by decide⟩ 0)
      let s3 := (X ⟨0, by decide⟩ 2 + X ⟨2, by decide⟩ 2) - ((X ⟨3, by decide⟩ 0 + X ⟨3, by decide⟩ 1 + X ⟨3, by decide⟩ 2) + Y ⟨3, by decide⟩ 0)
      ![s0, -s3 - s0 - s2, s2], fun ω => ?_⟩
    have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F) (l : Fin 3),
        let X (k : Fin 4) := dC2_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 4) (hk : k ∈ ({0, 2, 3} : Finset (Fin 4))) := dC2_enc2 F {0, 2, 3} hU1 k hk (w k) (fun e => z e.1)
        let s0 := (X 3 0 + X 2 3) - ((X 0 0 + X 0 1 + X 0 2) + Y 0 (by decide) 0)
        let s2 := (X 3 1 + X 0 3) - ((X 2 0 + X 2 1 + X 2 2) + Y 2 (by decide) 0)
        let s3 := (X 0 2 + X 2 2) - ((X 3 0 + X 3 1 + X 3 2) + Y 3 (by decide) 0)
        ![s0, -s3 - s0 - s2, s2] l = w 0 l + w 2 l + w 3 l := by
      intro w z l; rcases dfin3_eq_012 l with rfl | rfl | rfl <;> simp [dC2_enc1, dC2_enc2, getDK] <;> ring
    funext l; change _ = ∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [d4_sum_023]
    exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · -- `U1 = {0, 1, 3}`:
    have hEq : U2 = ({0, 1, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      let s0 := (X ⟨1, by decide⟩ 3 + X ⟨3, by decide⟩ 3) - ((X ⟨0, by decide⟩ 0 + X ⟨0, by decide⟩ 1 + X ⟨0, by decide⟩ 2) + Y ⟨0, by decide⟩ 0)
      let s1 := (X ⟨0, by decide⟩ 0 + X ⟨3, by decide⟩ 2) - ((X ⟨1, by decide⟩ 0 + X ⟨1, by decide⟩ 1 + X ⟨1, by decide⟩ 2) + Y ⟨1, by decide⟩ 0)
      let s3 := (X ⟨0, by decide⟩ 2 + X ⟨1, by decide⟩ 2) - ((X ⟨3, by decide⟩ 0 + X ⟨3, by decide⟩ 1 + X ⟨3, by decide⟩ 2) + Y ⟨3, by decide⟩ 0)
      ![s0, s1, -s3 - s0 - s1], fun ω => ?_⟩
    have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F) (l : Fin 3),
        let X (k : Fin 4) := dC2_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 4) (hk : k ∈ ({0, 1, 3} : Finset (Fin 4))) := dC2_enc2 F {0, 1, 3} hU1 k hk (w k) (fun e => z e.1)
        let s0 := (X 1 3 + X 3 3) - ((X 0 0 + X 0 1 + X 0 2) + Y 0 (by decide) 0)
        let s1 := (X 0 0 + X 3 2) - ((X 1 0 + X 1 1 + X 1 2) + Y 1 (by decide) 0)
        let s3 := (X 0 2 + X 1 2) - ((X 3 0 + X 3 1 + X 3 2) + Y 3 (by decide) 0)
        ![s0, s1, -s3 - s0 - s1] l = w 0 l + w 1 l + w 3 l := by
      intro w z l; rcases dfin3_eq_012 l with rfl | rfl | rfl <;> simp [dC2_enc1, dC2_enc2, getDK] <;> ring
    funext l; change _ = ∑ k ∈ ({0, 1, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [d4_sum_013]
    exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l

lemma diamondCorner2_4445_keyShift :
    ∀ (U1 C : Finset (Fin 4)) (hU1 : 3 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin 4 → Fin 3 → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin 3, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : ↥diamondGraph.edges, Fin 4 → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin 4, (diamondCorner2_4445 F).enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin 4, ∀ hk : k ∈ U1, (diamondCorner2_4445 F).enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0) := by
  intro U1 C hU1 hCT Δw _ hSum
  have hC : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCT)
  subst hC; simp only [Finset.sdiff_empty] at hSum
  have h2ne : (2 : F) ≠ 0 := NeZero.ne 2
  let w3 (k : Fin 4) : F := -(Δw k 0 + Δw k 1 + Δw k 2)
  let t13 : F := Δw 2 0 + Δw 0 2
  let Δz : ∀ e : ↥diamondGraph.edges, Fin 4 → F := mkDZ (d := fun _ => 4)
    ![-Δw 0 1, -Δw 0 2, -Δw 2 0 - Δw 1 0, 0]
    ![-Δw 2 1, -Δw 2 0, -Δw 0 2 - Δw 1 2, 0]
    ![-w3 2, -Δw 2 0, -Δw 0 2 - Δw 3 2, t13 - Δw 3 2]
    ![-w3 0, -Δw 0 2, -Δw 2 0 - Δw 3 0, t13 - Δw 3 0]
    ![-w3 1, -Δw 3 1, t13, 0]
  refine ⟨Δz, fun _ h => absurd (Finset.disjoint_empty_right _) h, fun k => ?_, fun k hk => ?_⟩
  · funext l; fin_cases k <;> fin_cases l <;>
      simp [diamondCorner2_4445, dC2_enc1, getDK, Δz, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, w3, t13] <;> ring
  · rcases d4_survivor_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; simp only [Fin.sum_univ_four] at hs0 hs1 hs2
      have h30 : Δw 3 0 = -(Δw 0 0 + Δw 1 0 + Δw 2 0) := by linear_combination hs0
      have h31 : Δw 3 1 = -(Δw 0 1 + Δw 1 1 + Δw 2 1) := by linear_combination hs1
      have h32 : Δw 3 2 = -(Δw 0 2 + Δw 1 2 + Δw 2 2) := by linear_combination hs2
      funext l; fin_cases k <;> fin_cases l <;>
        (simp [diamondCorner2_4445, dC2_enc2, getDK, Δz, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, w3, t13, h30, h31, h32];
         (try field_simp [h2ne]); ring)
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; rw [d4_sum_012] at hs0 hs1 hs2
      have h20 : Δw 2 0 = -(Δw 0 0 + Δw 1 0) := by linear_combination hs0
      have h21 : Δw 2 1 = -(Δw 0 1 + Δw 1 1) := by linear_combination hs1
      have h22 : Δw 2 2 = -(Δw 0 2 + Δw 1 2) := by linear_combination hs2
      funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [diamondCorner2_4445, dC2_enc2, getDK, Δz, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, w3, t13, h20, h21, h22] <;> ring
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; rw [d4_sum_123] at hs0 hs1 hs2
      have h30 : Δw 3 0 = -(Δw 1 0 + Δw 2 0) := by linear_combination hs0
      have h31 : Δw 3 1 = -(Δw 1 1 + Δw 2 1) := by linear_combination hs1
      have h32 : Δw 3 2 = -(Δw 1 2 + Δw 2 2) := by linear_combination hs2
      funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [diamondCorner2_4445, dC2_enc2, getDK, Δz, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, w3, t13, h30, h31, h32] <;> ring
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; rw [d4_sum_023] at hs0 hs1 hs2
      have h30 : Δw 3 0 = -(Δw 0 0 + Δw 2 0) := by linear_combination hs0
      have h31 : Δw 3 1 = -(Δw 0 1 + Δw 2 1) := by linear_combination hs1
      have h32 : Δw 3 2 = -(Δw 0 2 + Δw 2 2) := by linear_combination hs2
      funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [diamondCorner2_4445, dC2_enc2, getDK, Δz, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, w3, t13, h30, h31, h32] <;> ring
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; rw [d4_sum_013] at hs0 hs1 hs2
      have h30 : Δw 3 0 = -(Δw 0 0 + Δw 1 0) := by linear_combination hs0
      have h31 : Δw 3 1 = -(Δw 0 1 + Δw 1 1) := by linear_combination hs1
      have h32 : Δw 3 2 = -(Δw 0 2 + Δw 1 2) := by linear_combination hs2
      funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [diamondCorner2_4445, dC2_enc2, getDK, Δz, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, w3, t13, h30, h31, h32] <;> ring

/-- Time-shared `L = 6` scheme achieving `(3/2, 1/3)` on `K_4 - e` over every field `F` with `char(F) ≠ 2`. -/
noncomputable def diamondCorner2_charNe2 : LinearSecAgg F diamondGraph 3 0 :=
  let fam : Fin 2 → LinearSecAgg F diamondGraph 3 0 := fun i =>
    if i = 0 then diamondCorner2_4445 F
    else (diamondCorner2_4445 F).relabel swap13 swap13_preserves_diamond
  LinearSecAgg.directSum fam (by simp [fam, Fin.sum_univ_two, LinearSecAgg.relabel])

lemma diamondCorner2_charNe2_achieves :
    ∃ Re : ↥diamondGraph.edges → ℝ,
      (diamondCorner2_charNe2 F).toSecAggScheme.AchievesRates ((3 : ℝ) / 2) ((1 : ℝ) / 3) Re := by
  let S := diamondCorner2_charNe2 F
  have hL : S.L = 6 := by simp [S, diamondCorner2_charNe2, LinearSecAgg.directSum, Fin.sum_univ_two, LinearSecAgg.relabel]
  have hval : S.toSecAggScheme.IsValid := by
    refine ⟨LinearSecAgg.directSum_isDecodable _ _ (fun i => ?_),
            LinearSecAgg.directSum_isSecure _ _ (fun i => ?_)⟩
    · fin_cases i
      · exact diamondCorner2_4445_dec F
      · exact LinearSecAgg.relabel_isDecodable _ _ _ (diamondCorner2_4445_dec F)
    · fin_cases i
      · exact diamondCorner2_4445_keyShift F
      · exact LinearSecAgg.relabel_isSecure _ _ _ (diamondCorner2_4445_keyShift F)
  refine ⟨fun e => (S.keyDim e : ℝ) / (S.L : ℝ), S.achievesRates_of_valid hval ?_ ?_ (fun _ => le_rfl)⟩
  · intro k
    have hx : S.xDim k ≤ 9 := by
      simp only [S, diamondCorner2_charNe2, LinearSecAgg.directSum, LinearSecAgg.relabel, Fin.sum_univ_two, diamondCorner2_4445]
      have hswap : ∀ x : Fin 4, (if x = 3 then 5 else 4) + (if swap13.symm x = 3 then 5 else 4) ≤ 9 := by decide
      simpa using hswap k
    rw [hL]
    have hxR : (S.xDim k : ℝ) ≤ 9 := by exact_mod_cast hx
    linarith
  · intro A hA k _
    have hy : S.yDim A hA k = 2 := by
      simp [S, diamondCorner2_charNe2, LinearSecAgg.directSum, LinearSecAgg.relabel, Fin.sum_univ_two]
    rw [hy, hL]; norm_num

end DiamondCorner2CharNe2

/-! ### 6. All-Field `(5/3, 1/3)` Scheme `(4, 5, 4, 5)` (`L = 3`, Every Finite Field `F`) -/

section DiamondCorner2AllField

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

def dC2AF_enc1 (k : Fin 4) (w : Fin 3 → F)
    (z : ∀ e : {e : ↥diamondGraph.edges // k ∈ e.1}, Fin 4 → F) : Fin (if k = 1 ∨ k = 3 then 5 else 4) → F :=
  let w3 := -(w 0 + w 1 + w 2)
  match k with
  | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3
              ![w 1 + e0 0, w 2 + e0 1, w3 + e3 0, w 2 + e3 1]
  | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
              ![w 0 - e1 1 + e0 2, w 2 - e0 1 + e1 2, w3 + e4 0, w 0 + e0 3, w 2 + e1 3]
  | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2
              ![w 1 + e1 0, w 0 + e1 1, w3 + e2 0, w 0 + e2 1]
  | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
              ![w 0 - e2 1 + e3 2, w 2 - e3 1 + e2 2, w 1 + e4 1, w 0 + e3 3, w 2 + e2 3]

def dC2AF_enc2 (A : Finset (Fin 4)) (_hA : 3 ≤ A.card) (k : Fin 4) (_hk : k ∈ A)
    (_w : Fin 3 → F) (z : ∀ e : {e : ↥diamondGraph.edges // k ∈ e.1}, Fin 4 → F) : Fin 1 → F :=
  match dCase A with
  | 0 => -- `[4]`
    match k with
    | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3; ![-e0 0 - e0 1 - e3 0 + e0 2 + e3 3]
    | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
                ![e0 0 + (e1 1 - e0 2 + e0 1 - e1 2 - e4 0) + e1 0 + e4 1]
    | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2; ![-e1 0 - e1 1 - e2 0 + e1 2 + e2 3]
    | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
                ![e3 0 + e4 0 + e2 0 + (e2 1 - e3 2 + e3 1 - e2 2 - e4 1)]
  | 1 => -- `{0, 1, 2}`
    match k with
    | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3; ![-e0 0 - e0 1 - e3 0 + e0 2]
    | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
                ![e0 0 + (e1 1 - e0 2 + e0 1 - e1 2 - e4 0) + e1 0]
    | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2; ![e1 2 - e1 0 - e1 1 - e2 0]
    | ⟨3, _⟩ => ![0]
  | 2 => -- `{1, 2, 3}`
    match k with
    | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
                ![(e1 1 - e0 2 + e0 1 - e1 2 - e4 0) + e1 0 + e4 1]
    | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2; ![e1 3 + e2 3 - e1 0 - e1 1 - e2 0]
    | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
                ![e4 0 + e2 0 + (e2 1 - e3 2 + e3 1 - e2 2 - e4 1)]
    | ⟨0, _⟩ => ![0]
  | 3 => -- `{0, 2, 3}`
    match k with
    | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3; ![-e0 0 - e0 1 - e3 0 + e3 2]
    | ⟨2, _⟩ => let e1 := getDK z 1 dmem2_1; let e2 := getDK z 2 dmem2_2; ![-e1 0 - e1 1 - e2 0 + e2 2]
    | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
                ![e3 0 + e2 0 + (e2 1 - e3 2 + e3 1 - e2 2 - e4 1)]
    | ⟨1, _⟩ => ![0]
  | 4 => -- `{0, 1, 3}`
    match k with
    | ⟨0, _⟩ => let e0 := getDK z 0 dmem0_0; let e3 := getDK z 3 dmem0_3; ![-e0 0 - e0 1 - e3 0 + e0 3 + e3 3]
    | ⟨1, _⟩ => let e0 := getDK z 0 dmem1_0; let e1 := getDK z 1 dmem1_1; let e4 := getDK z 4 dmem1_4
                ![e0 0 + (e1 1 - e0 2 + e0 1 - e1 2 - e4 0) + e4 1]
    | ⟨3, _⟩ => let e2 := getDK z 2 dmem3_2; let e3 := getDK z 3 dmem3_3; let e4 := getDK z 4 dmem3_4
                ![e3 0 + e4 0 + (e2 1 - e3 2 + e3 1 - e2 2 - e4 1)]
    | ⟨2, _⟩ => ![0]

abbrev diamondCorner2_4545 : LinearSecAgg F diamondGraph 3 0 where
  L := 3
  hL := by omega
  keyDim := fun _ => 4
  xDim := fun k => if k = 1 ∨ k = 3 then 5 else 4
  yDim := fun _ _ _ => 1
  enc1 := dC2AF_enc1 F
  enc2 := dC2AF_enc2 F
  enc1_add := by
    intro k w₁ w₂ z₁ z₂; funext l
    fin_cases k <;> fin_cases l <;> simp [dC2AF_enc1, getDK, Pi.add_apply] <;> ring
  enc2_add := by
    intro A hA k hk w₁ w₂ z₁ z₂; funext l
    simp only [dC2AF_enc2]; generalize dCase A = c
    fin_cases c <;> fin_cases k <;> fin_cases l <;> simp [getDK, Pi.add_apply] <;> ring

lemma diamondCorner2_4545_dec :
    ∀ (U1 U2 : Finset (Fin 4)) (hU1 : 3 ≤ U1.card) (hsub : U2 ⊆ U1), 3 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin (if k.1 = 1 ∨ k.1 = 3 then 5 else 4) → F) × (∀ k : ↥U2, Fin 1 → F)) → (Fin 3 → F),
        ∀ ω : (diamondCorner2_4545 F).toSecAggScheme.Omega,
          dec ((diamondCorner2_4545 F).toSecAggScheme.XSet U1 ω, (diamondCorner2_4545 F).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (diamondCorner2_4545 F).toSecAggScheme.Sigma U1 ω := by
  intro U1 U2 hU1 hsub hU2
  rcases d4_survivor_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl
  · let f0 (X : ∀ k : ↥(Finset.univ : Finset (Fin 4)), Fin (if k.1 = 1 ∨ k.1 = 3 then 5 else 4) → F) (y0 : F) : F :=
      (X ⟨1, by decide⟩ 0 + X ⟨2, by decide⟩ 1 + X ⟨3, by decide⟩ 3) -
        ((X ⟨0, by decide⟩ 0 + X ⟨0, by decide⟩ 1 + X ⟨0, by decide⟩ 2) + y0)
    let f1 (X : ∀ k : ↥(Finset.univ : Finset (Fin 4)), Fin (if k.1 = 1 ∨ k.1 = 3 then 5 else 4) → F) (y1 : F) : F :=
      (X ⟨0, by decide⟩ 0 + X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 2) -
        ((X ⟨1, by decide⟩ 0 + X ⟨1, by decide⟩ 1 + X ⟨1, by decide⟩ 2) + y1)
    let f2 (X : ∀ k : ↥(Finset.univ : Finset (Fin 4)), Fin (if k.1 = 1 ∨ k.1 = 3 then 5 else 4) → F) (y2 : F) : F :=
      (X ⟨1, by decide⟩ 1 + X ⟨0, by decide⟩ 1 + X ⟨3, by decide⟩ 4) -
        ((X ⟨2, by decide⟩ 0 + X ⟨2, by decide⟩ 1 + X ⟨2, by decide⟩ 2) + y2)
    let f3 (X : ∀ k : ↥(Finset.univ : Finset (Fin 4)), Fin (if k.1 = 1 ∨ k.1 = 3 then 5 else 4) → F) (y3 : F) : F :=
      (X ⟨0, by decide⟩ 2 + X ⟨1, by decide⟩ 2 + X ⟨2, by decide⟩ 2) -
        ((X ⟨3, by decide⟩ 0 + X ⟨3, by decide⟩ 1 + X ⟨3, by decide⟩ 2) + y3)
    let getDW (ω : (diamondCorner2_4545 F).toSecAggScheme.Omega) (k : Fin 4) : Fin 3 → F := ω (Sum.inl k)
    have hf0 : ∀ ω : (diamondCorner2_4545 F).toSecAggScheme.Omega,
        f0 ((diamondCorner2_4545 F).toSecAggScheme.XSet Finset.univ ω)
           ((diamondCorner2_4545 F).toSecAggScheme.Y Finset.univ hU1 0 (by decide) ω 0) =
        ∑ k : Fin 4, getDW ω k 0 := by
      intro ω
      have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F),
          (dC2AF_enc1 F 1 (w 1) (fun e => z e.1) 0 + dC2AF_enc1 F 2 (w 2) (fun e => z e.1) 1 + dC2AF_enc1 F 3 (w 3) (fun e => z e.1) 3) -
          ((dC2AF_enc1 F 0 (w 0) (fun e => z e.1) 0 + dC2AF_enc1 F 0 (w 0) (fun e => z e.1) 1 + dC2AF_enc1 F 0 (w 0) (fun e => z e.1) 2) +
            dC2AF_enc2 F Finset.univ hU1 0 (by decide) (w 0) (fun e => z e.1) 0) =
          w 0 0 + w 1 0 + w 2 0 + w 3 0 := by
        intro w z; simp [dC2AF_enc1, dC2AF_enc2, getDK]; ring
      rw [Fin.sum_univ_four]
      exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
    have hf1 : ∀ ω : (diamondCorner2_4545 F).toSecAggScheme.Omega,
        f1 ((diamondCorner2_4545 F).toSecAggScheme.XSet Finset.univ ω)
           ((diamondCorner2_4545 F).toSecAggScheme.Y Finset.univ hU1 1 (by decide) ω 0) =
        ∑ k : Fin 4, getDW ω k 1 := by
      intro ω
      have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F),
          (dC2AF_enc1 F 0 (w 0) (fun e => z e.1) 0 + dC2AF_enc1 F 2 (w 2) (fun e => z e.1) 0 + dC2AF_enc1 F 3 (w 3) (fun e => z e.1) 2) -
          ((dC2AF_enc1 F 1 (w 1) (fun e => z e.1) 0 + dC2AF_enc1 F 1 (w 1) (fun e => z e.1) 1 + dC2AF_enc1 F 1 (w 1) (fun e => z e.1) 2) +
            dC2AF_enc2 F Finset.univ hU1 1 (by decide) (w 1) (fun e => z e.1) 0) =
          w 0 1 + w 1 1 + w 2 1 + w 3 1 := by
        intro w z; simp [dC2AF_enc1, dC2AF_enc2, getDK]; ring
      rw [Fin.sum_univ_four]
      exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
    have hf2 : ∀ ω : (diamondCorner2_4545 F).toSecAggScheme.Omega,
        f2 ((diamondCorner2_4545 F).toSecAggScheme.XSet Finset.univ ω)
           ((diamondCorner2_4545 F).toSecAggScheme.Y Finset.univ hU1 2 (by decide) ω 0) =
        ∑ k : Fin 4, getDW ω k 2 := by
      intro ω
      have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F),
          (dC2AF_enc1 F 1 (w 1) (fun e => z e.1) 1 + dC2AF_enc1 F 0 (w 0) (fun e => z e.1) 1 + dC2AF_enc1 F 3 (w 3) (fun e => z e.1) 4) -
          ((dC2AF_enc1 F 2 (w 2) (fun e => z e.1) 0 + dC2AF_enc1 F 2 (w 2) (fun e => z e.1) 1 + dC2AF_enc1 F 2 (w 2) (fun e => z e.1) 2) +
            dC2AF_enc2 F Finset.univ hU1 2 (by decide) (w 2) (fun e => z e.1) 0) =
          w 0 2 + w 1 2 + w 2 2 + w 3 2 := by
        intro w z; simp [dC2AF_enc1, dC2AF_enc2, getDK]; ring
      rw [Fin.sum_univ_four]
      exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
    have hf3 : ∀ ω : (diamondCorner2_4545 F).toSecAggScheme.Omega,
        f3 ((diamondCorner2_4545 F).toSecAggScheme.XSet Finset.univ ω)
           ((diamondCorner2_4545 F).toSecAggScheme.Y Finset.univ hU1 3 (by decide) ω 0) =
        -(∑ k : Fin 4, getDW ω k 0 + ∑ k : Fin 4, getDW ω k 1 + ∑ k : Fin 4, getDW ω k 2) := by
      intro ω
      have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F),
          (dC2AF_enc1 F 0 (w 0) (fun e => z e.1) 2 + dC2AF_enc1 F 1 (w 1) (fun e => z e.1) 2 + dC2AF_enc1 F 2 (w 2) (fun e => z e.1) 2) -
          ((dC2AF_enc1 F 3 (w 3) (fun e => z e.1) 0 + dC2AF_enc1 F 3 (w 3) (fun e => z e.1) 1 + dC2AF_enc1 F 3 (w 3) (fun e => z e.1) 2) +
            dC2AF_enc2 F Finset.univ hU1 3 (by decide) (w 3) (fun e => z e.1) 0) =
          -((w 0 0 + w 1 0 + w 2 0 + w 3 0) + (w 0 1 + w 1 1 + w 2 1 + w 3 1) + (w 0 2 + w 1 2 + w 2 2 + w 3 2)) := by
        intro w z; simp [dC2AF_enc1, dC2AF_enc2, getDK]; ring
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
      exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
    rcases d4_survivor_cases U2 hU2 with rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun p => ![f0 p.1 (p.2 ⟨0, by decide⟩ 0), f1 p.1 (p.2 ⟨1, by decide⟩ 0), f2 p.1 (p.2 ⟨2, by decide⟩ 0)], fun ω => ?_⟩
      funext l; change _ = ∑ k : Fin 4, getDW ω k l
      rcases dfin3_eq_012 l with rfl | rfl | rfl
      · exact hf0 ω
      · exact hf1 ω
      · exact hf2 ω
    · refine ⟨fun p => ![f0 p.1 (p.2 ⟨0, by decide⟩ 0), f1 p.1 (p.2 ⟨1, by decide⟩ 0), f2 p.1 (p.2 ⟨2, by decide⟩ 0)], fun ω => ?_⟩
      funext l; change _ = ∑ k : Fin 4, getDW ω k l
      rcases dfin3_eq_012 l with rfl | rfl | rfl
      · exact hf0 ω
      · exact hf1 ω
      · exact hf2 ω
    · refine ⟨fun p =>
        let s1 := f1 p.1 (p.2 ⟨1, by decide⟩ 0); let s2 := f2 p.1 (p.2 ⟨2, by decide⟩ 0); let s3 := f3 p.1 (p.2 ⟨3, by decide⟩ 0)
        ![-s3 - s1 - s2, s1, s2], fun ω => ?_⟩
      funext l; change _ = ∑ k : Fin 4, getDW ω k l
      rcases dfin3_eq_012 l with rfl | rfl | rfl
      · dsimp only [Matrix.cons_val_zero, SecAggScheme.YSet]; rw [hf1 ω, hf2 ω, hf3 ω]; ring
      · exact hf1 ω
      · exact hf2 ω
    · refine ⟨fun p =>
        let s0 := f0 p.1 (p.2 ⟨0, by decide⟩ 0); let s2 := f2 p.1 (p.2 ⟨2, by decide⟩ 0); let s3 := f3 p.1 (p.2 ⟨3, by decide⟩ 0)
        ![s0, -s3 - s0 - s2, s2], fun ω => ?_⟩
      funext l; change _ = ∑ k : Fin 4, getDW ω k l
      rcases dfin3_eq_012 l with rfl | rfl | rfl
      · exact hf0 ω
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, SecAggScheme.YSet]; rw [hf0 ω, hf2 ω, hf3 ω]; ring
      · exact hf2 ω
    · refine ⟨fun p =>
        let s0 := f0 p.1 (p.2 ⟨0, by decide⟩ 0); let s1 := f1 p.1 (p.2 ⟨1, by decide⟩ 0); let s3 := f3 p.1 (p.2 ⟨3, by decide⟩ 0)
        ![s0, s1, -s3 - s0 - s1], fun ω => ?_⟩
      funext l; change _ = ∑ k : Fin 4, getDW ω k l
      rcases dfin3_eq_012 l with rfl | rfl | rfl
      · exact hf0 ω
      · exact hf1 ω
      · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, SecAggScheme.YSet]; rw [hf0 ω, hf1 ω, hf3 ω]; ring
  · have hEq : U2 = ({0, 1, 2} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      ![(X ⟨1, by decide⟩ 0 + X ⟨2, by decide⟩ 1) - ((X ⟨0, by decide⟩ 0 + X ⟨0, by decide⟩ 1 + X ⟨0, by decide⟩ 2) + Y ⟨0, by decide⟩ 0),
        (X ⟨0, by decide⟩ 0 + X ⟨2, by decide⟩ 0) - ((X ⟨1, by decide⟩ 0 + X ⟨1, by decide⟩ 1 + X ⟨1, by decide⟩ 2) + Y ⟨1, by decide⟩ 0),
        (X ⟨1, by decide⟩ 1 + X ⟨0, by decide⟩ 1) - ((X ⟨2, by decide⟩ 0 + X ⟨2, by decide⟩ 1 + X ⟨2, by decide⟩ 2) + Y ⟨2, by decide⟩ 0)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F) (l : Fin 3),
        let X (k : Fin 4) := dC2AF_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 4) (hk : k ∈ ({0, 1, 2} : Finset (Fin 4))) := dC2AF_enc2 F {0, 1, 2} hU1 k hk (w k) (fun e => z e.1)
        ![(X 1 0 + X 2 1) - ((X 0 0 + X 0 1 + X 0 2) + Y 0 (by decide) 0),
          (X 0 0 + X 2 0) - ((X 1 0 + X 1 1 + X 1 2) + Y 1 (by decide) 0),
          (X 1 1 + X 0 1) - ((X 2 0 + X 2 1 + X 2 2) + Y 2 (by decide) 0)] l = w 0 l + w 1 l + w 2 l := by
      intro w z l; rcases dfin3_eq_012 l with rfl | rfl | rfl <;> simp [dC2AF_enc1, dC2AF_enc2, getDK] <;> ring
    funext l; change _ = ∑ k ∈ ({0, 1, 2} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [d4_sum_012]
    exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · have hEq : U2 = ({1, 2, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      let s1 := (X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 2) - ((X ⟨1, by decide⟩ 0 + X ⟨1, by decide⟩ 1 + X ⟨1, by decide⟩ 2) + Y ⟨1, by decide⟩ 0)
      let s2 := (X ⟨1, by decide⟩ 4 + X ⟨3, by decide⟩ 4) - ((X ⟨2, by decide⟩ 0 + X ⟨2, by decide⟩ 1 + X ⟨2, by decide⟩ 2) + Y ⟨2, by decide⟩ 0)
      let s3 := (X ⟨1, by decide⟩ 2 + X ⟨2, by decide⟩ 2) - ((X ⟨3, by decide⟩ 0 + X ⟨3, by decide⟩ 1 + X ⟨3, by decide⟩ 2) + Y ⟨3, by decide⟩ 0)
      ![-s3 - s1 - s2, s1, s2], fun ω => ?_⟩
    have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F) (l : Fin 3),
        let X (k : Fin 4) := dC2AF_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 4) (hk : k ∈ ({1, 2, 3} : Finset (Fin 4))) := dC2AF_enc2 F {1, 2, 3} hU1 k hk (w k) (fun e => z e.1)
        let s1 := (X 2 0 + X 3 2) - ((X 1 0 + X 1 1 + X 1 2) + Y 1 (by decide) 0)
        let s2 := (X 1 4 + X 3 4) - ((X 2 0 + X 2 1 + X 2 2) + Y 2 (by decide) 0)
        let s3 := (X 1 2 + X 2 2) - ((X 3 0 + X 3 1 + X 3 2) + Y 3 (by decide) 0)
        ![-s3 - s1 - s2, s1, s2] l = w 1 l + w 2 l + w 3 l := by
      intro w z l; rcases dfin3_eq_012 l with rfl | rfl | rfl <;> simp [dC2AF_enc1, dC2AF_enc2, getDK] <;> ring
    funext l; change _ = ∑ k ∈ ({1, 2, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [d4_sum_123]
    exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · have hEq : U2 = ({0, 2, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      let s0 := (X ⟨3, by decide⟩ 0 + X ⟨2, by decide⟩ 3) - ((X ⟨0, by decide⟩ 0 + X ⟨0, by decide⟩ 1 + X ⟨0, by decide⟩ 2) + Y ⟨0, by decide⟩ 0)
      let s2 := (X ⟨3, by decide⟩ 1 + X ⟨0, by decide⟩ 3) - ((X ⟨2, by decide⟩ 0 + X ⟨2, by decide⟩ 1 + X ⟨2, by decide⟩ 2) + Y ⟨2, by decide⟩ 0)
      let s3 := (X ⟨0, by decide⟩ 2 + X ⟨2, by decide⟩ 2) - ((X ⟨3, by decide⟩ 0 + X ⟨3, by decide⟩ 1 + X ⟨3, by decide⟩ 2) + Y ⟨3, by decide⟩ 0)
      ![s0, -s3 - s0 - s2, s2], fun ω => ?_⟩
    have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F) (l : Fin 3),
        let X (k : Fin 4) := dC2AF_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 4) (hk : k ∈ ({0, 2, 3} : Finset (Fin 4))) := dC2AF_enc2 F {0, 2, 3} hU1 k hk (w k) (fun e => z e.1)
        let s0 := (X 3 0 + X 2 3) - ((X 0 0 + X 0 1 + X 0 2) + Y 0 (by decide) 0)
        let s2 := (X 3 1 + X 0 3) - ((X 2 0 + X 2 1 + X 2 2) + Y 2 (by decide) 0)
        let s3 := (X 0 2 + X 2 2) - ((X 3 0 + X 3 1 + X 3 2) + Y 3 (by decide) 0)
        ![s0, -s3 - s0 - s2, s2] l = w 0 l + w 2 l + w 3 l := by
      intro w z l; rcases dfin3_eq_012 l with rfl | rfl | rfl <;> simp [dC2AF_enc1, dC2AF_enc2, getDK] <;> ring
    funext l; change _ = ∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [d4_sum_023]
    exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · have hEq : U2 = ({0, 1, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      let s0 := (X ⟨1, by decide⟩ 3 + X ⟨3, by decide⟩ 3) - ((X ⟨0, by decide⟩ 0 + X ⟨0, by decide⟩ 1 + X ⟨0, by decide⟩ 2) + Y ⟨0, by decide⟩ 0)
      let s1 := (X ⟨0, by decide⟩ 0 + X ⟨3, by decide⟩ 2) - ((X ⟨1, by decide⟩ 0 + X ⟨1, by decide⟩ 1 + X ⟨1, by decide⟩ 2) + Y ⟨1, by decide⟩ 0)
      let s3 := (X ⟨0, by decide⟩ 2 + X ⟨1, by decide⟩ 2) - ((X ⟨3, by decide⟩ 0 + X ⟨3, by decide⟩ 1 + X ⟨3, by decide⟩ 2) + Y ⟨3, by decide⟩ 0)
      ![s0, s1, -s3 - s0 - s1], fun ω => ?_⟩
    have halg : ∀ (w : Fin 4 → Fin 3 → F) (z : ↥diamondGraph.edges → Fin 4 → F) (l : Fin 3),
        let X (k : Fin 4) := dC2AF_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 4) (hk : k ∈ ({0, 1, 3} : Finset (Fin 4))) := dC2AF_enc2 F {0, 1, 3} hU1 k hk (w k) (fun e => z e.1)
        let s0 := (X 1 3 + X 3 3) - ((X 0 0 + X 0 1 + X 0 2) + Y 0 (by decide) 0)
        let s1 := (X 0 0 + X 3 2) - ((X 1 0 + X 1 1 + X 1 2) + Y 1 (by decide) 0)
        let s3 := (X 0 2 + X 1 2) - ((X 3 0 + X 3 1 + X 3 2) + Y 3 (by decide) 0)
        ![s0, s1, -s3 - s0 - s1] l = w 0 l + w 1 l + w 3 l := by
      intro w z l; rcases dfin3_eq_012 l with rfl | rfl | rfl <;> simp [dC2AF_enc1, dC2AF_enc2, getDK] <;> ring
    funext l; change _ = ∑ k ∈ ({0, 1, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [d4_sum_013]
    exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l

lemma diamondCorner2_4545_keyShift :
    ∀ (U1 C : Finset (Fin 4)) (hU1 : 3 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin 4 → Fin 3 → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin 3, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : ↥diamondGraph.edges, Fin 4 → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin 4, (diamondCorner2_4545 F).enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin 4, ∀ hk : k ∈ U1, (diamondCorner2_4545 F).enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0) := by
  intro U1 C hU1 hCT Δw _ hSum
  have hC : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCT)
  subst hC; simp only [Finset.sdiff_empty] at hSum
  let w3 (k : Fin 4) : F := -(Δw k 0 + Δw k 1 + Δw k 2)
  let Δz : ∀ e : ↥diamondGraph.edges, Fin 4 → F := mkDZ (d := fun _ => 4)
    ![-Δw 0 1, -Δw 0 2, -Δw 2 0 - Δw 1 0, -Δw 1 0]
    ![-Δw 2 1, -Δw 2 0, -Δw 0 2 - Δw 1 2, -Δw 1 2]
    ![-w3 2, -Δw 2 0, -Δw 0 2 - Δw 3 2, -Δw 3 2]
    ![-w3 0, -Δw 0 2, -Δw 2 0 - Δw 3 0, -Δw 3 0]
    ![-w3 1, -Δw 3 1, 0, 0]
  refine ⟨Δz, fun _ h => absurd (Finset.disjoint_empty_right _) h, fun k => ?_, fun k hk => ?_⟩
  · funext l; fin_cases k <;> fin_cases l <;>
      simp [diamondCorner2_4545, dC2AF_enc1, getDK, Δz, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, w3] <;> ring
  · rcases d4_survivor_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; simp only [Fin.sum_univ_four] at hs0 hs1 hs2
      have h30 : Δw 3 0 = -(Δw 0 0 + Δw 1 0 + Δw 2 0) := by linear_combination hs0
      have h31 : Δw 3 1 = -(Δw 0 1 + Δw 1 1 + Δw 2 1) := by linear_combination hs1
      have h32 : Δw 3 2 = -(Δw 0 2 + Δw 1 2 + Δw 2 2) := by linear_combination hs2
      funext l; fin_cases k <;> fin_cases l <;>
        simp [diamondCorner2_4545, dC2AF_enc2, getDK, Δz, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, w3, h30, h31, h32] <;> ring
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; rw [d4_sum_012] at hs0 hs1 hs2
      have h20 : Δw 2 0 = -(Δw 0 0 + Δw 1 0) := by linear_combination hs0
      have h21 : Δw 2 1 = -(Δw 0 1 + Δw 1 1) := by linear_combination hs1
      have h22 : Δw 2 2 = -(Δw 0 2 + Δw 1 2) := by linear_combination hs2
      funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [diamondCorner2_4545, dC2AF_enc2, getDK, Δz, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, w3, h20, h21, h22] <;> ring
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; rw [d4_sum_123] at hs0 hs1 hs2
      have h30 : Δw 3 0 = -(Δw 1 0 + Δw 2 0) := by linear_combination hs0
      have h31 : Δw 3 1 = -(Δw 1 1 + Δw 2 1) := by linear_combination hs1
      have h32 : Δw 3 2 = -(Δw 1 2 + Δw 2 2) := by linear_combination hs2
      funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [diamondCorner2_4545, dC2AF_enc2, getDK, Δz, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, w3, h30, h31, h32] <;> ring
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; rw [d4_sum_023] at hs0 hs1 hs2
      have h30 : Δw 3 0 = -(Δw 0 0 + Δw 2 0) := by linear_combination hs0
      have h31 : Δw 3 1 = -(Δw 0 1 + Δw 2 1) := by linear_combination hs1
      have h32 : Δw 3 2 = -(Δw 0 2 + Δw 2 2) := by linear_combination hs2
      funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [diamondCorner2_4545, dC2AF_enc2, getDK, Δz, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, w3, h30, h31, h32] <;> ring
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; rw [d4_sum_013] at hs0 hs1 hs2
      have h30 : Δw 3 0 = -(Δw 0 0 + Δw 1 0) := by linear_combination hs0
      have h31 : Δw 3 1 = -(Δw 0 1 + Δw 1 1) := by linear_combination hs1
      have h32 : Δw 3 2 = -(Δw 0 2 + Δw 1 2) := by linear_combination hs2
      funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [diamondCorner2_4545, dC2AF_enc2, getDK, Δz, mkDZ_0, mkDZ_1, mkDZ_2, mkDZ_3, mkDZ_4, w3, h30, h31, h32] <;> ring

end DiamondCorner2AllField

/-! ### 7. Theorem 9, Part 2 (`thm_c5_k4e_part2`) -/

/-- **Theorem 9, Part 2 (`K_4 - e` at `(4, 3, 0)`):**
    1. Every achievable tuple `(R1, R2, Re)` satisfies `R1 ≥ 1`, `R2 ≥ 1/3`, `R1 + 2 R2 ≥ 2`,
       and for every outer edge `e`, `Re e ≥ 1` and `Re e + Re e_{13} + R2 ≥ 2`.
    2. Exact Corner 1 `(1, 1/2)` with `Re e = 1` on all 5 edges is achieved over every finite field `F`.
    3. Corner 2 `(3/2, 1/3)` is achieved over every finite field `F` with `char(F) ≠ 2`, and
       `(5/3, 1/3)` is achieved over every finite field `F` (including `F_2`). -/
theorem thm_c5_k4e_part2 :
    (∀ (sch : SecAggScheme diamondGraph 3 0) {R1 R2 : ℝ} {Re : ↥diamondGraph.edges → ℝ},
      sch.AchievesRates R1 R2 Re →
      1 ≤ R1 ∧ (1 : ℝ) / 3 ≤ R2 ∧ 2 ≤ R1 + 2 * R2 ∧
      ∀ j : Fin 4, 1 ≤ Re (dEdge ⟨j.1, by omega⟩) ∧
        2 ≤ Re (dEdge ⟨j.1, by omega⟩) + Re (dEdge 4) + R2) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      (diamondCorner1 F).toSecAggScheme.AchievesRates 1 ((1 : ℝ) / 2) (fun _ => 1)) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [NeZero (2 : F)],
      ∃ Re : ↥diamondGraph.edges → ℝ,
        (diamondCorner2_charNe2 F).toSecAggScheme.AchievesRates ((3 : ℝ) / 2) ((1 : ℝ) / 3) Re) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      ∃ Re : ↥diamondGraph.edges → ℝ,
        (diamondCorner2_4545 F).toSecAggScheme.AchievesRates ((5 : ℝ) / 3) ((1 : ℝ) / 3) Re) ∧
    ((1 : ℝ), (1 : ℝ) / 2) ∈ CommCapacityRegion diamondGraph 3 0 ∧
    ((3 : ℝ) / 2, (1 : ℝ) / 3) ∈ CommCapacityRegion diamondGraph 3 0 ∧
    ((5 : ℝ) / 3, (1 : ℝ) / 3) ∈ CommCapacityRegion diamondGraph 3 0 := by
  have hc1 : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      (diamondCorner1 F).toSecAggScheme.AchievesRates 1 ((1 : ℝ) / 2) (fun _ => 1) := by
    intro F _ _ _
    have hval : (diamondCorner1 F).toSecAggScheme.IsValid :=
      ⟨LinearSecAgg.isDecodable_of_decoder _ (diamondCorner1_dec F),
       LinearSecAgg.isSecure_of_keyShift _ (diamondCorner1_keyShift F)⟩
    exact (diamondCorner1 F).achievesRates_of_valid hval
      (fun _ => by norm_num) (fun _ _ _ _ => by norm_num) (fun _ => by norm_num)
  have hc2af : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      ∃ Re : ↥diamondGraph.edges → ℝ,
        (diamondCorner2_4545 F).toSecAggScheme.AchievesRates ((5 : ℝ) / 3) ((1 : ℝ) / 3) Re := by
    intro F _ _ _
    have hval : (diamondCorner2_4545 F).toSecAggScheme.IsValid :=
      ⟨LinearSecAgg.isDecodable_of_decoder _ (diamondCorner2_4545_dec F),
       LinearSecAgg.isSecure_of_keyShift _ (diamondCorner2_4545_keyShift F)⟩
    refine ⟨fun e => ((diamondCorner2_4545 F).keyDim e : ℝ) / 3,
      (diamondCorner2_4545 F).achievesRates_of_valid hval ?_ (fun _ _ _ _ => by norm_num) (fun _ => le_rfl)⟩
    intro k; fin_cases k <;> norm_num
  refine ⟨fun sch _ _ _ hach => diamond_converses sch hach, hc1,
    fun F _ _ _ _ => diamondCorner2_charNe2_achieves F, hc2af, ?_, ?_, ?_⟩
  · exact subset_closure ⟨(diamondCorner1 (ZMod 2)).toSecAggScheme, fun _ => 1, hc1 (ZMod 2)⟩
  · haveI : NeZero (2 : ZMod 3) := ⟨by decide⟩
    obtain ⟨Re, hach⟩ := diamondCorner2_charNe2_achieves (ZMod 3)
    exact subset_closure ⟨(diamondCorner2_charNe2 (ZMod 3)).toSecAggScheme, Re, hach⟩
  · obtain ⟨Re, hach⟩ := hc2af (ZMod 2)
    exact subset_closure ⟨(diamondCorner2_4545 (ZMod 2)).toSecAggScheme, Re, hach⟩

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
