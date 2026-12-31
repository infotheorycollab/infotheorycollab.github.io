import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.CycleFloor
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.DiamondObstruction

/-!
# Theorem 9 Part 1: Cycle Achievability on `C_5` and General Cycles `C_K` (`K ≥ 4`)

This module formalizes Part 1 of Theorem 9 (`thm:c5-k4e`) of the manuscript, and exports
the full unified `thm_c5_k4e` combining Parts 1, 2, and 3:
1. Dihedral symmetrization `LinearSecAgg.dihedralSymm` and replication `LinearSecAgg.replicate`
   built on `LinearSecAgg.relabel` and `LinearSecAgg.directSum`.
2. Explicit `C_5` blocks `c5Mpair` (`L = 2`, `char(F) ≠ 2`), `c5S2Star` (`L = 1`, all `F`),
   and `c5S2StarTmiracle` (`L = 2`, all `F`), whose `D_5`-symmetrized mixture `(3, 19, 29)`
   achieves `(1, 51/73) ∈ CommCapacityRegion (cycleGraph 5 _) 4 0` over every `char(F) ≠ 2`.
3. Parametric all-field `C_K` (`K ≥ 4`) blocks `ckP1Edge`, `ckP0`, `ckSj` (`2 ≤ j ≤ K / 2`),
   and `ckP1EdgeMiracle`, proving:
   - `(1, (K^2 - 4K + 5)/(K^2 - 3K + 3)) ∈ CommCapacityRegion (cycleGraph K hK) (K - 1) 0`
     over every finite field `F` and every `K ≥ 4`;
   - `ckP1EdgeMiracle` is valid over every finite field `F` and every `K ≥ 4` with `A = [K]`
     dihedral Round-2 rate `2 / K`.
-/

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

open scoped BigOperators

-- ============================================================================
-- Section 1: Replication & Dihedral Symmetrization Combinators on `C_K`
-- ============================================================================

section CycleCombinators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Direct-sum decodability in the composable `∃ dec` form. -/
lemma LinearSecAgg.directSum_dec {K U T : ℕ} {H : Hypergraph K} {ι : Type*} [Fintype ι]
    (S : ι → LinearSecAgg F H U T) (hL : 0 < ∑ i : ι, (S i).L)
    (hdec : ∀ i : ι, ∀ (U1 U2 : Finset (Fin K)) (hU1 : U ≤ U1.card) (hsub : U2 ⊆ U1), U ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin ((S i).xDim k.1) → F) × (∀ k : ↥U2, Fin ((S i).yDim U1 hU1 k.1) → F)) →
          (Fin (S i).L → F),
        ∀ ω : (S i).toSecAggScheme.Omega,
          dec ((S i).toSecAggScheme.XSet U1 ω, (S i).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (S i).toSecAggScheme.Sigma U1 ω) :
    ∀ (U1 U2 : Finset (Fin K)) (hU1 : U ≤ U1.card) (hsub : U2 ⊆ U1), U ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin ((LinearSecAgg.directSum S hL).xDim k.1) → F) ×
               (∀ k : ↥U2, Fin ((LinearSecAgg.directSum S hL).yDim U1 hU1 k.1) → F)) →
          (Fin (LinearSecAgg.directSum S hL).L → F),
        ∀ ω : (LinearSecAgg.directSum S hL).toSecAggScheme.Omega,
          dec ((LinearSecAgg.directSum S hL).toSecAggScheme.XSet U1 ω,
               (LinearSecAgg.directSum S hL).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (LinearSecAgg.directSum S hL).toSecAggScheme.Sigma U1 ω := by
  intro U1 U2 hU1 hsub hU2
  choose dec hrec using fun i => hdec i U1 U2 hU1 hsub hU2
  refine ⟨fun q idx =>
    let p := sigmaFinEquiv (fun i => (S i).L) idx
    dec p.1
      (fun k j => q.1 k ((sigmaFinEquiv (fun i => (S i).xDim k.1)).symm ⟨p.1, j⟩),
       fun k j => q.2 k ((sigmaFinEquiv (fun i => (S i).yDim U1 hU1 k.1)).symm ⟨p.1, j⟩)) p.2, ?_⟩
  intro ω; funext idx
  set p := sigmaFinEquiv (fun i => (S i).L) idx with hp
  let ωi : (S p.1).toSecAggScheme.Omega := fun x => match x with
    | Sum.inl k => fun l => ω (Sum.inl k) ((sigmaFinEquiv (fun i => (S i).L)).symm ⟨p.1, l⟩)
    | Sum.inr e => fun l => ω (Sum.inr e) ((sigmaFinEquiv (fun i => (S i).keyDim e)).symm ⟨p.1, l⟩)
  have hr := congrFun (hrec p.1 ωi) p.2
  have heqX : (fun (k : ↥U1) j => ((LinearSecAgg.directSum S hL).toSecAggScheme.XSet U1 ω k :
      Fin ((LinearSecAgg.directSum S hL).xDim k.1) → F)
      ((sigmaFinEquiv (fun i => (S i).xDim k.1)).symm ⟨p.1, j⟩)) =
      (S p.1).toSecAggScheme.XSet U1 ωi := by
    funext k j
    change (LinearSecAgg.directSum S hL).enc1 k.1 (ω (Sum.inl k.1)) (fun e => ω (Sum.inr e.1))
      ((sigmaFinEquiv (fun i => (S i).xDim k.1)).symm ⟨p.1, j⟩) = _
    dsimp only [LinearSecAgg.directSum]; rw [Equiv.apply_symm_apply]; rfl
  have heqY : (fun (k : ↥U2) j => ((LinearSecAgg.directSum S hL).toSecAggScheme.YSet U1 U2 hU1 hsub ω k :
      Fin ((LinearSecAgg.directSum S hL).yDim U1 hU1 k.1) → F)
      ((sigmaFinEquiv (fun i => (S i).yDim U1 hU1 k.1)).symm ⟨p.1, j⟩)) =
      (S p.1).toSecAggScheme.YSet U1 U2 hU1 hsub ωi := by
    funext k j
    change (LinearSecAgg.directSum S hL).enc2 U1 hU1 k.1 (hsub k.2) (ω (Sum.inl k.1))
      (fun e => ω (Sum.inr e.1))
      ((sigmaFinEquiv (fun i => (S i).yDim U1 hU1 k.1)).symm ⟨p.1, j⟩) = _
    dsimp only [LinearSecAgg.directSum]; rw [Equiv.apply_symm_apply]; rfl
  dsimp only; rw [heqX, heqY, hr]
  dsimp [SecAggScheme.Sigma, SecAggScheme.W, ωi]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (ω (Sum.inl k)) (by rw [hp]; exact Equiv.symm_apply_apply (sigmaFinEquiv (fun i => (S i).L)) idx)

/-- Direct-sum key-shift security in the composable `∃ Δz` form. -/
lemma LinearSecAgg.directSum_keyShift {K U T : ℕ} {H : Hypergraph K} {ι : Type*} [Fintype ι]
    (S : ι → LinearSecAgg F H U T) (hL : 0 < ∑ i : ι, (S i).L)
    (hsh : ∀ i : ι, ∀ (U1 C : Finset (Fin K)) (hU1 : U ≤ U1.card), C.card ≤ T →
      ∀ (Δw : Fin K → Fin (S i).L → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin (S i).L, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : {e // e ∈ H.edges}, Fin ((S i).keyDim e) → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, (S i).enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ hk : k ∈ U1, (S i).enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0)) :
    ∀ (U1 C : Finset (Fin K)) (hU1 : U ≤ U1.card), C.card ≤ T →
      ∀ (Δw : Fin K → Fin (LinearSecAgg.directSum S hL).L → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin (LinearSecAgg.directSum S hL).L, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : {e // e ∈ H.edges}, Fin ((LinearSecAgg.directSum S hL).keyDim e) → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, (LinearSecAgg.directSum S hL).enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ hk : k ∈ U1, (LinearSecAgg.directSum S hL).enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0) := by
  intro U1 C hU1 hC Δw hC0 hsum
  have hslice : ∀ i : ι, ∃ (Δzi : ∀ e : {e // e ∈ H.edges}, Fin ((S i).keyDim e) → F),
      (∀ e, ¬ Disjoint e.1 C → Δzi e = 0) ∧
      (∀ k : Fin K, (S i).enc1 k (fun l => Δw k ((sigmaFinEquiv (fun j => (S j).L)).symm ⟨i, l⟩))
        (fun e => Δzi e.1) = 0) ∧
      (∀ k : Fin K, ∀ hk : k ∈ U1, (S i).enc2 U1 hU1 k hk
        (fun l => Δw k ((sigmaFinEquiv (fun j => (S j).L)).symm ⟨i, l⟩)) (fun e => Δzi e.1) = 0) := by
    intro i
    apply hsh i U1 C hU1 hC (fun k l => Δw k ((sigmaFinEquiv (fun j => (S j).L)).symm ⟨i, l⟩))
    · intro k hk; funext l; exact congrFun (hC0 k hk) _
    · intro l; exact hsum ((sigmaFinEquiv (fun j => (S j).L)).symm ⟨i, l⟩)
  choose Δzi hziC hzi1 hzi2 using hslice
  refine ⟨fun e idx =>
    let p := sigmaFinEquiv (fun i => (S i).keyDim e) idx
    Δzi p.1 e p.2, ?_, ?_, ?_⟩
  · intro e hnd; funext idx; dsimp only
    exact congrFun (hziC _ e hnd) _
  · intro k; funext idx; dsimp only [LinearSecAgg.directSum]
    set p := sigmaFinEquiv (fun i => (S i).xDim k) idx
    have heq : (fun e : {e : ↥H.edges // k ∈ e.1} => fun l =>
        (let q := sigmaFinEquiv (fun i => (S i).keyDim e.1) ((sigmaFinEquiv (fun i => (S i).keyDim e.1)).symm ⟨p.1, l⟩)
         Δzi q.1 e.1 q.2)) = fun (e : {e : ↥H.edges // k ∈ e.1}) => Δzi p.1 e.1 := by
      funext e l; dsimp only; rw [Equiv.apply_symm_apply]
    rw [heq]; exact congrFun (hzi1 p.1 k) p.2
  · intro k hk; funext idx; dsimp only [LinearSecAgg.directSum]
    set p := sigmaFinEquiv (fun i => (S i).yDim U1 hU1 k) idx
    have heq : (fun e : {e : ↥H.edges // k ∈ e.1} => fun l =>
        (let q := sigmaFinEquiv (fun i => (S i).keyDim e.1) ((sigmaFinEquiv (fun i => (S i).keyDim e.1)).symm ⟨p.1, l⟩)
         Δzi q.1 e.1 q.2)) = fun (e : {e : ↥H.edges // k ∈ e.1}) => Δzi p.1 e.1 := by
      funext e l; dsimp only; rw [Equiv.apply_symm_apply]
    rw [heq]; exact congrFun (hzi2 p.1 k hk) p.2

/-- Replicate a `LinearSecAgg` scheme `n` times via `directSum` (`n ≥ 1`). -/
noncomputable def LinearSecAgg.replicate {K U T : ℕ} {H : Hypergraph K}
    (n : ℕ) (hn : 0 < n) (S : LinearSecAgg F H U T) : LinearSecAgg F H U T :=
  LinearSecAgg.directSum (ι := Fin n) (fun _ => S) (by simp [Finset.sum_const, smul_eq_mul]; exact ⟨hn, S.hL⟩)

@[simp] lemma LinearSecAgg.replicate_L {K U T : ℕ} {H : Hypergraph K}
    (n : ℕ) (hn : 0 < n) (S : LinearSecAgg F H U T) : (S.replicate n hn).L = n * S.L := by
  simp [LinearSecAgg.replicate, LinearSecAgg.directSum, Finset.sum_const]

@[simp] lemma LinearSecAgg.replicate_xDim {K U T : ℕ} {H : Hypergraph K}
    (n : ℕ) (hn : 0 < n) (S : LinearSecAgg F H U T) (k : Fin K) : (S.replicate n hn).xDim k = n * S.xDim k := by
  simp [LinearSecAgg.replicate, LinearSecAgg.directSum, Finset.sum_const]

@[simp] lemma LinearSecAgg.replicate_yDim {K U T : ℕ} {H : Hypergraph K}
    (n : ℕ) (hn : 0 < n) (S : LinearSecAgg F H U T) (U1 : Finset (Fin K)) (hU1 : U ≤ U1.card) (k : Fin K) :
    (S.replicate n hn).yDim U1 hU1 k = n * S.yDim U1 hU1 k := by
  simp [LinearSecAgg.replicate, LinearSecAgg.directSum, Finset.sum_const]

lemma LinearSecAgg.replicate_isDecodable {K U T : ℕ} {H : Hypergraph K}
    (n : ℕ) (hn : 0 < n) (S : LinearSecAgg F H U T)
    (hdec : ∀ (U1 U2 : Finset (Fin K)) (hU1 : U ≤ U1.card) (hsub : U2 ⊆ U1), U ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin (S.xDim k.1) → F) × (∀ k : ↥U2, Fin (S.yDim U1 hU1 k.1) → F)) → (Fin S.L → F),
        ∀ ω : S.toSecAggScheme.Omega,
          dec (S.toSecAggScheme.XSet U1 ω, S.toSecAggScheme.YSet U1 U2 hU1 hsub ω) = S.toSecAggScheme.Sigma U1 ω) :
    ∀ (U1 U2 : Finset (Fin K)) (hU1 : U ≤ U1.card) (hsub : U2 ⊆ U1), U ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin ((S.replicate n hn).xDim k.1) → F) ×
               (∀ k : ↥U2, Fin ((S.replicate n hn).yDim U1 hU1 k.1) → F)) → (Fin (S.replicate n hn).L → F),
        ∀ ω : (S.replicate n hn).toSecAggScheme.Omega,
          dec ((S.replicate n hn).toSecAggScheme.XSet U1 ω, (S.replicate n hn).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (S.replicate n hn).toSecAggScheme.Sigma U1 ω :=
  LinearSecAgg.directSum_dec (ι := Fin n) (fun _ => S) _ (fun _ => hdec)

lemma LinearSecAgg.replicate_isSecure {K U T : ℕ} {H : Hypergraph K}
    (n : ℕ) (hn : 0 < n) (S : LinearSecAgg F H U T)
    (hks : ∀ (U1 C : Finset (Fin K)) (hU1 : U ≤ U1.card), C.card ≤ T →
      ∀ (Δw : Fin K → Fin S.L → F),
        (∀ c ∈ C, Δw c = 0) →
        (∀ l : Fin S.L, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ Δz : ∀ e : ↥H.edges, Fin (S.keyDim e) → F,
          (∀ e : ↥H.edges, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, S.enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ hk : k ∈ U1, S.enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0)) :
    ∀ (U1 C : Finset (Fin K)) (hU1 : U ≤ U1.card), C.card ≤ T →
      ∀ (Δw : Fin K → Fin (S.replicate n hn).L → F),
        (∀ c ∈ C, Δw c = 0) →
        (∀ l : Fin (S.replicate n hn).L, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ Δz : ∀ e : ↥H.edges, Fin ((S.replicate n hn).keyDim e) → F,
          (∀ e : ↥H.edges, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, (S.replicate n hn).enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ hk : k ∈ U1, (S.replicate n hn).enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0) :=
  LinearSecAgg.directSum_keyShift (ι := Fin n) (fun _ => S) _ (fun _ => hks)

/-- Dihedral group element `g = (flip, shift) ∈ Bool × Fin K` acting as a permutation of `Fin K`:
    - `(false, s)` sends `x ↦ x + s (mod K)`
    - `(true, s)` sends `x ↦ s - x (mod K)` -/
def dihedralPerm (K : ℕ) (hK : 4 ≤ K) (g : Bool × Fin K) : Equiv.Perm (Fin K) :=
  haveI : NeZero K := ⟨by omega⟩
  match g.1 with
  | false =>
    { toFun := fun x => finAdd x g.2.1
      invFun := fun x => finSub x g.2.1
      left_inv := fun x => by
        ext; simp only [finAdd, finSub]
        have hx := x.2; have hs := g.2.2
        have h1 : (x.1 + g.2.1) % K + (K - g.2.1 % K) = (x.1 + g.2.1) % K + (K - g.2.1) := by
          rw [Nat.mod_eq_of_lt hs]
        rw [h1]
        have h2 : ((x.1 + g.2.1) % K + (K - g.2.1)) % K = (x.1 + g.2.1 + (K - g.2.1)) % K := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h2, show x.1 + g.2.1 + (K - g.2.1) = x.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      right_inv := fun x => by
        ext; simp only [finAdd, finSub]
        have hx := x.2; have hs := g.2.2
        rw [Nat.mod_eq_of_lt hs]
        have h2 : ((x.1 + (K - g.2.1)) % K + g.2.1) % K = (x.1 + (K - g.2.1) + g.2.1) % K := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h2, show x.1 + (K - g.2.1) + g.2.1 = x.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx] }
  | true =>
    { toFun := fun x => finSub g.2 x.1
      invFun := fun x => finSub g.2 x.1
      left_inv := fun x => by
        ext; simp only [finSub]
        have hx := x.2; have hs := g.2.2
        rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega : 0 < K))]
        by_cases h : x.1 ≤ g.2.1
        · have h1 : (g.2.1 + (K - x.1)) % K = g.2.1 - x.1 := by
            rw [show g.2.1 + (K - x.1) = (g.2.1 - x.1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show g.2.1 + (K - (g.2.1 - x.1)) = x.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        · have h1 : (g.2.1 + (K - x.1)) % K = g.2.1 + K - x.1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1, show g.2.1 + (K - (g.2.1 + K - x.1)) = x.1 by omega, Nat.mod_eq_of_lt hx]
      right_inv := fun x => by
        ext; simp only [finSub]
        have hx := x.2; have hs := g.2.2
        rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega : 0 < K))]
        by_cases h : x.1 ≤ g.2.1
        · have h1 : (g.2.1 + (K - x.1)) % K = g.2.1 - x.1 := by
            rw [show g.2.1 + (K - x.1) = (g.2.1 - x.1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show g.2.1 + (K - (g.2.1 - x.1)) = x.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        · have h1 : (g.2.1 + (K - x.1)) % K = g.2.1 + K - x.1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1, show g.2.1 + (K - (g.2.1 + K - x.1)) = x.1 by omega, Nat.mod_eq_of_lt hx] }

/-- Every dihedral permutation preserves the edge set of `Hypergraph.cycleGraph K hK`. -/
lemma dihedralPerm_preserves_edges (K : ℕ) (hK : 4 ≤ K) (g : Bool × Fin K) :
    ∀ e : Finset (Fin K),
      e ∈ (Hypergraph.cycleGraph K hK).edges ↔
      e.map (dihedralPerm K hK g).toEmbedding ∈ (Hypergraph.cycleGraph K hK).edges := by
  haveI : NeZero K := ⟨by omega⟩
  have hfwd : ∀ (g' : Bool × Fin K) (e : Finset (Fin K)),
      e ∈ (Hypergraph.cycleGraph K hK).edges →
      e.map (dihedralPerm K hK g').toEmbedding ∈ (Hypergraph.cycleGraph K hK).edges := by
    intro g' e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    refine Finset.mem_image.mpr ?_
    cases hb : g'.1 with
    | false =>
      refine ⟨finAdd i g'.2.1, Finset.mem_univ _, ?_⟩
      ext x
      simp only [cycleEdge, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply,
        dihedralPerm, hb, Equiv.coe_fn_mk]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · refine ⟨finAdd i 1, Or.inr rfl, ?_⟩
          ext; simp only [finAdd]; rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
      · rintro ⟨a, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · right; ext; simp only [finAdd]; rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    | true =>
      refine ⟨finSub g'.2 (i.1 + 1), Finset.mem_univ _, ?_⟩
      ext x
      simp only [cycleEdge, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply,
        dihedralPerm, hb, Equiv.coe_fn_mk]
      have hsub1 : finAdd (finSub g'.2 (i.1 + 1)) 1 = finSub g'.2 i.1 := by
        ext; simp only [finAdd, finSub]
        have hi := i.2; have hs := g'.2.2
        have hmod : (g'.2.1 + (K - (i.1 + 1) % K)) % K + 1 ≡ g'.2.1 + (K - i.1 % K) [MOD K] := by
          rw [Nat.ModEq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.mod_eq_of_lt hi]
          by_cases hlt : i.1 + 1 < K
          · rw [Nat.mod_eq_of_lt hlt, show g'.2.1 + (K - (i.1 + 1)) + 1 = g'.2.1 + (K - i.1) by omega]
          · have hiK : i.1 = K - 1 := by omega
            rw [hiK, show K - 1 + 1 = K by omega, Nat.mod_self, Nat.sub_zero, Nat.sub_sub_self (by omega : 1 ≤ K)]
            rw [show g'.2.1 + K + 1 = (g'.2.1 + 1) + K by omega, Nat.add_mod_right]
        exact hmod
      have hsub0 : finSub g'.2 (finAdd i 1).1 = finSub g'.2 (i.1 + 1) := by
        ext; simp only [finAdd, finSub, Nat.mod_mod]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨finAdd i 1, Or.inr rfl, hsub0⟩
        · exact ⟨i, Or.inl rfl, hsub1.symm⟩
      · rintro ⟨a, rfl | rfl, rfl⟩
        · exact Or.inr hsub1.symm
        · exact Or.inl hsub0
  intro e
  constructor
  · exact hfwd g e
  · intro hmap
    let ginv : Bool × Fin K :=
      if g.1 then g else (false, ⟨(K - g.2.1) % K, Nat.mod_lt _ (by omega)⟩)
    have hinv_eq : ∀ x : Fin K, dihedralPerm K hK ginv (dihedralPerm K hK g x) = x := by
      intro x
      cases hb : g.1 with
      | true =>
        simp only [ginv, hb, ↓reduceIte]
        have hli := (dihedralPerm K hK g).left_inv x
        simpa [dihedralPerm, hb] using hli
      | false =>
        simp only [ginv, hb, Bool.false_eq_true, ↓reduceIte, dihedralPerm, Equiv.coe_fn_mk]
        ext; simp only [finAdd]
        have hx := x.2; have hs := g.2.2
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        by_cases hs0 : g.2.1 = 0
        · simp [hs0, Nat.mod_eq_of_lt hx]
        · rw [show x.1 + g.2.1 + (K - g.2.1) = x.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have hback := hfwd ginv (e.map (dihedralPerm K hK g).toEmbedding) hmap
    have he_eq : (e.map (dihedralPerm K hK g).toEmbedding).map (dihedralPerm K hK ginv).toEmbedding = e := by
      ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rw [hinv_eq]; exact ha
      · intro hx; exact ⟨dihedralPerm K hK g x, ⟨x, hx, rfl⟩, hinv_eq x⟩
    rwa [he_eq] at hback

/-- `D_K`-symmetrization of any linear scheme on `C_K`: direct sum over all `2K` dihedral images. -/
noncomputable def LinearSecAgg.dihedralSymm (K : ℕ) (hK : 4 ≤ K)
    (S : LinearSecAgg F (Hypergraph.cycleGraph K hK) (K - 1) 0) :
    LinearSecAgg F (Hypergraph.cycleGraph K hK) (K - 1) 0 :=
  LinearSecAgg.directSum (ι := Bool × Fin K)
    (fun g => S.relabel (dihedralPerm K hK g) (dihedralPerm_preserves_edges K hK g))
    (by simp [Finset.sum_const, smul_eq_mul]; exact ⟨by omega, S.hL⟩)

@[simp] lemma LinearSecAgg.dihedralSymm_L (K : ℕ) (hK : 4 ≤ K)
    (S : LinearSecAgg F (Hypergraph.cycleGraph K hK) (K - 1) 0) :
    (S.dihedralSymm K hK).L = 2 * K * S.L := by
  simp [LinearSecAgg.dihedralSymm, LinearSecAgg.directSum, Finset.sum_const]

lemma LinearSecAgg.dihedralSymm_xDim_const (K : ℕ) (hK : 4 ≤ K)
    (S : LinearSecAgg F (Hypergraph.cycleGraph K hK) (K - 1) 0) (c : ℕ)
    (hc : ∀ u : Fin K, S.xDim u = c) (k : Fin K) :
    (S.dihedralSymm K hK).xDim k = 2 * K * c := by
  change ∑ g : Bool × Fin K, S.xDim ((dihedralPerm K hK g).symm k) = 2 * K * c
  simp [hc, Finset.sum_const]

lemma LinearSecAgg.dihedralSymm_isDecodable (K : ℕ) (hK : 4 ≤ K)
    (S : LinearSecAgg F (Hypergraph.cycleGraph K hK) (K - 1) 0)
    (hdec : ∀ (U1 U2 : Finset (Fin K)) (hU1 : K - 1 ≤ U1.card) (hsub : U2 ⊆ U1), K - 1 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin (S.xDim k.1) → F) × (∀ k : ↥U2, Fin (S.yDim U1 hU1 k.1) → F)) → (Fin S.L → F),
        ∀ ω : S.toSecAggScheme.Omega,
          dec (S.toSecAggScheme.XSet U1 ω, S.toSecAggScheme.YSet U1 U2 hU1 hsub ω) = S.toSecAggScheme.Sigma U1 ω) :
    ∀ (U1 U2 : Finset (Fin K)) (hU1 : K - 1 ≤ U1.card) (hsub : U2 ⊆ U1), K - 1 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin ((S.dihedralSymm K hK).xDim k.1) → F) ×
               (∀ k : ↥U2, Fin ((S.dihedralSymm K hK).yDim U1 hU1 k.1) → F)) → (Fin (S.dihedralSymm K hK).L → F),
        ∀ ω : (S.dihedralSymm K hK).toSecAggScheme.Omega,
          dec ((S.dihedralSymm K hK).toSecAggScheme.XSet U1 ω, (S.dihedralSymm K hK).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (S.dihedralSymm K hK).toSecAggScheme.Sigma U1 ω :=
  LinearSecAgg.directSum_dec _ _ (fun g => S.relabel_isDecodable (dihedralPerm K hK g) _ hdec)

lemma LinearSecAgg.dihedralSymm_isSecure (K : ℕ) (hK : 4 ≤ K)
    (S : LinearSecAgg F (Hypergraph.cycleGraph K hK) (K - 1) 0)
    (hks : ∀ (U1 C : Finset (Fin K)) (hU1 : K - 1 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin K → Fin S.L → F),
        (∀ c ∈ C, Δw c = 0) →
        (∀ l : Fin S.L, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ Δz : ∀ e : ↥(Hypergraph.cycleGraph K hK).edges, Fin (S.keyDim e) → F,
          (∀ e : ↥(Hypergraph.cycleGraph K hK).edges, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, S.enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ hk : k ∈ U1, S.enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0)) :
    ∀ (U1 C : Finset (Fin K)) (hU1 : K - 1 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin K → Fin (S.dihedralSymm K hK).L → F),
        (∀ c ∈ C, Δw c = 0) →
        (∀ l : Fin (S.dihedralSymm K hK).L, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ Δz : ∀ e : ↥(Hypergraph.cycleGraph K hK).edges, Fin ((S.dihedralSymm K hK).keyDim e) → F,
          (∀ e : ↥(Hypergraph.cycleGraph K hK).edges, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, (S.dihedralSymm K hK).enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ hk : k ∈ U1, (S.dihedralSymm K hK).enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0) :=
  LinearSecAgg.directSum_keyShift _ _ (fun g => S.relabel_isSecure (dihedralPerm K hK g) _ hks)

/-- Helper: `U1.card ≥ K - 1` on `Fin K` implies `U1 = univ` or `∃ d, U1 = univ.erase d`. -/
lemma finset_card_ge_pred_cases {K : ℕ} (U1 : Finset (Fin K)) (hU1 : K - 1 ≤ U1.card) :
    U1 = Finset.univ ∨ ∃ d : Fin K, U1 = Finset.univ.erase d := by
  by_cases hfull : U1.card = K
  · left; exact Finset.eq_univ_of_card U1 (by simpa using hfull)
  · right
    have hcard : U1.card = K - 1 := by
      have := Finset.card_le_univ U1; rw [Fintype.card_fin] at this; omega
    have hcompl : (Finset.univ \ U1).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcompl
    refine ⟨d, ?_⟩
    ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hx hxd; subst hxd
      exact (Finset.mem_sdiff.mp (hd ▸ Finset.mem_singleton_self x)).2 hx
    · intro hne; by_contra hx
      exact hne (Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩))

/-- Helper: for any `S` on `C_K`, `yDim` of `dihedralSymm K hK S` on `U1 = univ` equals
    `2 * ∑ u : Fin K, S.yDim univ _ u`. -/
lemma dihedralSymm_yDim_univ (K : ℕ) (hK : 4 ≤ K)
    (S : LinearSecAgg F (Hypergraph.cycleGraph K hK) (K - 1) 0)
    (hU1 : K - 1 ≤ (Finset.univ : Finset (Fin K)).card) (k : Fin K) :
    (S.dihedralSymm K hK).yDim Finset.univ hU1 k = 2 * ∑ u : Fin K, S.yDim Finset.univ hU1 u := by
  haveI : NeZero K := ⟨by omega⟩
  change ∑ g : Bool × Fin K, S.yDim (Finset.univ.map (dihedralPerm K hK g).symm.toEmbedding) _
    ((dihedralPerm K hK g).symm k) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have huniv : ∀ g : Bool × Fin K, Finset.univ.map (dihedralPerm K hK g).symm.toEmbedding = Finset.univ := by
    intro g; ext x; simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
    exact ⟨dihedralPerm K hK g x, (dihedralPerm K hK g).symm_apply_apply x⟩
  have hsum_false : ∑ s : Fin K, S.yDim (Finset.univ.map (dihedralPerm K hK (false, s)).symm.toEmbedding) (by simpa using hU1)
      ((dihedralPerm K hK (false, s)).symm k) = ∑ u : Fin K, S.yDim Finset.univ hU1 u := by
    have hbij : Function.Bijective (fun s : Fin K => (dihedralPerm K hK (false, s)).symm k) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro s1 s2 heq
      have h1 : finSub k s1.1 = finSub k s2.1 := heq
      have h2 := congrArg Fin.val h1
      simp only [finSub] at h2
      rw [Nat.mod_eq_of_lt s1.2, Nat.mod_eq_of_lt s2.2] at h2
      have h3 : (K - s1.1) % K = (K - s2.1) % K := Nat.ModEq.add_left_cancel' k.1 h2
      by_cases hs1 : s1.1 = 0 <;> by_cases hs2 : s2.1 = 0
      · exact Fin.ext (by omega)
      · rw [hs1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h3; omega
      · rw [hs2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h3; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3; exact Fin.ext (by omega)
    have hrewrite : ∀ s : Fin K,
        S.yDim (Finset.univ.map (dihedralPerm K hK (false, s)).symm.toEmbedding)
          (by simpa using hU1) ((dihedralPerm K hK (false, s)).symm k) =
        S.yDim Finset.univ hU1 ((dihedralPerm K hK (false, s)).symm k) := by
      intro s; congr 1; exact huniv (false, s)
    simp_rw [hrewrite]
    exact Equiv.sum_comp (Equiv.ofBijective _ hbij) (fun u => S.yDim Finset.univ hU1 u)
  have hsum_true : ∑ s : Fin K, S.yDim (Finset.univ.map (dihedralPerm K hK (true, s)).symm.toEmbedding) (by simpa using hU1)
      ((dihedralPerm K hK (true, s)).symm k) = ∑ u : Fin K, S.yDim Finset.univ hU1 u := by
    have hbij : Function.Bijective (fun s : Fin K => (dihedralPerm K hK (true, s)).symm k) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro s1 s2 heq
      have h1 : finSub s1 k.1 = finSub s2 k.1 := heq
      have h2 := congrArg Fin.val h1
      simp only [finSub] at h2
      have h3 : s1.1 % K = s2.1 % K := Nat.ModEq.add_right_cancel' (K - k.1 % K) h2
      rw [Nat.mod_eq_of_lt s1.2, Nat.mod_eq_of_lt s2.2] at h3
      exact Fin.ext h3
    have hrewrite : ∀ s : Fin K,
        S.yDim (Finset.univ.map (dihedralPerm K hK (true, s)).symm.toEmbedding)
          (by simpa using hU1) ((dihedralPerm K hK (true, s)).symm k) =
        S.yDim Finset.univ hU1 ((dihedralPerm K hK (true, s)).symm k) := by
      intro s; congr 1; exact huniv (true, s)
    simp_rw [hrewrite]
    exact Equiv.sum_comp (Equiv.ofBijective _ hbij) (fun u => S.yDim Finset.univ hU1 u)
  rw [hsum_true, hsum_false]; omega

/-- Helper: for any `S` on `C_K`, `yDim` of `dihedralSymm K hK S` on `U1 = univ.erase d` at
    `k = finAdd d r` (`1 ≤ r ≤ K - 1`) equals
    `∑ d' : Fin K, (S.yDim (univ.erase d') _ (finAdd d' r) + S.yDim (univ.erase d') _ (finSub d' r))`. -/
lemma dihedralSymm_yDim_erase (K : ℕ) (hK : 4 ≤ K)
    (S : LinearSecAgg F (Hypergraph.cycleGraph K hK) (K - 1) 0)
    (d : Fin K) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < K) :
    haveI : NeZero K := ⟨by omega⟩
    have hU1 : ∀ x : Fin K, K - 1 ≤ (Finset.univ.erase x).card := fun x => by simp
    (S.dihedralSymm K hK).yDim (Finset.univ.erase d) (hU1 d) (finAdd d r) =
      ∑ d' : Fin K, (S.yDim (Finset.univ.erase d') (hU1 d') (finAdd d' r) +
        S.yDim (Finset.univ.erase d') (hU1 d') (finSub d' r)) := by
  haveI : NeZero K := ⟨by omega⟩
  have hU1 : ∀ x : Fin K, K - 1 ≤ (Finset.univ.erase x).card := fun x => by simp
  change ∑ g : Bool × Fin K, S.yDim ((Finset.univ.erase d).map (dihedralPerm K hK g).symm.toEmbedding) _
    ((dihedralPerm K hK g).symm (finAdd d r)) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  have herase : ∀ g : Bool × Fin K,
      (Finset.univ.erase d).map (dihedralPerm K hK g).symm.toEmbedding =
        Finset.univ.erase ((dihedralPerm K hK g).symm d) := by
    intro g; ext x
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, had, rfl⟩ heq; exact had ((dihedralPerm K hK g).symm.injective heq)
    · intro hne; exact ⟨dihedralPerm K hK g x, fun heq => hne (by rw [← heq, (dihedralPerm K hK g).symm_apply_apply]),
        (dihedralPerm K hK g).symm_apply_apply x⟩
  have hsum_false : ∑ s : Fin K, S.yDim ((Finset.univ.erase d).map (dihedralPerm K hK (false, s)).symm.toEmbedding) (by simpa using hU1 d)
      ((dihedralPerm K hK (false, s)).symm (finAdd d r)) =
      ∑ d' : Fin K, S.yDim (Finset.univ.erase d') (hU1 d') (finAdd d' r) := by
    have hbij : Function.Bijective (fun s : Fin K => (dihedralPerm K hK (false, s)).symm d) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro s1 s2 heq
      have h2 := congrArg Fin.val (show finSub d s1.1 = finSub d s2.1 from heq)
      simp only [finSub] at h2; rw [Nat.mod_eq_of_lt s1.2, Nat.mod_eq_of_lt s2.2] at h2
      have h3 : (K - s1.1) % K = (K - s2.1) % K := Nat.ModEq.add_left_cancel' d.1 h2
      by_cases hs1 : s1.1 = 0 <;> by_cases hs2 : s2.1 = 0
      · exact Fin.ext (by omega)
      · rw [hs1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h3; omega
      · rw [hs2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h3; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3; exact Fin.ext (by omega)
    have hcomm : ∀ s : Fin K,
        (dihedralPerm K hK (false, s)).symm (finAdd d r) = finAdd ((dihedralPerm K hK (false, s)).symm d) r := by
      intro s; ext; simp only [dihedralPerm, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk, finAdd, finSub]
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    have hrew : ∀ s : Fin K,
        S.yDim ((Finset.univ.erase d).map (dihedralPerm K hK (false, s)).symm.toEmbedding)
          (by simpa using hU1 d) ((dihedralPerm K hK (false, s)).symm (finAdd d r)) =
        S.yDim (Finset.univ.erase ((dihedralPerm K hK (false, s)).symm d))
          (hU1 _) (finAdd ((dihedralPerm K hK (false, s)).symm d) r) := by
      intro s; rw [← hcomm s]; congr 1; exact herase (false, s)
    simp_rw [hrew]
    exact Equiv.sum_comp (Equiv.ofBijective _ hbij) (fun d' => S.yDim (Finset.univ.erase d') (hU1 d') (finAdd d' r))
  have hsum_true : ∑ s : Fin K, S.yDim ((Finset.univ.erase d).map (dihedralPerm K hK (true, s)).symm.toEmbedding) (by simpa using hU1 d)
      ((dihedralPerm K hK (true, s)).symm (finAdd d r)) =
      ∑ d' : Fin K, S.yDim (Finset.univ.erase d') (hU1 d') (finSub d' r) := by
    have hbij : Function.Bijective (fun s : Fin K => (dihedralPerm K hK (true, s)).symm d) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro s1 s2 heq
      have h2 := congrArg Fin.val (show finSub s1 d.1 = finSub s2 d.1 from heq)
      simp only [finSub] at h2
      have h3 : s1.1 % K = s2.1 % K := Nat.ModEq.add_right_cancel' (K - d.1 % K) h2
      rw [Nat.mod_eq_of_lt s1.2, Nat.mod_eq_of_lt s2.2] at h3
      exact Fin.ext h3
    have hcomm : ∀ s : Fin K,
        (dihedralPerm K hK (true, s)).symm (finAdd d r) = finSub ((dihedralPerm K hK (true, s)).symm d) r := by
      intro s; ext; simp only [dihedralPerm, Equiv.coe_fn_symm_mk, finAdd, finSub]
      rw [Nat.mod_mod, Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt d.2]
      rw [Nat.mod_add_mod]
      by_cases hlt : d.1 + r < K
      · rw [Nat.mod_eq_of_lt hlt]
        have hEq : s.1 + (K - d.1) + (K - r) = (s.1 + (K - (d.1 + r))) + K := by omega
        rw [hEq, Nat.add_mod_right]
      · have hmod : (d.1 + r) % K = d.1 + r - K := by
          rw [show d.1 + r = (d.1 + r - K) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hmod]
        have hEq : s.1 + (K - (d.1 + r - K)) = s.1 + (K - d.1) + (K - r) := by omega
        rw [hEq]
    have hrew : ∀ s : Fin K,
        S.yDim ((Finset.univ.erase d).map (dihedralPerm K hK (true, s)).symm.toEmbedding)
          (by simpa using hU1 d) ((dihedralPerm K hK (true, s)).symm (finAdd d r)) =
        S.yDim (Finset.univ.erase ((dihedralPerm K hK (true, s)).symm d))
          (hU1 _) (finSub ((dihedralPerm K hK (true, s)).symm d) r) := by
      intro s; rw [← hcomm s]; congr 1; exact herase (true, s)
    simp_rw [hrew]
    exact Equiv.sum_comp (Equiv.ofBijective _ hbij) (fun d' => S.yDim (Finset.univ.erase d') (hU1 d') (finSub d' r))
  rw [hsum_true, hsum_false, add_comm]

end CycleCombinators

-- ============================================================================
-- Section 2: `C_5` Achievability of `(1, 51/73)` over every `char(F) ≠ 2`
-- ============================================================================

/-- Zero-overhead cast for `Fin n → α` (reduces definitionally on application). -/
@[simp] def finCast {α : Type*} {n m : ℕ} (h : n = m) (v : Fin n → α) : Fin m → α :=
  fun i => v ⟨i.1, h ▸ i.2⟩

lemma c5_erase_ne_univ (i : Fin 5) : Finset.univ.erase i ≠ Finset.univ := by
  fin_cases i <;> decide

lemma c5_erase_eq_iff (i j : Fin 5) : Finset.univ.erase i = Finset.univ.erase j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

section C5Achievability

abbrev c5Graph : Hypergraph 5 := Hypergraph.cycleGraph 5 (by omega)

abbrev c5Edge (j : Fin 5) : ↥c5Graph.edges := cycleEdgeSub 5 (by omega) j

lemma c5Edge_bij : Function.Bijective c5Edge := by
  refine ⟨fun i j h => cycleEdge_inj 5 (by omega) (congrArg Subtype.val h), fun e => ?_⟩
  rcases Finset.mem_image.mp e.2 with ⟨i, _, hi⟩
  exact ⟨i, Subtype.ext hi⟩

/-- Helper: access key coordinate on `c5Edge j` from user `k`'s incident keys. -/
def getC5K {F : Type} {d : ℕ} {k : Fin 5}
    (z : ∀ e : {e : ↥c5Graph.edges // k ∈ e.1}, Fin d → F) (j : Fin 5) (hj : k ∈ (c5Edge j).1) :
    Fin d → F := z ⟨c5Edge j, hj⟩

/-- Helper: `Fin 2` dichotomy. -/
private lemma c5fin2_eq_01 (l : Fin 2) : l = 0 ∨ l = 1 := by fin_cases l <;> simp

/-- Helper: `Fin 5` cases for `U1 = univ.erase d`. -/
private lemma c5_U1_cases (U1 : Finset (Fin 5)) (hU1 : 4 ≤ U1.card) :
    U1 = Finset.univ ∨ U1 = Finset.univ.erase 0 ∨ U1 = Finset.univ.erase 1 ∨
    U1 = Finset.univ.erase 2 ∨ U1 = Finset.univ.erase 3 ∨ U1 = Finset.univ.erase 4 := by
  rcases finset_card_ge_pred_cases U1 hU1 with rfl | ⟨d, rfl⟩
  · exact Or.inl rfl
  · fin_cases d <;> simp

-- ----------------------------------------------------------------------------
-- Block 1 on `C_5`: `c5Mpair` (`L = 2`, `char(F) ≠ 2`, dihedral `(17/20, 7/20, 1/2)`)
-- ----------------------------------------------------------------------------
-- Key slot layout (`keyDim = 4` per edge `e_0..e_4`):
--   slot 0: `c_i` (shared 5-cycle key on `e_i`, `Y_u^{[5]} = c_{u-1} - c_u`)
--   slot 1: Layer 0 main mask key (`z_0` on `e_0`, `z_1` on `e_1`, `0` on `e_2`, `a_3` on `e_3`, `0` on `e_4`)
--   slot 2: Layer 1 (`T_miracle`) main mask key (`m_0` on `e_0`, `k_0` on `e_1`, `k_1` on `e_2`, `k_2` on `e_3`, `k_3` on `e_4`)
--   slot 3: Fresh dropout noises (`0` on `e_0`, `m_1` on `e_1`, `n_2` on `e_2`, `n_3` on `e_3`, `n_4` on `e_4`)

abbrev c5Mpair_yDim (U1 : Finset (Fin 5)) (k : Fin 5) : ℕ :=
  if U1 = Finset.univ then 1
  else if U1 = Finset.univ.erase 0 then
    match k with | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | _ => 0
  else if U1 = Finset.univ.erase 1 then
    match k with | 0 => 2 | 2 => 2 | 3 => 1 | 4 => 1 | _ => 0
  else if U1 = Finset.univ.erase 2 then
    match k with | 1 => 2 | 3 => 1 | 4 => 1 | _ => 0
  else if U1 = Finset.univ.erase 3 then
    match k with | 1 => 1 | 2 => 2 | 4 => 2 | _ => 0
  else if U1 = Finset.univ.erase 4 then
    match k with | 0 => 2 | 1 => 1 | 3 => 2 | _ => 0
  else 0

abbrev c5Mpair_enc1 (F : Type) [Field F] (k : Fin 5) (w : Fin 2 → F)
    (z : ∀ e : {e : ↥c5Graph.edges // k ∈ e.1}, Fin 4 → F) : Fin 2 → F :=
  match k with
  | 0 =>
    let c0 := getC5K z 0 (by decide) 0
    let z0 := getC5K z 0 (by decide) 1
    let c4 := getC5K z 4 (by decide) 0
    let k3 := getC5K z 4 (by decide) 2
    ![w 0 + z0 + c4, w 1 - k3 - c0]
  | 1 =>
    let z0 := getC5K z 0 (by decide) 1
    let z1 := getC5K z 1 (by decide) 1
    let k0 := getC5K z 1 (by decide) 2
    ![w 0 + z1 - z0, w 1 + k0]
  | 2 =>
    let c1 := getC5K z 1 (by decide) 0
    let z1 := getC5K z 1 (by decide) 1
    let k0 := getC5K z 1 (by decide) 2
    let c2 := getC5K z 2 (by decide) 0
    let k1 := getC5K z 2 (by decide) 2
    ![w 0 - z1 + c2, w 1 + c1 - k0 + k1]
  | 3 =>
    let k1 := getC5K z 2 (by decide) 2
    let a3 := getC5K z 3 (by decide) 1
    let k2 := getC5K z 3 (by decide) 2
    ![w 0 + a3, w 1 + k2 - k1]
  | 4 =>
    let c3 := getC5K z 3 (by decide) 0
    let a3 := getC5K z 3 (by decide) 1
    let k2 := getC5K z 3 (by decide) 2
    let k3 := getC5K z 4 (by decide) 2
    ![w 0 - 2 * c3 - a3, w 1 + k3 - k2]

abbrev c5Mpair_enc2 (F : Type) [Field F] (U1 : Finset (Fin 5)) (k : Fin 5)
    (z : ∀ e : {e : ↥c5Graph.edges // k ∈ e.1}, Fin 4 → F) : Fin (c5Mpair_yDim U1 k) → F :=
  if hfull : U1 = Finset.univ then
    finCast (by rw [hfull]; simp [c5Mpair_yDim]) (match k with
      | 0 => ![getC5K z 4 (by decide) 0 - getC5K z 0 (by decide) 0]
      | 1 => ![getC5K z 0 (by decide) 0 - getC5K z 1 (by decide) 0]
      | 2 => ![getC5K z 1 (by decide) 0 - getC5K z 2 (by decide) 0]
      | 3 => ![getC5K z 2 (by decide) 0 - getC5K z 3 (by decide) 0]
      | 4 => ![getC5K z 3 (by decide) 0 - getC5K z 4 (by decide) 0] : Fin 1 → F)
  else if h0 : U1 = Finset.univ.erase 0 then
    match k with
    | 1 => finCast (by rw [h0]; decide) (![-getC5K z 0 (by decide) 1] : Fin 1 → F)
    | 2 => finCast (by rw [h0]; decide) (![getC5K z 1 (by decide) 0] : Fin 1 → F)
    | 3 => finCast (by rw [h0]; decide) (![getC5K z 2 (by decide) 0 - 2 * getC5K z 3 (by decide) 0] : Fin 1 → F)
    | 4 => finCast (by rw [h0]; decide) (![getC5K z 4 (by decide) 2] : Fin 1 → F)
    | 0 => fun _ => 0
  else if h1 : U1 = Finset.univ.erase 1 then
    match k with
    | 0 => finCast (by rw [h1]; decide)
        (![getC5K z 0 (by decide) 1 + getC5K z 4 (by decide) 0 - getC5K z 4 (by decide) 3,
           -getC5K z 0 (by decide) 0] : Fin 2 → F)
    | 2 => finCast (by rw [h1]; decide)
        (![-getC5K z 1 (by decide) 1 + getC5K z 2 (by decide) 0 + getC5K z 2 (by decide) 3,
           getC5K z 1 (by decide) 0 - getC5K z 1 (by decide) 2] : Fin 2 → F)
    | 3 => finCast (by rw [h1]; decide)
        (![-2 * getC5K z 3 (by decide) 0 - getC5K z 2 (by decide) 3 + getC5K z 3 (by decide) 3] : Fin 1 → F)
    | 4 => finCast (by rw [h1]; decide)
        (![-getC5K z 3 (by decide) 3 + getC5K z 4 (by decide) 3] : Fin 1 → F)
    | 1 => fun _ => 0
  else if h2 : U1 = Finset.univ.erase 2 then
    match k with
    | 1 => finCast (by rw [h2]; decide)
        (![getC5K z 1 (by decide) 1, getC5K z 1 (by decide) 2 - getC5K z 0 (by decide) 0] : Fin 2 → F)
    | 3 => finCast (by rw [h2]; decide)
        (![-getC5K z 2 (by decide) 2] : Fin 1 → F)
    | 4 => finCast (by rw [h2]; decide)
        (![getC5K z 4 (by decide) 0 - 2 * getC5K z 3 (by decide) 0] : Fin 1 → F)
    | 0 => fun _ => 0
    | 2 => fun _ => 0
  else if h3 : U1 = Finset.univ.erase 3 then
    match k with
    | 1 => finCast (by rw [h3]; decide)
        (![-getC5K z 0 (by decide) 0 + getC5K z 1 (by decide) 3] : Fin 1 → F)
    | 2 => finCast (by rw [h3]; decide)
        (![getC5K z 2 (by decide) 0, getC5K z 1 (by decide) 0 + getC5K z 2 (by decide) 2 - getC5K z 1 (by decide) 3] : Fin 2 → F)
    | 4 => finCast (by rw [h3]; decide)
        (![getC5K z 4 (by decide) 0 - 2 * getC5K z 3 (by decide) 0 - getC5K z 3 (by decide) 1,
           -getC5K z 3 (by decide) 2] : Fin 2 → F)
    | 0 => fun _ => 0
    | 3 => fun _ => 0
  else if h4 : U1 = Finset.univ.erase 4 then
    match k with
    | 0 => finCast (by rw [h4]; decide)
        (![getC5K z 4 (by decide) 0,
           -getC5K z 0 (by decide) 0 - getC5K z 4 (by decide) 2 + getC5K z 0 (by decide) 2] : Fin 2 → F)
    | 1 => finCast (by rw [h4]; decide)
        (![getC5K z 1 (by decide) 0 - getC5K z 0 (by decide) 2] : Fin 1 → F)
    | 3 => finCast (by rw [h4]; decide)
        (![getC5K z 2 (by decide) 0 + getC5K z 3 (by decide) 1, getC5K z 3 (by decide) 2] : Fin 2 → F)
    | 2 => fun _ => 0
    | 4 => fun _ => 0
  else fun _ => 0

abbrev c5Mpair (F : Type) [Field F] [Fintype F] [DecidableEq F] : LinearSecAgg F c5Graph 4 0 where
  L := 2
  hL := by omega
  xDim := fun _ => 2
  yDim := fun U1 _ k => c5Mpair_yDim U1 k
  keyDim := fun _ => 4
  enc1 := c5Mpair_enc1 F
  enc1_add := fun k w1 w2 z1 z2 => by
    funext l; fin_cases k <;> rcases c5fin2_eq_01 l with rfl | rfl <;> simp [c5Mpair_enc1, getC5K] <;> ring
  enc2 := fun U1 _ k _ _ z => c5Mpair_enc2 F U1 k z
  enc2_add := fun U1 hU1 k _ _ _ z1 z2 => by
    rcases c5_U1_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl | rfl
    · funext l; fin_cases k <;> (fin_cases l <;> (simp [c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring))
    · funext l; fin_cases k <;>
        (try exact absurd l.2 (by decide)) <;>
        (fin_cases l <;> (simp [c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring))
    · funext l; fin_cases k <;>
        (try exact absurd l.2 (by decide)) <;>
        (fin_cases l <;> simp [c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ] <;> try ring)
    · funext l; fin_cases k <;>
        (try exact absurd l.2 (by decide)) <;>
        (fin_cases l <;> simp [c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ] <;> try ring)
    · funext l; fin_cases k <;>
        (try exact absurd l.2 (by decide)) <;>
        (fin_cases l <;> simp [c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ] <;> try ring)
    · funext l; fin_cases k <;>
        (try exact absurd l.2 (by decide)) <;>
        (fin_cases l <;> simp [c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ] <;> try ring)

/-- `c5Mpair` is decodable over every field `F` (actually needs no `2⁻¹` for decoding!). -/
lemma c5Mpair_dec (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∀ (U1 U2 : Finset (Fin 5)) (hU1 : 4 ≤ U1.card) (hsub : U2 ⊆ U1), 4 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin ((c5Mpair F).xDim k.1) → F) ×
               (∀ k : ↥U2, Fin ((c5Mpair F).yDim U1 hU1 k.1) → F)) → (Fin 2 → F),
        ∀ ω : (c5Mpair F).toSecAggScheme.Omega,
          dec ((c5Mpair F).toSecAggScheme.XSet U1 ω, (c5Mpair F).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (c5Mpair F).toSecAggScheme.Sigma U1 ω := by
  intro U1 U2 hU1 hsub hU2
  rcases c5_U1_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `U1 = univ`: `U2` has size ≥ 4, so at most one `d` is missing; `∑ Y_u = 0` recovers all 5 `Y_u`!
    rcases c5_U1_cases U2 hU2 with rfl | rfl | rfl | rfl | rfl | rfl
    · -- `U2 = univ`: `Y_3 - Y_4 = c2 - 2 c3 + c4` (Layer 0), `-Y_1 = c1 - c0` (Layer 1)
      refine ⟨fun p =>
        let X := p.1; let Y := p.2
        ![(∑ k : Fin 5, X ⟨k, Finset.mem_univ _⟩ 0) - (Y ⟨3, Finset.mem_univ _⟩ ⟨0, by (try dsimp); decide⟩ - Y ⟨4, Finset.mem_univ _⟩ ⟨0, by (try dsimp); decide⟩),
          (∑ k : Fin 5, X ⟨k, Finset.mem_univ _⟩ 1) + Y ⟨1, Finset.mem_univ _⟩ ⟨0, by (try dsimp); decide⟩], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 4 → F) (l : Fin 2),
          let X (k : Fin 5) := c5Mpair_enc1 F k (w k) (fun e => z e.1)
          let Y (k : Fin 5) := c5Mpair_enc2 F Finset.univ k (fun e => z e.1)
          ![(∑ k : Fin 5, X k 0) - (Y 3 ⟨0, by (try dsimp); decide⟩ - Y 4 ⟨0, by (try dsimp); decide⟩),
            (∑ k : Fin 5, X k 1) + Y 1 ⟨0, by (try dsimp); decide⟩] l = ∑ k : Fin 5, w k l := by
        intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
          (simp [Fin.sum_univ_five, c5Mpair_enc1, c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring)
      funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
    · -- `U2 = univ.erase 0`: `Y_1, Y_3, Y_4` are all present!
      refine ⟨fun p =>
        let X := p.1; let Y := p.2
        ![(∑ k : Fin 5, X ⟨k, Finset.mem_univ _⟩ 0) - (Y ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩ - Y ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩),
          (∑ k : Fin 5, X ⟨k, Finset.mem_univ _⟩ 1) + Y ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 4 → F) (l : Fin 2),
          let X (k : Fin 5) := c5Mpair_enc1 F k (w k) (fun e => z e.1)
          let Y (k : Fin 5) := c5Mpair_enc2 F Finset.univ k (fun e => z e.1)
          ![(∑ k : Fin 5, X k 0) - (Y 3 ⟨0, by (try dsimp); decide⟩ - Y 4 ⟨0, by (try dsimp); decide⟩),
            (∑ k : Fin 5, X k 1) + Y 1 ⟨0, by (try dsimp); decide⟩] l = ∑ k : Fin 5, w k l := by
        intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
          (simp [Fin.sum_univ_five, c5Mpair_enc1, c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring)
      funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
    · -- `U2 = univ.erase 1`: `Y_1 = -(Y_0 + Y_2 + Y_3 + Y_4)`
      refine ⟨fun p =>
        let X := p.1; let Y := p.2
        ![(∑ k : Fin 5, X ⟨k, Finset.mem_univ _⟩ 0) - (Y ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩ - Y ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩),
          (∑ k : Fin 5, X ⟨k, Finset.mem_univ _⟩ 1) - (Y ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 4 → F) (l : Fin 2),
          let X (k : Fin 5) := c5Mpair_enc1 F k (w k) (fun e => z e.1)
          let Y (k : Fin 5) := c5Mpair_enc2 F Finset.univ k (fun e => z e.1)
          ![(∑ k : Fin 5, X k 0) - (Y 3 ⟨0, by (try dsimp); decide⟩ - Y 4 ⟨0, by (try dsimp); decide⟩),
            (∑ k : Fin 5, X k 1) - (Y 0 ⟨0, by (try dsimp); decide⟩ + Y 2 ⟨0, by (try dsimp); decide⟩ + Y 3 ⟨0, by (try dsimp); decide⟩ + Y 4 ⟨0, by (try dsimp); decide⟩)] l = ∑ k : Fin 5, w k l := by
        intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
          (simp [Fin.sum_univ_five, c5Mpair_enc1, c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring)
      funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
    · -- `U2 = univ.erase 2`: `Y_1, Y_3, Y_4` are all present!
      refine ⟨fun p =>
        let X := p.1; let Y := p.2
        ![(∑ k : Fin 5, X ⟨k, Finset.mem_univ _⟩ 0) - (Y ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩ - Y ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩),
          (∑ k : Fin 5, X ⟨k, Finset.mem_univ _⟩ 1) + Y ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 4 → F) (l : Fin 2),
          let X (k : Fin 5) := c5Mpair_enc1 F k (w k) (fun e => z e.1)
          let Y (k : Fin 5) := c5Mpair_enc2 F Finset.univ k (fun e => z e.1)
          ![(∑ k : Fin 5, X k 0) - (Y 3 ⟨0, by (try dsimp); decide⟩ - Y 4 ⟨0, by (try dsimp); decide⟩),
            (∑ k : Fin 5, X k 1) + Y 1 ⟨0, by (try dsimp); decide⟩] l = ∑ k : Fin 5, w k l := by
        intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
          (simp [Fin.sum_univ_five, c5Mpair_enc1, c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring)
      funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
    · -- `U2 = univ.erase 3`: `Y_3 = -(Y_0 + Y_1 + Y_2 + Y_4)`
      refine ⟨fun p =>
        let X := p.1; let Y := p.2
        ![(∑ k : Fin 5, X ⟨k, Finset.mem_univ _⟩ 0) + (Y ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + 2 * Y ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩),
          (∑ k : Fin 5, X ⟨k, Finset.mem_univ _⟩ 1) + Y ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 4 → F) (l : Fin 2),
          let X (k : Fin 5) := c5Mpair_enc1 F k (w k) (fun e => z e.1)
          let Y (k : Fin 5) := c5Mpair_enc2 F Finset.univ k (fun e => z e.1)
          ![(∑ k : Fin 5, X k 0) + (Y 0 ⟨0, by (try dsimp); decide⟩ + Y 1 ⟨0, by (try dsimp); decide⟩ + Y 2 ⟨0, by (try dsimp); decide⟩ + 2 * Y 4 ⟨0, by (try dsimp); decide⟩),
            (∑ k : Fin 5, X k 1) + Y 1 ⟨0, by (try dsimp); decide⟩] l = ∑ k : Fin 5, w k l := by
        intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
          (simp [Fin.sum_univ_five, c5Mpair_enc1, c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring)
      funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
    · -- `U2 = univ.erase 4`: `Y_4 = -(Y_0 + Y_1 + Y_2 + Y_3)`
      refine ⟨fun p =>
        let X := p.1; let Y := p.2
        ![(∑ k : Fin 5, X ⟨k, Finset.mem_univ _⟩ 0) - (2 * Y ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩),
          (∑ k : Fin 5, X ⟨k, Finset.mem_univ _⟩ 1) + Y ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 4 → F) (l : Fin 2),
          let X (k : Fin 5) := c5Mpair_enc1 F k (w k) (fun e => z e.1)
          let Y (k : Fin 5) := c5Mpair_enc2 F Finset.univ k (fun e => z e.1)
          ![(∑ k : Fin 5, X k 0) - (2 * Y 3 ⟨0, by (try dsimp); decide⟩ + Y 0 ⟨0, by (try dsimp); decide⟩ + Y 1 ⟨0, by (try dsimp); decide⟩ + Y 2 ⟨0, by (try dsimp); decide⟩),
            (∑ k : Fin 5, X k 1) + Y 1 ⟨0, by (try dsimp); decide⟩] l = ∑ k : Fin 5, w k l := by
        intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
          (simp [Fin.sum_univ_five, c5Mpair_enc1, c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring)
      funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · -- `U1 = univ.erase 0`: `U2 = U1`
    have hEq : U2 = Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      ![(X ⟨1, by (try dsimp); decide⟩ 0 + X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 0 + X ⟨4, by decide⟩ 0) - (Y ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩),
        (X ⟨1, by (try dsimp); decide⟩ 1 + X ⟨2, by decide⟩ 1 + X ⟨3, by decide⟩ 1 + X ⟨4, by decide⟩ 1) - (Y ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 4 → F) (l : Fin 2),
        let X (k : Fin 5) := c5Mpair_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 5) := c5Mpair_enc2 F (Finset.univ.erase 0) k (fun e => z e.1)
        ![(X 1 0 + X 2 0 + X 3 0 + X 4 0) - (Y 1 ⟨0, by (try dsimp); decide⟩ + Y 3 ⟨0, by (try dsimp); decide⟩),
          (X 1 1 + X 2 1 + X 3 1 + X 4 1) - (Y 2 ⟨0, by (try dsimp); decide⟩ + Y 4 ⟨0, by (try dsimp); decide⟩)] l = ∑ k ∈ Finset.univ.erase 0, w k l := by
      intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5Mpair_enc1, c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring)
    funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · -- `U1 = univ.erase 1`
    have hEq : U2 = Finset.univ.erase 1 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      ![(X ⟨0, by (try dsimp); decide⟩ 0 + X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 0 + X ⟨4, by decide⟩ 0) -
          (Y ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩),
        (X ⟨0, by (try dsimp); decide⟩ 1 + X ⟨2, by decide⟩ 1 + X ⟨3, by decide⟩ 1 + X ⟨4, by decide⟩ 1) -
          (Y ⟨0, by (try dsimp); decide⟩ ⟨1, by (try dsimp); decide⟩ + Y ⟨2, by decide⟩ ⟨1, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 4 → F) (l : Fin 2),
        let X (k : Fin 5) := c5Mpair_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 5) := c5Mpair_enc2 F (Finset.univ.erase 1) k (fun e => z e.1)
        ![(X 0 0 + X 2 0 + X 3 0 + X 4 0) - (Y 0 ⟨0, by (try dsimp); decide⟩ + Y 2 ⟨0, by (try dsimp); decide⟩ + Y 3 ⟨0, by (try dsimp); decide⟩ + Y 4 ⟨0, by (try dsimp); decide⟩),
          (X 0 1 + X 2 1 + X 3 1 + X 4 1) - (Y 0 ⟨1, by (try dsimp); decide⟩ + Y 2 ⟨1, by (try dsimp); decide⟩)] l = ∑ k ∈ Finset.univ.erase 1, w k l := by
      intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5Mpair_enc1, c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring)
    funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · -- `U1 = univ.erase 2`
    have hEq : U2 = Finset.univ.erase 2 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      ![(X ⟨0, by (try dsimp); decide⟩ 0 + X ⟨1, by (try dsimp); decide⟩ 0 + X ⟨3, by decide⟩ 0 + X ⟨4, by decide⟩ 0) - (Y ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩),
        (X ⟨0, by (try dsimp); decide⟩ 1 + X ⟨1, by (try dsimp); decide⟩ 1 + X ⟨3, by decide⟩ 1 + X ⟨4, by decide⟩ 1) - (Y ⟨1, by (try dsimp); decide⟩ ⟨1, by (try dsimp); decide⟩ + Y ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 4 → F) (l : Fin 2),
        let X (k : Fin 5) := c5Mpair_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 5) := c5Mpair_enc2 F (Finset.univ.erase 2) k (fun e => z e.1)
        ![(X 0 0 + X 1 0 + X 3 0 + X 4 0) - (Y 1 ⟨0, by (try dsimp); decide⟩ + Y 4 ⟨0, by (try dsimp); decide⟩),
          (X 0 1 + X 1 1 + X 3 1 + X 4 1) - (Y 1 ⟨1, by (try dsimp); decide⟩ + Y 3 ⟨0, by (try dsimp); decide⟩)] l = ∑ k ∈ Finset.univ.erase 2, w k l := by
      intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5Mpair_enc1, c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring)
    funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · -- `U1 = univ.erase 3`
    have hEq : U2 = Finset.univ.erase 3 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      ![(X ⟨0, by (try dsimp); decide⟩ 0 + X ⟨1, by (try dsimp); decide⟩ 0 + X ⟨2, by decide⟩ 0 + X ⟨4, by decide⟩ 0) - (Y ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩),
        (X ⟨0, by (try dsimp); decide⟩ 1 + X ⟨1, by (try dsimp); decide⟩ 1 + X ⟨2, by decide⟩ 1 + X ⟨4, by decide⟩ 1) -
          (Y ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨2, by decide⟩ ⟨1, by (try dsimp); decide⟩ + Y ⟨4, by decide⟩ ⟨1, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 4 → F) (l : Fin 2),
        let X (k : Fin 5) := c5Mpair_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 5) := c5Mpair_enc2 F (Finset.univ.erase 3) k (fun e => z e.1)
        ![(X 0 0 + X 1 0 + X 2 0 + X 4 0) - (Y 2 ⟨0, by (try dsimp); decide⟩ + Y 4 ⟨0, by (try dsimp); decide⟩),
          (X 0 1 + X 1 1 + X 2 1 + X 4 1) - (Y 1 ⟨0, by (try dsimp); decide⟩ + Y 2 ⟨1, by (try dsimp); decide⟩ + Y 4 ⟨1, by (try dsimp); decide⟩)] l = ∑ k ∈ Finset.univ.erase 3, w k l := by
      intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5Mpair_enc1, c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring)
    funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · -- `U1 = univ.erase 4`
    have hEq : U2 = Finset.univ.erase 4 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      ![(X ⟨0, by (try dsimp); decide⟩ 0 + X ⟨1, by (try dsimp); decide⟩ 0 + X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 0) - (Y ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩),
        (X ⟨0, by (try dsimp); decide⟩ 1 + X ⟨1, by (try dsimp); decide⟩ 1 + X ⟨2, by decide⟩ 1 + X ⟨3, by decide⟩ 1) -
          (Y ⟨0, by (try dsimp); decide⟩ ⟨1, by (try dsimp); decide⟩ + Y ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + Y ⟨3, by decide⟩ ⟨1, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 4 → F) (l : Fin 2),
        let X (k : Fin 5) := c5Mpair_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 5) := c5Mpair_enc2 F (Finset.univ.erase 4) k (fun e => z e.1)
        ![(X 0 0 + X 1 0 + X 2 0 + X 3 0) - (Y 0 ⟨0, by (try dsimp); decide⟩ + Y 3 ⟨0, by (try dsimp); decide⟩),
          (X 0 1 + X 1 1 + X 2 1 + X 3 1) - (Y 0 ⟨1, by (try dsimp); decide⟩ + Y 1 ⟨0, by (try dsimp); decide⟩ + Y 3 ⟨1, by (try dsimp); decide⟩)] l = ∑ k ∈ Finset.univ.erase 4, w k l := by
      intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5Mpair_enc1, c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring)
    funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l

/-- `c5Mpair` satisfies delayed-dropout key-shift security over every `F` with `char(F) ≠ 2`. -/
lemma c5Mpair_keyShift (F : Type) [Field F] [Fintype F] [DecidableEq F] [NeZero (2 : F)] :
    ∀ (U1 C : Finset (Fin 5)) (hU1 : 4 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin 5 → Fin 2 → F),
        (∀ c ∈ C, Δw c = 0) →
        (∀ l : Fin 2, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ Δz : ∀ e : ↥c5Graph.edges, Fin 4 → F,
          (∀ e : ↥c5Graph.edges, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin 5, c5Mpair_enc1 F k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin 5, ∀ _hk : k ∈ U1, c5Mpair_enc2 F U1 k (fun e => Δz e.1) = 0) := by
  have h2ne : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  intro U1 C hU1 hC Δw _ hsum
  have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hC)
  subst hC0
  simp only [Finset.sdiff_empty] at hsum
  have hs0 := hsum 0; have hs1 := hsum 1
  let mkZ (f : Fin 5 → Fin 4 → F) : ∀ e : ↥c5Graph.edges, Fin 4 → F := fun e => f (c5Edge_bij.2 e).choose
  have hmkZ : ∀ f j, mkZ f (c5Edge j) = f j := fun f j => by
    have hc : (c5Edge_bij.2 (c5Edge j)).choose = j := c5Edge_bij.1 (c5Edge_bij.2 (c5Edge j)).choose_spec
    simp only [mkZ, hc]
  rcases c5_U1_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `U1 = univ`: `c_0 = ... = c_4 = c := -2⁻¹ * (Δw 0 0 + Δw 1 0 + Δw 2 0)`
    rw [Fin.sum_univ_five] at hs0 hs1
    let c : F := -2⁻¹ * (Δw 0 0 + Δw 1 0 + Δw 2 0)
    let f : Fin 5 → Fin 4 → F := fun j =>
      match j with
      | 0 => ![c, -Δw 0 0 - c, 0, 0]
      | 1 => ![c, -Δw 0 0 - Δw 1 0 - c, -Δw 1 1, 0]
      | 2 => ![c, 0, -Δw 1 1 - Δw 2 1 - c, 0]
      | 3 => ![c, -Δw 3 0, -Δw 1 1 - Δw 2 1 - Δw 3 1 - c, 0]
      | 4 => ![c, 0, Δw 0 1 - c, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases k <;> rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5Mpair_enc1, getC5K, hmkZ, f, c]; (try field_simp [h2ne]); (first | done | (linear_combination hs0; done) | (linear_combination -hs0; done) | (linear_combination hs1; done) | (linear_combination -hs1; done) | (linear_combination 2 * hs0; done) | (linear_combination -2 * hs0; done) | (linear_combination 2 * hs1; done) | (linear_combination -2 * hs1; done) | ring))
    · intro k _; funext l; fin_cases k <;>
        (fin_cases l <;> (simp [c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f]))
  · -- `U1 = univ.erase 0`
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0 hs1
    let c2 : F := -Δw 2 0 - Δw 1 0
    let f : Fin 5 → Fin 4 → F := fun j =>
      match j with
      | 0 => ![Δw 0 1, 0, 0, 0]
      | 1 => ![0, -Δw 1 0, -Δw 1 1, 0]
      | 2 => ![c2, 0, -Δw 1 1 - Δw 2 1, 0]
      | 3 => ![2⁻¹ * c2, -Δw 3 0, -Δw 1 1 - Δw 2 1 - Δw 3 1, 0]
      | 4 => ![-Δw 0 0, 0, 0, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases k <;> rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5Mpair_enc1, getC5K, hmkZ, f, c2]; (try field_simp [h2ne]); (first | done | (linear_combination hs0; done) | (linear_combination -hs0; done) | (linear_combination hs1; done) | (linear_combination -hs1; done) | (linear_combination 2 * hs0; done) | (linear_combination -2 * hs0; done) | (linear_combination 2 * hs1; done) | (linear_combination -2 * hs1; done) | ring))
    · intro k hk; funext l; fin_cases k <;>
        (try exact absurd hk (by decide)) <;>
        (fin_cases l <;> (simp [c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f, c2]; (try field_simp [h2ne]); (first | done | linear_combination 0)))
  · -- `U1 = univ.erase 1`
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0 hs1
    let f : Fin 5 → Fin 4 → F := fun j =>
      match j with
      | 0 => ![0, 0, 0, 0]
      | 1 => ![-Δw 1 1, -Δw 1 0, -Δw 1 1, 0]
      | 2 => ![-Δw 2 0 - Δw 1 0, 0, -Δw 2 1, Δw 2 0]
      | 3 => ![2⁻¹ * (Δw 3 0 + Δw 4 0), -Δw 3 0, -Δw 2 1 - Δw 3 1, Δw 2 0 + Δw 3 0 + Δw 4 0]
      | 4 => ![-Δw 0 0, 0, Δw 0 1, -Δw 0 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases k <;> rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5Mpair_enc1, getC5K, hmkZ, f]; (try field_simp [h2ne]); (first | done | (linear_combination hs0; done) | (linear_combination -hs0; done) | (linear_combination hs1; done) | (linear_combination -hs1; done) | (linear_combination 2 * hs0; done) | (linear_combination -2 * hs0; done) | (linear_combination 2 * hs1; done) | (linear_combination -2 * hs1; done) | ring))
    · intro k hk; funext l; fin_cases k <;>
        (try exact absurd hk (by decide)) <;>
        (fin_cases l <;> (simp [c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f]; (try field_simp [h2ne]); (first | done | (linear_combination hs0; done) | (linear_combination -hs0; done) | (linear_combination hs1; done) | (linear_combination -hs1; done) | (linear_combination 2 * hs0; done) | (linear_combination -2 * hs0; done) | (linear_combination 2 * hs1; done) | (linear_combination -2 * hs1; done) | ring)))
  · -- `U1 = univ.erase 2`
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0 hs1
    let c4 : F := -Δw 0 0 - Δw 1 0
    let f : Fin 5 → Fin 4 → F := fun j =>
      match j with
      | 0 => ![-Δw 1 1, Δw 1 0, 0, 0]
      | 1 => ![-Δw 2 1 - Δw 1 1, 0, -Δw 1 1, 0]
      | 2 => ![-Δw 2 0, 0, 0, 0]
      | 3 => ![2⁻¹ * c4, -Δw 3 0, -Δw 3 1, 0]
      | 4 => ![c4, 0, Δw 0 1 + Δw 1 1, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases k <;> rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5Mpair_enc1, getC5K, hmkZ, f, c4]; (try field_simp [h2ne]); (first | done | (linear_combination hs0; done) | (linear_combination -hs0; done) | (linear_combination hs1; done) | (linear_combination -hs1; done) | (linear_combination 2 * hs0; done) | (linear_combination -2 * hs0; done) | (linear_combination 2 * hs1; done) | (linear_combination -2 * hs1; done) | ring))
    · intro k hk; funext l; fin_cases k <;>
        (try exact absurd hk (by decide)) <;>
        (fin_cases l <;> (simp [c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f, c4]; (try field_simp [h2ne]); (first | done | linear_combination 0)))
  · -- `U1 = univ.erase 3`
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0 hs1
    let f : Fin 5 → Fin 4 → F := fun j =>
      match j with
      | 0 => ![Δw 0 1 + Δw 4 1, Δw 1 0 + Δw 2 0, 0, 0]
      | 1 => ![-Δw 1 1 - Δw 2 1 - Δw 3 1, Δw 2 0, -Δw 1 1, Δw 0 1 + Δw 4 1]
      | 2 => ![0, 0, Δw 3 1, 0]
      | 3 => ![2⁻¹ * (Δw 4 0 + Δw 3 0), -Δw 3 0, 0, 0]
      | 4 => ![Δw 4 0, 0, -Δw 4 1, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases k <;> rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5Mpair_enc1, getC5K, hmkZ, f]; (try field_simp [h2ne]); (first | done | (linear_combination hs0; done) | (linear_combination -hs0; done) | (linear_combination hs1; done) | (linear_combination -hs1; done) | (linear_combination 2 * hs0; done) | (linear_combination -2 * hs0; done) | (linear_combination 2 * hs1; done) | (linear_combination -2 * hs1; done) | ring))
    · intro k hk; funext l; fin_cases k <;>
        (try exact absurd hk (by decide)) <;>
        (fin_cases l <;> (simp [c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f]; (try field_simp [h2ne]); (first | done | (linear_combination hs0; done) | (linear_combination -hs0; done) | (linear_combination hs1; done) | (linear_combination -hs1; done) | (linear_combination 2 * hs0; done) | (linear_combination -2 * hs0; done) | (linear_combination 2 * hs1; done) | (linear_combination -2 * hs1; done) | ring)))
  · -- `U1 = univ.erase 4`
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0 hs1
    let f : Fin 5 → Fin 4 → F := fun j =>
      match j with
      | 0 => ![Δw 0 1 - (-Δw 4 1), -Δw 0 0, -Δw 1 1 - Δw 2 1 - Δw 3 1, 0]
      | 1 => ![-Δw 1 1 - Δw 2 1 - Δw 3 1, -Δw 0 0 - Δw 1 0, -Δw 1 1, 0]
      | 2 => ![Δw 3 0, 0, Δw 3 1, 0]
      | 3 => ![2⁻¹ * (Δw 4 0 + Δw 3 0), -Δw 3 0, 0, 0]
      | 4 => ![0, 0, -Δw 4 1, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases k <;> rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5Mpair_enc1, getC5K, hmkZ, f]; (try field_simp [h2ne]); (first | done | (linear_combination hs0; done) | (linear_combination -hs0; done) | (linear_combination hs1; done) | (linear_combination -hs1; done) | (linear_combination 2 * hs0; done) | (linear_combination -2 * hs0; done) | (linear_combination 2 * hs1; done) | (linear_combination -2 * hs1; done) | ring))
    · intro k hk; funext l; fin_cases k <;>
        (try exact absurd hk (by decide)) <;>
        (fin_cases l <;> (simp [c5Mpair_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f]; (try field_simp [h2ne]); (first | done | (linear_combination hs0; done) | (linear_combination -hs0; done) | (linear_combination hs1; done) | (linear_combination -hs1; done) | (linear_combination 2 * hs0; done) | (linear_combination -2 * hs0; done) | (linear_combination 2 * hs1; done) | (linear_combination -2 * hs1; done) | ring)))

-- ----------------------------------------------------------------------------
-- Block 2 on `C_5`: `c5S2Star` (`L = 1`, all `F`, dihedral `(3/5, 9/10, 1)`)
-- ----------------------------------------------------------------------------
-- Key slot layout (`keyDim = 3` per edge `e_0..e_4`):
--   slot 0: `c_i` (5-cycle key on `e_i`)
--   slot 1: main mask key (`0` on `e_0`, `a_1` on `e_1`, `0` on `e_2`, `b_3` on `e_3`, `b_4` on `e_4`)
--   slot 2: dropout chain noise `q_i` on `e_i`

abbrev c5S2Star_yDim (U1 : Finset (Fin 5)) (k : Fin 5) : ℕ :=
  if U1 = Finset.univ then 1
  else if U1 = Finset.univ.erase 0 then match k with | 2 => 1 | 3 => 1 | 4 => 1 | _ => 0
  else if U1 = Finset.univ.erase 1 then match k with | 2 => 1 | 3 => 1 | 4 => 1 | _ => 0
  else if U1 = Finset.univ.erase 2 then match k with | 0 => 1 | 1 => 1 | _ => 0
  else if U1 = Finset.univ.erase 3 then match k with | 4 => 1 | 0 => 1 | 1 => 1 | _ => 0
  else if U1 = Finset.univ.erase 4 then match k with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | _ => 0
  else 0

abbrev c5S2Star_enc1 (F : Type) [Field F] (k : Fin 5) (w : Fin 1 → F)
    (z : ∀ e : {e : ↥c5Graph.edges // k ∈ e.1}, Fin 3 → F) : Fin 1 → F :=
  match k with
  | 0 => ![w 0 - getC5K z 4 (by decide) 1 - getC5K z 4 (by decide) 0]
  | 1 => ![w 0 + getC5K z 1 (by decide) 1]
  | 2 => ![w 0 + getC5K z 1 (by decide) 0 - getC5K z 1 (by decide) 1]
  | 3 => ![w 0 + getC5K z 3 (by decide) 1]
  | 4 => ![w 0 + getC5K z 4 (by decide) 1 - getC5K z 3 (by decide) 1]

abbrev c5S2Star_enc2 (F : Type) [Field F] (U1 : Finset (Fin 5)) (k : Fin 5)
    (z : ∀ e : {e : ↥c5Graph.edges // k ∈ e.1}, Fin 3 → F) : Fin (c5S2Star_yDim U1 k) → F :=
  if hfull : U1 = Finset.univ then
    finCast (by rw [hfull]; simp [c5S2Star_yDim]) (match k with
      | 0 => ![getC5K z 4 (by decide) 0 - getC5K z 0 (by decide) 0]
      | 1 => ![getC5K z 0 (by decide) 0 - getC5K z 1 (by decide) 0]
      | 2 => ![getC5K z 1 (by decide) 0 - getC5K z 2 (by decide) 0]
      | 3 => ![getC5K z 2 (by decide) 0 - getC5K z 3 (by decide) 0]
      | 4 => ![getC5K z 3 (by decide) 0 - getC5K z 4 (by decide) 0] : Fin 1 → F)
  else if h0 : U1 = Finset.univ.erase 0 then
    match k with
    | 2 => finCast (by rw [h0]; decide) (![getC5K z 1 (by decide) 0 + getC5K z 2 (by decide) 2] : Fin 1 → F)
    | 3 => finCast (by rw [h0]; decide) (![-getC5K z 2 (by decide) 2 + getC5K z 3 (by decide) 2] : Fin 1 → F)
    | 4 => finCast (by rw [h0]; decide) (![getC5K z 4 (by decide) 1 - getC5K z 3 (by decide) 2] : Fin 1 → F)
    | 0 => fun _ => 0
    | 1 => fun _ => 0
  else if h1 : U1 = Finset.univ.erase 1 then
    match k with
    | 2 => finCast (by rw [h1]; decide) (![getC5K z 1 (by decide) 0 - getC5K z 1 (by decide) 1 + getC5K z 2 (by decide) 2] : Fin 1 → F)
    | 3 => finCast (by rw [h1]; decide) (![-getC5K z 2 (by decide) 2 + getC5K z 3 (by decide) 2] : Fin 1 → F)
    | 4 => finCast (by rw [h1]; decide) (![-getC5K z 4 (by decide) 0 - getC5K z 3 (by decide) 2] : Fin 1 → F)
    | 0 => fun _ => 0
    | 1 => fun _ => 0
  else if h2 : U1 = Finset.univ.erase 2 then
    match k with
    | 0 => finCast (by rw [h2]; decide) (![-getC5K z 4 (by decide) 0 + getC5K z 0 (by decide) 2] : Fin 1 → F)
    | 1 => finCast (by rw [h2]; decide) (![getC5K z 1 (by decide) 1 - getC5K z 0 (by decide) 2] : Fin 1 → F)
    | 2 => fun _ => 0
    | 3 => fun _ => 0
    | 4 => fun _ => 0
  else if h3 : U1 = Finset.univ.erase 3 then
    match k with
    | 4 => finCast (by rw [h3]; decide) (![-getC5K z 3 (by decide) 1 - getC5K z 4 (by decide) 0 + getC5K z 4 (by decide) 2] : Fin 1 → F)
    | 0 => finCast (by rw [h3]; decide) (![-getC5K z 4 (by decide) 2 + getC5K z 0 (by decide) 2] : Fin 1 → F)
    | 1 => finCast (by rw [h3]; decide) (![getC5K z 1 (by decide) 0 - getC5K z 0 (by decide) 2] : Fin 1 → F)
    | 2 => fun _ => 0
    | 3 => fun _ => 0
  else if h4 : U1 = Finset.univ.erase 4 then
    match k with
    | 0 => finCast (by rw [h4]; decide) (![-getC5K z 4 (by decide) 1 - getC5K z 4 (by decide) 0 + getC5K z 0 (by decide) 2] : Fin 1 → F)
    | 1 => finCast (by rw [h4]; decide) (![-getC5K z 0 (by decide) 2 + getC5K z 1 (by decide) 2] : Fin 1 → F)
    | 2 => finCast (by rw [h4]; decide) (![getC5K z 1 (by decide) 0 - getC5K z 1 (by decide) 2 + getC5K z 2 (by decide) 2] : Fin 1 → F)
    | 3 => finCast (by rw [h4]; decide) (![getC5K z 3 (by decide) 1 - getC5K z 2 (by decide) 2] : Fin 1 → F)
    | 4 => fun _ => 0
  else fun _ => 0

abbrev c5S2Star (F : Type) [Field F] [Fintype F] [DecidableEq F] : LinearSecAgg F c5Graph 4 0 where
  L := 1
  hL := by omega
  xDim := fun _ => 1
  yDim := fun U1 _ k => c5S2Star_yDim U1 k
  keyDim := fun _ => 3
  enc1 := c5S2Star_enc1 F
  enc1_add := fun k w1 w2 z1 z2 => by
    funext l; fin_cases k <;> (fin_cases l; simp [c5S2Star_enc1, getC5K]; ring)
  enc2 := fun U1 _ k _ _ z => c5S2Star_enc2 F U1 k z
  enc2_add := fun U1 hU1 k _ _ _ z1 z2 => by
    rcases c5_U1_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (funext l; fin_cases k <;> (try exact absurd l.2 (by decide)) <;>
        (fin_cases l <;> (simp [c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring)))

lemma c5S2Star_dec (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∀ (U1 U2 : Finset (Fin 5)) (hU1 : 4 ≤ U1.card) (hsub : U2 ⊆ U1), 4 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin 1 → F) × (∀ k : ↥U2, Fin (c5S2Star_yDim U1 k.1) → F)) → (Fin 1 → F),
        ∀ ω : (c5S2Star F).toSecAggScheme.Omega,
          dec ((c5S2Star F).toSecAggScheme.XSet U1 ω, (c5S2Star F).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (c5S2Star F).toSecAggScheme.Sigma U1 ω := by
  intro U1 U2 hU1 hsub hU2
  rcases c5_U1_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `U1 = univ`: `∑ M_u = c1 - c4 = Y_2 + Y_3 + Y_4 = -(Y_0 + Y_1)`!
    rcases c5_U1_cases U2 hU2 with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun p => ![(∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 0) + (p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 1 → F) (z : ↥c5Graph.edges → Fin 3 → F),
          (∑ k : Fin 5, c5S2Star_enc1 F k (w k) (fun e => z e.1) 0) +
            (c5S2Star_enc2 F Finset.univ 0 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ + c5S2Star_enc2 F Finset.univ 1 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩) =
          ∑ k : Fin 5, w k 0 := by intro w z; simp [Fin.sum_univ_five, c5S2Star_enc1, c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; ring
      funext l; fin_cases l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
    · refine ⟨fun p => ![(∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 0) - (p.2 ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 1 → F) (z : ↥c5Graph.edges → Fin 3 → F),
          (∑ k : Fin 5, c5S2Star_enc1 F k (w k) (fun e => z e.1) 0) -
            (c5S2Star_enc2 F Finset.univ 2 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ + c5S2Star_enc2 F Finset.univ 3 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ +
              c5S2Star_enc2 F Finset.univ 4 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩) =
          ∑ k : Fin 5, w k 0 := by intro w z; simp [Fin.sum_univ_five, c5S2Star_enc1, c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; ring
      funext l; fin_cases l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
    · refine ⟨fun p => ![(∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 0) - (p.2 ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 1 → F) (z : ↥c5Graph.edges → Fin 3 → F),
          (∑ k : Fin 5, c5S2Star_enc1 F k (w k) (fun e => z e.1) 0) -
            (c5S2Star_enc2 F Finset.univ 2 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ + c5S2Star_enc2 F Finset.univ 3 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ +
              c5S2Star_enc2 F Finset.univ 4 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩) =
          ∑ k : Fin 5, w k 0 := by intro w z; simp [Fin.sum_univ_five, c5S2Star_enc1, c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; ring
      funext l; fin_cases l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
    · refine ⟨fun p => ![(∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 0) + (p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 1 → F) (z : ↥c5Graph.edges → Fin 3 → F),
          (∑ k : Fin 5, c5S2Star_enc1 F k (w k) (fun e => z e.1) 0) +
            (c5S2Star_enc2 F Finset.univ 0 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ + c5S2Star_enc2 F Finset.univ 1 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩) =
          ∑ k : Fin 5, w k 0 := by intro w z; simp [Fin.sum_univ_five, c5S2Star_enc1, c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; ring
      funext l; fin_cases l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
    · refine ⟨fun p => ![(∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 0) + (p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 1 → F) (z : ↥c5Graph.edges → Fin 3 → F),
          (∑ k : Fin 5, c5S2Star_enc1 F k (w k) (fun e => z e.1) 0) +
            (c5S2Star_enc2 F Finset.univ 0 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ + c5S2Star_enc2 F Finset.univ 1 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩) =
          ∑ k : Fin 5, w k 0 := by intro w z; simp [Fin.sum_univ_five, c5S2Star_enc1, c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; ring
      funext l; fin_cases l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
    · refine ⟨fun p => ![(∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 0) + (p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 1 → F) (z : ↥c5Graph.edges → Fin 3 → F),
          (∑ k : Fin 5, c5S2Star_enc1 F k (w k) (fun e => z e.1) 0) +
            (c5S2Star_enc2 F Finset.univ 0 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ + c5S2Star_enc2 F Finset.univ 1 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩) =
          ∑ k : Fin 5, w k 0 := by intro w z; simp [Fin.sum_univ_five, c5S2Star_enc1, c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; ring
      funext l; fin_cases l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
  · have hEq : U2 = Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p => ![(p.1 ⟨1, by (try dsimp); decide⟩ 0 + p.1 ⟨2, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0 + p.1 ⟨4, by decide⟩ 0) -
      (p.2 ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 1 → F) (z : ↥c5Graph.edges → Fin 3 → F),
        (c5S2Star_enc1 F 1 (w 1) (fun e => z e.1) 0 + c5S2Star_enc1 F 2 (w 2) (fun e => z e.1) 0 +
         c5S2Star_enc1 F 3 (w 3) (fun e => z e.1) 0 + c5S2Star_enc1 F 4 (w 4) (fun e => z e.1) 0) -
        (c5S2Star_enc2 F (Finset.univ.erase 0) 2 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ +
         c5S2Star_enc2 F (Finset.univ.erase 0) 3 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ +
         c5S2Star_enc2 F (Finset.univ.erase 0) 4 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩) = ∑ k ∈ Finset.univ.erase 0, w k 0 := by
      intro w z; simp [c5S2Star_enc1, c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring
    funext l; fin_cases l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
  · have hEq : U2 = Finset.univ.erase 1 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p => ![(p.1 ⟨0, by (try dsimp); decide⟩ 0 + p.1 ⟨2, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0 + p.1 ⟨4, by decide⟩ 0) -
      (p.2 ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 1 → F) (z : ↥c5Graph.edges → Fin 3 → F),
        (c5S2Star_enc1 F 0 (w 0) (fun e => z e.1) 0 + c5S2Star_enc1 F 2 (w 2) (fun e => z e.1) 0 +
         c5S2Star_enc1 F 3 (w 3) (fun e => z e.1) 0 + c5S2Star_enc1 F 4 (w 4) (fun e => z e.1) 0) -
        (c5S2Star_enc2 F (Finset.univ.erase 1) 2 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ +
         c5S2Star_enc2 F (Finset.univ.erase 1) 3 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ +
         c5S2Star_enc2 F (Finset.univ.erase 1) 4 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩) = ∑ k ∈ Finset.univ.erase 1, w k 0 := by
      intro w z; simp [c5S2Star_enc1, c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring
    funext l; fin_cases l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
  · have hEq : U2 = Finset.univ.erase 2 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p => ![(p.1 ⟨0, by (try dsimp); decide⟩ 0 + p.1 ⟨1, by (try dsimp); decide⟩ 0 + p.1 ⟨3, by decide⟩ 0 + p.1 ⟨4, by decide⟩ 0) -
      (p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 1 → F) (z : ↥c5Graph.edges → Fin 3 → F),
        (c5S2Star_enc1 F 0 (w 0) (fun e => z e.1) 0 + c5S2Star_enc1 F 1 (w 1) (fun e => z e.1) 0 +
         c5S2Star_enc1 F 3 (w 3) (fun e => z e.1) 0 + c5S2Star_enc1 F 4 (w 4) (fun e => z e.1) 0) -
        (c5S2Star_enc2 F (Finset.univ.erase 2) 0 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ +
         c5S2Star_enc2 F (Finset.univ.erase 2) 1 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩) = ∑ k ∈ Finset.univ.erase 2, w k 0 := by
      intro w z; simp [c5S2Star_enc1, c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring
    funext l; fin_cases l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
  · have hEq : U2 = Finset.univ.erase 3 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p => ![(p.1 ⟨0, by (try dsimp); decide⟩ 0 + p.1 ⟨1, by (try dsimp); decide⟩ 0 + p.1 ⟨2, by decide⟩ 0 + p.1 ⟨4, by decide⟩ 0) -
      (p.2 ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 1 → F) (z : ↥c5Graph.edges → Fin 3 → F),
        (c5S2Star_enc1 F 0 (w 0) (fun e => z e.1) 0 + c5S2Star_enc1 F 1 (w 1) (fun e => z e.1) 0 +
         c5S2Star_enc1 F 2 (w 2) (fun e => z e.1) 0 + c5S2Star_enc1 F 4 (w 4) (fun e => z e.1) 0) -
        (c5S2Star_enc2 F (Finset.univ.erase 3) 4 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ +
         c5S2Star_enc2 F (Finset.univ.erase 3) 0 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ +
         c5S2Star_enc2 F (Finset.univ.erase 3) 1 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩) = ∑ k ∈ Finset.univ.erase 3, w k 0 := by
      intro w z; simp [c5S2Star_enc1, c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring
    funext l; fin_cases l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))
  · have hEq : U2 = Finset.univ.erase 4 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p => ![(p.1 ⟨0, by (try dsimp); decide⟩ 0 + p.1 ⟨1, by (try dsimp); decide⟩ 0 + p.1 ⟨2, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0) -
      (p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 1 → F) (z : ↥c5Graph.edges → Fin 3 → F),
        (c5S2Star_enc1 F 0 (w 0) (fun e => z e.1) 0 + c5S2Star_enc1 F 1 (w 1) (fun e => z e.1) 0 +
         c5S2Star_enc1 F 2 (w 2) (fun e => z e.1) 0 + c5S2Star_enc1 F 3 (w 3) (fun e => z e.1) 0) -
        (c5S2Star_enc2 F (Finset.univ.erase 4) 0 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ +
         c5S2Star_enc2 F (Finset.univ.erase 4) 1 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ +
         c5S2Star_enc2 F (Finset.univ.erase 4) 2 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩ +
         c5S2Star_enc2 F (Finset.univ.erase 4) 3 (fun e => z e.1) ⟨0, by (try dsimp); decide⟩) = ∑ k ∈ Finset.univ.erase 4, w k 0 := by
      intro w z; simp [c5S2Star_enc1, c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring
    funext l; fin_cases l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e))

lemma c5S2Star_keyShift (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∀ (U1 C : Finset (Fin 5)) (hU1 : 4 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin 5 → Fin 1 → F),
        (∀ c ∈ C, Δw c = 0) →
        (∀ l : Fin 1, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ Δz : ∀ e : ↥c5Graph.edges, Fin 3 → F,
          (∀ e : ↥c5Graph.edges, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin 5, c5S2Star_enc1 F k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin 5, ∀ _hk : k ∈ U1, c5S2Star_enc2 F U1 k (fun e => Δz e.1) = 0) := by
  intro U1 C hU1 hC Δw _ hsum
  have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hC)
  subst hC0; simp only [Finset.sdiff_empty] at hsum
  have hs0 := hsum 0
  let mkZ (f : Fin 5 → Fin 3 → F) : ∀ e : ↥c5Graph.edges, Fin 3 → F := fun e => f (c5Edge_bij.2 e).choose
  have hmkZ : ∀ f j, mkZ f (c5Edge j) = f j := fun f j => by
    have hc : (c5Edge_bij.2 (c5Edge j)).choose = j := c5Edge_bij.1 (c5Edge_bij.2 (c5Edge j)).choose_spec
    simp only [mkZ, hc]
  -- Base Round-1 solution for any `(c1, c4)` with `a1 = -Δw 1 0`, `b3 = -Δw 3 0`, `b4 = -Δw 3 0 - Δw 4 0`,
  -- `c1 = -Δw 1 0 - Δw 2 0`, `c4 = Δw 0 0 + Δw 3 0 + Δw 4 0`!
  let a1 := -Δw 1 0; let b3 := -Δw 3 0; let b4 := -Δw 3 0 - Δw 4 0
  let c1 := -Δw 1 0 - Δw 2 0; let c4 := Δw 0 0 + Δw 3 0 + Δw 4 0
  rcases c5_U1_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Fin.sum_univ_five] at hs0
    let f : Fin 5 → Fin 3 → F := fun j =>
      match j with
      | 0 => ![c1, 0, 0] | 1 => ![c1, a1, 0] | 2 => ![c1, 0, 0] | 3 => ![c1, b3, 0] | 4 => ![c4, b4, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases l
      fin_cases k <;> (simp [c5S2Star_enc1, getC5K, hmkZ, f, a1, b3, b4, c1, c4]; try ring)
    · intro k _; funext l; fin_cases l
      fin_cases k <;> (simp [c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f, a1, b3, b4, c1, c4]; (first | done | linear_combination 0 | linear_combination hs0 | linear_combination -hs0))
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0
    let f : Fin 5 → Fin 3 → F := fun j =>
      match j with
      | 0 => ![0, 0, 0] | 1 => ![c1, a1, 0] | 2 => ![0, 0, -c1] | 3 => ![0, b3, -c1] | 4 => ![c4, b4, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases l
      fin_cases k <;> (simp [c5S2Star_enc1, getC5K, hmkZ, f, a1, b3, b4, c1, c4]; try ring)
    · intro k hk; funext l; fin_cases k <;> (try exact absurd hk (by decide)) <;>
        (try exact absurd l.2 (by decide)) <;>
        (fin_cases l <;> (simp [c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f, a1, b3, b4, c1, c4]; (first | done | linear_combination 0 | linear_combination hs0 | linear_combination -hs0)))
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0
    let f : Fin 5 → Fin 3 → F := fun j =>
      match j with
      | 0 => ![0, 0, 0] | 1 => ![c1, a1, 0] | 2 => ![0, 0, Δw 2 0] | 3 => ![0, b3, Δw 2 0] | 4 => ![c4, b4, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases l
      fin_cases k <;> (simp [c5S2Star_enc1, getC5K, hmkZ, f, a1, b3, b4, c1, c4]; try ring)
    · intro k hk; funext l; fin_cases k <;> (try exact absurd hk (by decide)) <;>
        (try exact absurd l.2 (by decide)) <;>
        (fin_cases l <;> (simp [c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f, a1, b3, b4, c1, c4]; (first | done | linear_combination 0 | linear_combination hs0 | linear_combination -hs0)))
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0
    let f : Fin 5 → Fin 3 → F := fun j =>
      match j with
      | 0 => ![0, 0, c4] | 1 => ![c1, a1, 0] | 2 => ![0, 0, 0] | 3 => ![0, b3, 0] | 4 => ![c4, b4, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases l
      fin_cases k <;> (simp [c5S2Star_enc1, getC5K, hmkZ, f, a1, b3, b4, c1, c4]; try ring)
    · intro k hk; funext l; fin_cases k <;> (try exact absurd hk (by decide)) <;>
        (try exact absurd l.2 (by decide)) <;>
        (fin_cases l <;> (simp [c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f, a1, b3, b4, c1, c4]; (first | done | linear_combination 0 | linear_combination hs0 | linear_combination -hs0)))
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0
    let f : Fin 5 → Fin 3 → F := fun j =>
      match j with
      | 0 => ![0, 0, c1] | 1 => ![c1, a1, 0] | 2 => ![0, 0, 0] | 3 => ![0, b3, 0] | 4 => ![c4, b4, c1]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases l
      fin_cases k <;> (simp [c5S2Star_enc1, getC5K, hmkZ, f, a1, b3, b4, c1, c4]; try ring)
    · intro k hk; funext l; fin_cases k <;> (try exact absurd hk (by decide)) <;>
        (try exact absurd l.2 (by decide)) <;>
        (fin_cases l <;> (simp [c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f, a1, b3, b4, c1, c4]; (first | done | linear_combination 0 | linear_combination hs0 | linear_combination -hs0)))
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0
    let f : Fin 5 → Fin 3 → F := fun j =>
      match j with
      | 0 => ![0, 0, Δw 0 0] | 1 => ![c1, a1, Δw 0 0] | 2 => ![0, 0, -Δw 3 0] | 3 => ![0, b3, 0] | 4 => ![c4, b4, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases l
      fin_cases k <;> (simp [c5S2Star_enc1, getC5K, hmkZ, f, a1, b3, b4, c1, c4]; try ring)
    · intro k hk; funext l; fin_cases k <;> (try exact absurd hk (by decide)) <;>
        (try exact absurd l.2 (by decide)) <;>
        (fin_cases l <;> (simp [c5S2Star_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f, a1, b3, b4, c1, c4]; (first | done | linear_combination 0 | linear_combination hs0 | linear_combination -hs0)))

-- ----------------------------------------------------------------------------
-- Block 3 on `C_5`: `c5S2StarTmiracle` (`L = 2`, all `F`, dihedral `(3/4, 3/5, 1/2)`)
-- ----------------------------------------------------------------------------
-- Pairs `c5S2Star` (Layer 0, using `{c_1, c_4}`) on the same 5-cycle `(c_0..c_4)` with
-- `+2`-shifted `T_miracle` (Layer 1, using disjoint `{c_2, c_3}`).
-- Key slots (`keyDim = 5`):
--   slot 0: `c_i` (shared 5-cycle key)
--   slot 1: Layer 0 main mask (`a_1` on `e_1`, `b_3` on `e_3`, `b_4` on `e_4`)
--   slot 2: Layer 0 dropout chain noise `q_i`
--   slot 3: Layer 1 (`+2`-shifted `T_miracle`) main mask (`k_2` on `e_0`, `k_3` on `e_1`, `m_2` on `e_2`, `k_0` on `e_3`, `k_1` on `e_4`)
--   slot 4: Layer 1 extra noise (`m_3` on `e_3`)

abbrev c5ST_yDim (U1 : Finset (Fin 5)) (k : Fin 5) : ℕ :=
  if U1 = Finset.univ then 1
  else if U1 = Finset.univ.erase 0 then match k with | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | _ => 0
  else if U1 = Finset.univ.erase 1 then match k with | 0 => 1 | 2 => 2 | 3 => 2 | 4 => 1 | _ => 0
  else if U1 = Finset.univ.erase 2 then match k with | 0 => 1 | 1 => 2 | 4 => 1 | _ => 0
  else if U1 = Finset.univ.erase 3 then match k with | 0 => 1 | 1 => 1 | 2 => 1 | 4 => 2 | _ => 0
  else if U1 = Finset.univ.erase 4 then match k with | 0 => 2 | 1 => 1 | 2 => 1 | 3 => 2 | _ => 0
  else 0

abbrev c5ST_enc1 (F : Type) [Field F] (k : Fin 5) (w : Fin 2 → F)
    (z : ∀ e : {e : ↥c5Graph.edges // k ∈ e.1}, Fin 5 → F) : Fin 2 → F :=
  match k with
  | 0 => ![w 0 - getC5K z 4 (by decide) 1 - getC5K z 4 (by decide) 0,
           w 1 + getC5K z 0 (by decide) 3 - getC5K z 4 (by decide) 3]
  | 1 => ![w 0 + getC5K z 1 (by decide) 1,
           w 1 + getC5K z 1 (by decide) 3 - getC5K z 0 (by decide) 3]
  | 2 => ![w 0 + getC5K z 1 (by decide) 0 - getC5K z 1 (by decide) 1,
           w 1 - getC5K z 1 (by decide) 3 - getC5K z 2 (by decide) 0]
  | 3 => ![w 0 + getC5K z 3 (by decide) 1,
           w 1 + getC5K z 3 (by decide) 3]
  | 4 => ![w 0 + getC5K z 4 (by decide) 1 - getC5K z 3 (by decide) 1,
           w 1 + getC5K z 3 (by decide) 0 - getC5K z 3 (by decide) 3 + getC5K z 4 (by decide) 3]

abbrev c5ST_enc2 (F : Type) [Field F] (U1 : Finset (Fin 5)) (k : Fin 5)
    (z : ∀ e : {e : ↥c5Graph.edges // k ∈ e.1}, Fin 5 → F) : Fin (c5ST_yDim U1 k) → F :=
  if hfull : U1 = Finset.univ then
    finCast (by rw [hfull]; simp [c5ST_yDim]) (match k with
      | 0 => ![getC5K z 4 (by decide) 0 - getC5K z 0 (by decide) 0]
      | 1 => ![getC5K z 0 (by decide) 0 - getC5K z 1 (by decide) 0]
      | 2 => ![getC5K z 1 (by decide) 0 - getC5K z 2 (by decide) 0]
      | 3 => ![getC5K z 2 (by decide) 0 - getC5K z 3 (by decide) 0]
      | 4 => ![getC5K z 3 (by decide) 0 - getC5K z 4 (by decide) 0] : Fin 1 → F)
  else if h0 : U1 = Finset.univ.erase 0 then
    match k with
    | 1 => finCast (by rw [h0]; decide) (![-getC5K z 0 (by decide) 3] : Fin 1 → F)
    | 2 => finCast (by rw [h0]; decide) (![getC5K z 1 (by decide) 0 + getC5K z 2 (by decide) 2] : Fin 1 → F)
    | 3 => finCast (by rw [h0]; decide)
        (![-getC5K z 2 (by decide) 2 + getC5K z 3 (by decide) 2,
           -getC5K z 2 (by decide) 0 + getC5K z 3 (by decide) 4] : Fin 2 → F)
    | 4 => finCast (by rw [h0]; decide)
        (![getC5K z 4 (by decide) 1 - getC5K z 3 (by decide) 2,
           getC5K z 3 (by decide) 0 + getC5K z 4 (by decide) 3 - getC5K z 3 (by decide) 4] : Fin 2 → F)
    | 0 => fun _ => 0
  else if h1 : U1 = Finset.univ.erase 1 then
    match k with
    | 0 => finCast (by rw [h1]; decide) (![getC5K z 0 (by decide) 3] : Fin 1 → F)
    | 2 => finCast (by rw [h1]; decide)
        (![getC5K z 1 (by decide) 0 - getC5K z 1 (by decide) 1 + getC5K z 2 (by decide) 2,
           -getC5K z 2 (by decide) 0 - getC5K z 1 (by decide) 3 + getC5K z 2 (by decide) 3] : Fin 2 → F)
    | 3 => finCast (by rw [h1]; decide)
        (![-getC5K z 2 (by decide) 2 + getC5K z 3 (by decide) 2,
           getC5K z 3 (by decide) 0 - getC5K z 2 (by decide) 3] : Fin 2 → F)
    | 4 => finCast (by rw [h1]; decide) (![-getC5K z 4 (by decide) 0 - getC5K z 3 (by decide) 2] : Fin 1 → F)
    | 1 => fun _ => 0
  else if h2 : U1 = Finset.univ.erase 2 then
    match k with
    | 0 => finCast (by rw [h2]; decide) (![-getC5K z 4 (by decide) 0 + getC5K z 0 (by decide) 2] : Fin 1 → F)
    | 1 => finCast (by rw [h2]; decide)
        (![getC5K z 1 (by decide) 1 - getC5K z 0 (by decide) 2, getC5K z 1 (by decide) 3] : Fin 2 → F)
    | 4 => finCast (by rw [h2]; decide) (![getC5K z 3 (by decide) 0] : Fin 1 → F)
    | 2 => fun _ => 0
    | 3 => fun _ => 0
  else if h3 : U1 = Finset.univ.erase 3 then
    match k with
    | 0 => finCast (by rw [h3]; decide) (![-getC5K z 4 (by decide) 2 + getC5K z 0 (by decide) 2] : Fin 1 → F)
    | 1 => finCast (by rw [h3]; decide) (![getC5K z 1 (by decide) 0 - getC5K z 0 (by decide) 2] : Fin 1 → F)
    | 2 => finCast (by rw [h3]; decide) (![-getC5K z 2 (by decide) 0] : Fin 1 → F)
    | 4 => finCast (by rw [h3]; decide)
        (![-getC5K z 3 (by decide) 1 - getC5K z 4 (by decide) 0 + getC5K z 4 (by decide) 2,
           getC5K z 3 (by decide) 0 - getC5K z 3 (by decide) 3] : Fin 2 → F)
    | 3 => fun _ => 0
  else if h4 : U1 = Finset.univ.erase 4 then
    match k with
    | 0 => finCast (by rw [h4]; decide)
        (![-getC5K z 4 (by decide) 1 - getC5K z 4 (by decide) 0 + getC5K z 0 (by decide) 2,
           -getC5K z 4 (by decide) 3] : Fin 2 → F)
    | 1 => finCast (by rw [h4]; decide) (![-getC5K z 0 (by decide) 2 + getC5K z 1 (by decide) 2] : Fin 1 → F)
    | 2 => finCast (by rw [h4]; decide) (![getC5K z 1 (by decide) 0 - getC5K z 1 (by decide) 2 + getC5K z 2 (by decide) 2] : Fin 1 → F)
    | 3 => finCast (by rw [h4]; decide)
        (![getC5K z 3 (by decide) 1 - getC5K z 2 (by decide) 2,
           getC5K z 3 (by decide) 3 - getC5K z 2 (by decide) 0] : Fin 2 → F)
    | 4 => fun _ => 0
  else fun _ => 0

abbrev c5S2StarTmiracle (F : Type) [Field F] [Fintype F] [DecidableEq F] : LinearSecAgg F c5Graph 4 0 where
  L := 2
  hL := by omega
  xDim := fun _ => 2
  yDim := fun U1 _ k => c5ST_yDim U1 k
  keyDim := fun _ => 5
  enc1 := c5ST_enc1 F
  enc1_add := fun k w1 w2 z1 z2 => by
    funext l; fin_cases k <;> rcases c5fin2_eq_01 l with rfl | rfl <;> simp [c5ST_enc1, getC5K] <;> ring
  enc2 := fun U1 _ k _ _ z => c5ST_enc2 F U1 k z
  enc2_add := fun U1 hU1 k _ _ _ z1 z2 => by
    rcases c5_U1_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (funext l; fin_cases k <;> (try exact absurd l.2 (by decide)) <;>
        (fin_cases l <;> simp [c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ] <;> try ring))

lemma c5S2StarTmiracle_dec (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∀ (U1 U2 : Finset (Fin 5)) (hU1 : 4 ≤ U1.card) (hsub : U2 ⊆ U1), 4 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin 2 → F) × (∀ k : ↥U2, Fin (c5ST_yDim U1 k.1) → F)) → (Fin 2 → F),
        ∀ ω : (c5S2StarTmiracle F).toSecAggScheme.Omega,
          dec ((c5S2StarTmiracle F).toSecAggScheme.XSet U1 ω, (c5S2StarTmiracle F).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (c5S2StarTmiracle F).toSecAggScheme.Sigma U1 ω := by
  intro U1 U2 hU1 hsub hU2
  rcases c5_U1_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `U1 = univ`: Layer 0 mask sum = `c1 - c4 = -(Y0+Y1) = Y2+Y3+Y4`; Layer 1 mask sum = `c3 - c2 = -Y3 = Y0+Y1+Y2+Y4`
    rcases c5_U1_cases U2 hU2 with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun p =>
        ![(∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 0) + (p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩),
          (∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 1) + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 5 → F) (l : Fin 2),
          let X (k : Fin 5) := c5ST_enc1 F k (w k) (fun e => z e.1)
          let Y (k : Fin 5) := c5ST_enc2 F Finset.univ k (fun e => z e.1)
          ![(∑ k : Fin 5, X k 0) + (Y 0 ⟨0, by (try dsimp); decide⟩ + Y 1 ⟨0, by (try dsimp); decide⟩), (∑ k : Fin 5, X k 1) + Y 3 ⟨0, by (try dsimp); decide⟩] l = ∑ k : Fin 5, w k l := by
        intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;> (simp [Fin.sum_univ_five, c5ST_enc1, c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring)
      funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
    · refine ⟨fun p =>
        ![(∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 0) - (p.2 ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩),
          (∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 1) + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 5 → F) (l : Fin 2),
          let X (k : Fin 5) := c5ST_enc1 F k (w k) (fun e => z e.1)
          let Y (k : Fin 5) := c5ST_enc2 F Finset.univ k (fun e => z e.1)
          ![(∑ k : Fin 5, X k 0) - (Y 2 ⟨0, by (try dsimp); decide⟩ + Y 3 ⟨0, by (try dsimp); decide⟩ + Y 4 ⟨0, by (try dsimp); decide⟩), (∑ k : Fin 5, X k 1) + Y 3 ⟨0, by (try dsimp); decide⟩] l = ∑ k : Fin 5, w k l := by
        intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;> (simp [Fin.sum_univ_five, c5ST_enc1, c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring)
      funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
    · refine ⟨fun p =>
        ![(∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 0) - (p.2 ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩),
          (∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 1) + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 5 → F) (l : Fin 2),
          let X (k : Fin 5) := c5ST_enc1 F k (w k) (fun e => z e.1)
          let Y (k : Fin 5) := c5ST_enc2 F Finset.univ k (fun e => z e.1)
          ![(∑ k : Fin 5, X k 0) - (Y 2 ⟨0, by (try dsimp); decide⟩ + Y 3 ⟨0, by (try dsimp); decide⟩ + Y 4 ⟨0, by (try dsimp); decide⟩), (∑ k : Fin 5, X k 1) + Y 3 ⟨0, by (try dsimp); decide⟩] l = ∑ k : Fin 5, w k l := by
        intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;> (simp [Fin.sum_univ_five, c5ST_enc1, c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring)
      funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
    · refine ⟨fun p =>
        ![(∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 0) + (p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩),
          (∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 1) + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 5 → F) (l : Fin 2),
          let X (k : Fin 5) := c5ST_enc1 F k (w k) (fun e => z e.1)
          let Y (k : Fin 5) := c5ST_enc2 F Finset.univ k (fun e => z e.1)
          ![(∑ k : Fin 5, X k 0) + (Y 0 ⟨0, by (try dsimp); decide⟩ + Y 1 ⟨0, by (try dsimp); decide⟩), (∑ k : Fin 5, X k 1) + Y 3 ⟨0, by (try dsimp); decide⟩] l = ∑ k : Fin 5, w k l := by
        intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;> (simp [Fin.sum_univ_five, c5ST_enc1, c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring)
      funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
    · refine ⟨fun p =>
        ![(∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 0) + (p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩),
          (∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 1) - (p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 5 → F) (l : Fin 2),
          let X (k : Fin 5) := c5ST_enc1 F k (w k) (fun e => z e.1)
          let Y (k : Fin 5) := c5ST_enc2 F Finset.univ k (fun e => z e.1)
          ![(∑ k : Fin 5, X k 0) + (Y 0 ⟨0, by (try dsimp); decide⟩ + Y 1 ⟨0, by (try dsimp); decide⟩), (∑ k : Fin 5, X k 1) - (Y 0 ⟨0, by (try dsimp); decide⟩ + Y 1 ⟨0, by (try dsimp); decide⟩ + Y 2 ⟨0, by (try dsimp); decide⟩ + Y 4 ⟨0, by (try dsimp); decide⟩)] l = ∑ k : Fin 5, w k l := by
        intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;> (simp [Fin.sum_univ_five, c5ST_enc1, c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring)
      funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
    · refine ⟨fun p =>
        ![(∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 0) + (p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩),
          (∑ k : Fin 5, p.1 ⟨k, Finset.mem_univ _⟩ 1) + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩], fun ω => ?_⟩
      have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 5 → F) (l : Fin 2),
          let X (k : Fin 5) := c5ST_enc1 F k (w k) (fun e => z e.1)
          let Y (k : Fin 5) := c5ST_enc2 F Finset.univ k (fun e => z e.1)
          ![(∑ k : Fin 5, X k 0) + (Y 0 ⟨0, by (try dsimp); decide⟩ + Y 1 ⟨0, by (try dsimp); decide⟩), (∑ k : Fin 5, X k 1) + Y 3 ⟨0, by (try dsimp); decide⟩] l = ∑ k : Fin 5, w k l := by
        intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;> (simp [Fin.sum_univ_five, c5ST_enc1, c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ]; try ring)
      funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · have hEq : U2 = Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨1, by (try dsimp); decide⟩ 0 + p.1 ⟨2, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0 + p.1 ⟨4, by decide⟩ 0) -
          (p.2 ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩),
        (p.1 ⟨1, by (try dsimp); decide⟩ 1 + p.1 ⟨2, by decide⟩ 1 + p.1 ⟨3, by decide⟩ 1 + p.1 ⟨4, by decide⟩ 1) -
          (p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨3, by decide⟩ ⟨1, by (try dsimp); decide⟩ + p.2 ⟨4, by decide⟩ ⟨1, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 5 → F) (l : Fin 2),
        let X (k : Fin 5) := c5ST_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 5) := c5ST_enc2 F (Finset.univ.erase 0) k (fun e => z e.1)
        ![(X 1 0 + X 2 0 + X 3 0 + X 4 0) - (Y 2 ⟨0, by (try dsimp); decide⟩ + Y 3 ⟨0, by (try dsimp); decide⟩ + Y 4 ⟨0, by (try dsimp); decide⟩),
          (X 1 1 + X 2 1 + X 3 1 + X 4 1) - (Y 1 ⟨0, by (try dsimp); decide⟩ + Y 3 ⟨1, by (try dsimp); decide⟩ + Y 4 ⟨1, by (try dsimp); decide⟩)] l = ∑ k ∈ Finset.univ.erase 0, w k l := by
      intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5ST_enc1, c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring)
    funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · have hEq : U2 = Finset.univ.erase 1 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨0, by (try dsimp); decide⟩ 0 + p.1 ⟨2, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0 + p.1 ⟨4, by decide⟩ 0) -
          (p.2 ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩),
        (p.1 ⟨0, by (try dsimp); decide⟩ 1 + p.1 ⟨2, by decide⟩ 1 + p.1 ⟨3, by decide⟩ 1 + p.1 ⟨4, by decide⟩ 1) -
          (p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨2, by decide⟩ ⟨1, by (try dsimp); decide⟩ + p.2 ⟨3, by decide⟩ ⟨1, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 5 → F) (l : Fin 2),
        let X (k : Fin 5) := c5ST_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 5) := c5ST_enc2 F (Finset.univ.erase 1) k (fun e => z e.1)
        ![(X 0 0 + X 2 0 + X 3 0 + X 4 0) - (Y 2 ⟨0, by (try dsimp); decide⟩ + Y 3 ⟨0, by (try dsimp); decide⟩ + Y 4 ⟨0, by (try dsimp); decide⟩),
          (X 0 1 + X 2 1 + X 3 1 + X 4 1) - (Y 0 ⟨0, by (try dsimp); decide⟩ + Y 2 ⟨1, by (try dsimp); decide⟩ + Y 3 ⟨1, by (try dsimp); decide⟩)] l = ∑ k ∈ Finset.univ.erase 1, w k l := by
      intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5ST_enc1, c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring)
    funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · have hEq : U2 = Finset.univ.erase 2 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨0, by (try dsimp); decide⟩ 0 + p.1 ⟨1, by (try dsimp); decide⟩ 0 + p.1 ⟨3, by decide⟩ 0 + p.1 ⟨4, by decide⟩ 0) -
          (p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩),
        (p.1 ⟨0, by (try dsimp); decide⟩ 1 + p.1 ⟨1, by (try dsimp); decide⟩ 1 + p.1 ⟨3, by decide⟩ 1 + p.1 ⟨4, by decide⟩ 1) -
          (p.2 ⟨1, by (try dsimp); decide⟩ ⟨1, by (try dsimp); decide⟩ + p.2 ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 5 → F) (l : Fin 2),
        let X (k : Fin 5) := c5ST_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 5) := c5ST_enc2 F (Finset.univ.erase 2) k (fun e => z e.1)
        ![(X 0 0 + X 1 0 + X 3 0 + X 4 0) - (Y 0 ⟨0, by (try dsimp); decide⟩ + Y 1 ⟨0, by (try dsimp); decide⟩),
          (X 0 1 + X 1 1 + X 3 1 + X 4 1) - (Y 1 ⟨1, by (try dsimp); decide⟩ + Y 4 ⟨0, by (try dsimp); decide⟩)] l = ∑ k ∈ Finset.univ.erase 2, w k l := by
      intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5ST_enc1, c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring)
    funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · have hEq : U2 = Finset.univ.erase 3 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨0, by (try dsimp); decide⟩ 0 + p.1 ⟨1, by (try dsimp); decide⟩ 0 + p.1 ⟨2, by decide⟩ 0 + p.1 ⟨4, by decide⟩ 0) -
          (p.2 ⟨4, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩),
        (p.1 ⟨0, by (try dsimp); decide⟩ 1 + p.1 ⟨1, by (try dsimp); decide⟩ 1 + p.1 ⟨2, by decide⟩ 1 + p.1 ⟨4, by decide⟩ 1) -
          (p.2 ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨4, by decide⟩ ⟨1, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 5 → F) (l : Fin 2),
        let X (k : Fin 5) := c5ST_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 5) := c5ST_enc2 F (Finset.univ.erase 3) k (fun e => z e.1)
        ![(X 0 0 + X 1 0 + X 2 0 + X 4 0) - (Y 4 ⟨0, by (try dsimp); decide⟩ + Y 0 ⟨0, by (try dsimp); decide⟩ + Y 1 ⟨0, by (try dsimp); decide⟩),
          (X 0 1 + X 1 1 + X 2 1 + X 4 1) - (Y 2 ⟨0, by (try dsimp); decide⟩ + Y 4 ⟨1, by (try dsimp); decide⟩)] l = ∑ k ∈ Finset.univ.erase 3, w k l := by
      intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5ST_enc1, c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring)
    funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l
  · have hEq : U2 = Finset.univ.erase 4 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨0, by (try dsimp); decide⟩ 0 + p.1 ⟨1, by (try dsimp); decide⟩ 0 + p.1 ⟨2, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0) -
          (p.2 ⟨0, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨1, by (try dsimp); decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨2, by decide⟩ ⟨0, by (try dsimp); decide⟩ + p.2 ⟨3, by decide⟩ ⟨0, by (try dsimp); decide⟩),
        (p.1 ⟨0, by (try dsimp); decide⟩ 1 + p.1 ⟨1, by (try dsimp); decide⟩ 1 + p.1 ⟨2, by decide⟩ 1 + p.1 ⟨3, by decide⟩ 1) -
          (p.2 ⟨0, by (try dsimp); decide⟩ ⟨1, by (try dsimp); decide⟩ + p.2 ⟨3, by decide⟩ ⟨1, by (try dsimp); decide⟩)], fun ω => ?_⟩
    have halg : ∀ (w : Fin 5 → Fin 2 → F) (z : ↥c5Graph.edges → Fin 5 → F) (l : Fin 2),
        let X (k : Fin 5) := c5ST_enc1 F k (w k) (fun e => z e.1)
        let Y (k : Fin 5) := c5ST_enc2 F (Finset.univ.erase 4) k (fun e => z e.1)
        ![(X 0 0 + X 1 0 + X 2 0 + X 3 0) - (Y 0 ⟨0, by (try dsimp); decide⟩ + Y 1 ⟨0, by (try dsimp); decide⟩ + Y 2 ⟨0, by (try dsimp); decide⟩ + Y 3 ⟨0, by (try dsimp); decide⟩),
          (X 0 1 + X 1 1 + X 2 1 + X 3 1) - (Y 0 ⟨1, by (try dsimp); decide⟩ + Y 3 ⟨1, by (try dsimp); decide⟩)] l = ∑ k ∈ Finset.univ.erase 4, w k l := by
      intro w z l; rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5ST_enc1, c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_five]; ring)
    funext l; exact halg (fun k => ω (Sum.inl k)) (fun e => ω (Sum.inr e)) l

lemma c5S2StarTmiracle_keyShift (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∀ (U1 C : Finset (Fin 5)) (hU1 : 4 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin 5 → Fin 2 → F),
        (∀ c ∈ C, Δw c = 0) →
        (∀ l : Fin 2, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ Δz : ∀ e : ↥c5Graph.edges, Fin 5 → F,
          (∀ e : ↥c5Graph.edges, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin 5, c5ST_enc1 F k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin 5, ∀ _hk : k ∈ U1, c5ST_enc2 F U1 k (fun e => Δz e.1) = 0) := by
  intro U1 C hU1 hC Δw _ hsum
  have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hC)
  subst hC0; simp only [Finset.sdiff_empty] at hsum
  have hs0 := hsum 0; have hs1 := hsum 1
  let mkZ (f : Fin 5 → Fin 5 → F) : ∀ e : ↥c5Graph.edges, Fin 5 → F := fun e => f (c5Edge_bij.2 e).choose
  have hmkZ : ∀ f j, mkZ f (c5Edge j) = f j := fun f j => by
    have hc : (c5Edge_bij.2 (c5Edge j)).choose = j := c5Edge_bij.1 (c5Edge_bij.2 (c5Edge j)).choose_spec
    simp only [mkZ, hc]
  let a1 := -Δw 1 0; let b3 := -Δw 3 0; let b4 := -Δw 3 0 - Δw 4 0
  let c1 := -Δw 1 0 - Δw 2 0; let c4 := Δw 0 0 + Δw 3 0 + Δw 4 0
  rcases c5_U1_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Fin.sum_univ_five] at hs0 hs1
    -- All `c_i = c1` (since `c4 = c1` by `hs0`!)
    let f : Fin 5 → Fin 5 → F := fun j =>
      match j with
      | 0 => ![c1, 0, 0, -Δw 3 1 - Δw 4 1 - Δw 0 1 - c1, 0]
      | 1 => ![c1, a1, 0, Δw 2 1 - c1, 0]
      | 2 => ![c1, 0, 0, 0, 0]
      | 3 => ![c1, b3, 0, -Δw 3 1, 0]
      | 4 => ![c4, b4, 0, -Δw 3 1 - Δw 4 1 - c1, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases k <;> rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5ST_enc1, getC5K, hmkZ, f, a1, b3, b4, c1, c4]; (first | done | linear_combination 0 | linear_combination hs1 | linear_combination -hs1))
    · intro k _; funext l; fin_cases l
      fin_cases k <;> (simp [c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f, a1, b3, b4, c1, c4]; (first | done | linear_combination 0 | linear_combination hs0 | linear_combination -hs0))
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0 hs1
    let c2 := Δw 2 1 + Δw 1 1
    let c3 := -Δw 4 1 - Δw 3 1 - Δw 0 1
    let f : Fin 5 → Fin 5 → F := fun j =>
      match j with
      | 0 => ![0, 0, 0, 0, 0]
      | 1 => ![c1, a1, 0, -Δw 1 1, 0]
      | 2 => ![c2, 0, -c1, 0, 0]
      | 3 => ![c3, b3, -c1, -Δw 3 1, c2]
      | 4 => ![c4, b4, 0, Δw 0 1, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases k <;> rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5ST_enc1, getC5K, hmkZ, f, a1, b3, b4, c1, c4, c2, c3]; (first | done | linear_combination 0 | linear_combination hs1 | linear_combination -hs1))
    · intro k hk; funext l; fin_cases k <;> (try exact absurd hk (by decide)) <;>
        (fin_cases l <;> (simp [c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f, a1, b3, b4, c1, c4, c2, c3]; (first | done | linear_combination 0 | linear_combination hs0 | linear_combination -hs0 | linear_combination hs1 | linear_combination -hs1)))
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0 hs1
    let c2 := Δw 2 1 + Δw 1 1
    let c3 := -Δw 3 1 - Δw 4 1 - Δw 0 1
    let f : Fin 5 → Fin 5 → F := fun j =>
      match j with
      | 0 => ![0, 0, 0, 0, 0]
      | 1 => ![c1, a1, 0, -Δw 1 1, 0]
      | 2 => ![c2, 0, Δw 2 0, c3, 0]
      | 3 => ![c3, b3, Δw 2 0, -Δw 3 1, 0]
      | 4 => ![c4, b4, 0, Δw 0 1, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases k <;> rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5ST_enc1, getC5K, hmkZ, f, a1, b3, b4, c1, c4, c2, c3]; (first | done | linear_combination 0 | linear_combination hs1 | linear_combination -hs1))
    · intro k hk; funext l; fin_cases k <;> (try exact absurd hk (by decide)) <;>
        (fin_cases l <;> (simp [c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f, a1, b3, b4, c1, c4, c2, c3]; (first | done | linear_combination 0 | linear_combination hs0 | linear_combination -hs0 | linear_combination hs1 | linear_combination -hs1)))
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0 hs1
    let f : Fin 5 → Fin 5 → F := fun j =>
      match j with
      | 0 => ![0, 0, c4, Δw 1 1, 0]
      | 1 => ![c1, a1, 0, 0, 0]
      | 2 => ![Δw 2 1, 0, 0, 0, 0]
      | 3 => ![0, b3, 0, -Δw 3 1, 0]
      | 4 => ![c4, b4, 0, Δw 1 1 + Δw 0 1, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases k <;> rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5ST_enc1, getC5K, hmkZ, f, a1, b3, b4, c1, c4]; (first | done | linear_combination 0 | linear_combination hs1 | linear_combination -hs1))
    · intro k hk; funext l; fin_cases k <;> (try exact absurd hk (by decide)) <;>
        (fin_cases l <;> (simp [c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f, a1, b3, b4, c1, c4]; (first | done | linear_combination 0 | linear_combination hs0 | linear_combination -hs0)))
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0 hs1
    let f : Fin 5 → Fin 5 → F := fun j =>
      match j with
      | 0 => ![0, 0, c1, Δw 1 1 + Δw 2 1, 0]
      | 1 => ![c1, a1, 0, Δw 2 1, 0]
      | 2 => ![0, 0, 0, 0, 0]
      | 3 => ![-Δw 3 1, b3, 0, -Δw 3 1, 0]
      | 4 => ![c4, b4, c1, Δw 1 1 + Δw 2 1 + Δw 0 1, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases k <;> rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5ST_enc1, getC5K, hmkZ, f, a1, b3, b4, c1, c4]; (first | done | linear_combination 0 | linear_combination hs1 | linear_combination -hs1))
    · intro k hk; funext l; fin_cases k <;> (try exact absurd hk (by decide)) <;>
        (fin_cases l <;> (simp [c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f, a1, b3, b4, c1, c4]; (first | done | linear_combination 0 | linear_combination hs0 | linear_combination -hs0)))
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five] at hs0 hs1
    let f : Fin 5 → Fin 5 → F := fun j =>
      match j with
      | 0 => ![0, 0, Δw 0 0, -Δw 0 1, 0]
      | 1 => ![c1, a1, Δw 0 0, -Δw 0 1 - Δw 1 1, 0]
      | 2 => ![-Δw 3 1, 0, -Δw 3 0, 0, 0]
      | 3 => ![-Δw 4 1 - Δw 3 1, b3, 0, -Δw 3 1, 0]
      | 4 => ![c4, b4, 0, 0, 0]
    refine ⟨mkZ f, fun _ h => (h (Finset.disjoint_empty_right _)).elim, ?_, ?_⟩
    · intro k; funext l; fin_cases k <;> rcases c5fin2_eq_01 l with rfl | rfl <;>
        (simp [c5ST_enc1, getC5K, hmkZ, f, a1, b3, b4, c1, c4]; (first | done | linear_combination 0 | linear_combination hs1 | linear_combination -hs1))
    · intro k hk; funext l; fin_cases k <;> (try exact absurd hk (by decide)) <;>
        (fin_cases l <;> (simp [c5ST_enc2, getC5K, finCast, c5_erase_eq_iff, c5_erase_ne_univ, hmkZ, f, a1, b3, b4, c1, c4]; (first | done | linear_combination 0 | linear_combination hs0 | linear_combination -hs0)))

/-- **Theorem 9 Part 1a (`C_5`):** Over every finite field `F` with `char(F) ≠ 2`, mixing
    3 copies of `c5Mpair`, 19 copies of `c5S2StarTmiracle`, and 29 copies of `c5S2Star`
    under `D_5`-symmetrization (`L = 730`) achieves `(1, 51/73) ∈ CommCapacityRegion c5Graph 4 0`. -/
theorem thm_c5_51_73 (F : Type) [Field F] [Fintype F] [DecidableEq F] [NeZero (2 : F)] :
    ((1 : ℝ), (51 / 73 : ℝ)) ∈ CommCapacityRegion c5Graph 4 0 := by
  let B0 := (c5Mpair F).dihedralSymm 5 (by omega)
  let B1 := (c5S2StarTmiracle F).dihedralSymm 5 (by omega)
  let B2 := (c5S2Star F).dihedralSymm 5 (by omega)
  let fam : Fin 3 → LinearSecAgg F c5Graph 4 0 := fun idx => match idx with
    | 0 => B0.replicate 3 (by omega)
    | 1 => B1.replicate 19 (by omega)
    | 2 => B2.replicate 29 (by omega)
  have hLpos : 0 < ∑ idx : Fin 3, (fam idx).L := by
    rw [Fin.sum_univ_three]; dsimp only [fam]; simp [B0, B1, B2]
  let S : LinearSecAgg F c5Graph 4 0 := LinearSecAgg.directSum fam hLpos
  have hdec : S.toSecAggScheme.IsDecodable :=
    LinearSecAgg.directSum_isDecodable fam hLpos fun idx => match idx with
      | 0 => LinearSecAgg.replicate_isDecodable 3 (by omega) B0 (LinearSecAgg.dihedralSymm_isDecodable 5 (by omega) _ (c5Mpair_dec F))
      | 1 => LinearSecAgg.replicate_isDecodable 19 (by omega) B1 (LinearSecAgg.dihedralSymm_isDecodable 5 (by omega) _ (c5S2StarTmiracle_dec F))
      | 2 => LinearSecAgg.replicate_isDecodable 29 (by omega) B2 (LinearSecAgg.dihedralSymm_isDecodable 5 (by omega) _ (c5S2Star_dec F))
  have hsec : S.toSecAggScheme.IsSecure :=
    LinearSecAgg.directSum_isSecure fam hLpos fun idx => match idx with
      | 0 => LinearSecAgg.replicate_isSecure 3 (by omega) B0 (LinearSecAgg.dihedralSymm_isSecure 5 (by omega) _ (c5Mpair_keyShift F))
      | 1 => LinearSecAgg.replicate_isSecure 19 (by omega) B1 (LinearSecAgg.dihedralSymm_isSecure 5 (by omega) _ (c5S2StarTmiracle_keyShift F))
      | 2 => LinearSecAgg.replicate_isSecure 29 (by omega) B2 (LinearSecAgg.dihedralSymm_isSecure 5 (by omega) _ (c5S2Star_keyShift F))
  have hL_eq : S.L = 730 := by
    change ∑ idx : Fin 3, (fam idx).L = 730
    rw [Fin.sum_univ_three]
    dsimp only [fam]
    simp [B0, B1, B2]
  have hX_eq : ∀ k : Fin 5, S.xDim k = 730 := by
    intro k
    change ∑ idx : Fin 3, (fam idx).xDim k = 730
    rw [Fin.sum_univ_three]
    dsimp only [fam]
    simp only [LinearSecAgg.replicate_xDim]
    rw [LinearSecAgg.dihedralSymm_xDim_const 5 (by omega) (c5Mpair F) 2 (fun _ => rfl) k,
        LinearSecAgg.dihedralSymm_xDim_const 5 (by omega) (c5S2StarTmiracle F) 2 (fun _ => rfl) k,
        LinearSecAgg.dihedralSymm_xDim_const 5 (by omega) (c5S2Star F) 1 (fun _ => rfl) k]
  have hY_le : ∀ (U1 : Finset (Fin 5)) (hU1 : 4 ≤ U1.card) (k : Fin 5), k ∈ U1 → S.yDim U1 hU1 k ≤ 510 := by
    intro U1 hU1 k hk
    have hsum : S.yDim U1 hU1 k = 3 * B0.yDim U1 hU1 k + 19 * B1.yDim U1 hU1 k + 29 * B2.yDim U1 hU1 k := by
      change ∑ idx : Fin 3, (fam idx).yDim U1 hU1 k = _
      rw [Fin.sum_univ_three]
      dsimp only [fam]
      simp only [LinearSecAgg.replicate_yDim]
    rw [hsum]
    rcases finset_card_ge_pred_cases U1 hU1 with rfl | ⟨d, rfl⟩
    · have h0 : B0.yDim Finset.univ hU1 k = 10 := by
        rw [dihedralSymm_yDim_univ 5 (by omega) (c5Mpair F) hU1 k]; dsimp [c5Mpair]; decide
      have h1 : B1.yDim Finset.univ hU1 k = 10 := by
        rw [dihedralSymm_yDim_univ 5 (by omega) (c5S2StarTmiracle F) hU1 k]; dsimp [c5S2StarTmiracle]; decide
      have h2 : B2.yDim Finset.univ hU1 k = 10 := by
        rw [dihedralSymm_yDim_univ 5 (by omega) (c5S2Star F) hU1 k]; dsimp [c5S2Star]; decide
      omega
    · have hkd : k ≠ d := (Finset.mem_erase.mp hk).1
      let r : ℕ := (k.1 + (5 - d.1)) % 5
      have hr1 : 1 ≤ r := by
        by_contra h0; push_neg at h0
        have hr0 : r = 0 := by omega
        have hk_eq : k.1 = d.1 := by
          have hk5 := k.2; have hd5 := d.2; dsimp [r] at hr0; omega
        exact hkd (Fin.ext hk_eq)
      have hr2 : r < 5 := Nat.mod_lt _ (by omega)
      have hkr : k = finAdd d r := by
        ext; dsimp [finAdd, r]; have hk5 := k.2; have hd5 := d.2; omega
      rw [hkr]
      have hB0 := dihedralSymm_yDim_erase 5 (by omega) (c5Mpair F) d r hr1 hr2
      have hB1 := dihedralSymm_yDim_erase 5 (by omega) (c5S2StarTmiracle F) d r hr1 hr2
      have hB2 := dihedralSymm_yDim_erase 5 (by omega) (c5S2Star F) d r hr1 hr2
      have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hr_cases with hr | hr | hr | hr <;> rw [hr] at hB0 hB1 hB2 ⊢
      · have v0 : B0.yDim (Finset.univ.erase d) hU1 (finAdd d 1) = 17 := by rw [hB0]; simp [Fin.sum_univ_five, finAdd, finSub, c5Mpair_yDim, c5_erase_ne_univ, c5_erase_eq_iff]
        have v1 : B1.yDim (Finset.univ.erase d) hU1 (finAdd d 1) = 15 := by rw [hB1]; simp [Fin.sum_univ_five, finAdd, finSub, c5ST_yDim, c5_erase_ne_univ, c5_erase_eq_iff]
        have v2 : B2.yDim (Finset.univ.erase d) hU1 (finAdd d 1) = 6 := by rw [hB2]; simp [Fin.sum_univ_five, finAdd, finSub, c5S2Star_yDim, c5_erase_ne_univ, c5_erase_eq_iff]
        omega
      · have v0 : B0.yDim (Finset.univ.erase d) hU1 (finAdd d 2) = 7 := by rw [hB0]; simp [Fin.sum_univ_five, finAdd, finSub, c5Mpair_yDim, c5_erase_ne_univ, c5_erase_eq_iff]
        have v1 : B1.yDim (Finset.univ.erase d) hU1 (finAdd d 2) = 12 := by rw [hB1]; simp [Fin.sum_univ_five, finAdd, finSub, c5ST_yDim, c5_erase_ne_univ, c5_erase_eq_iff]
        have v2 : B2.yDim (Finset.univ.erase d) hU1 (finAdd d 2) = 9 := by rw [hB2]; simp [Fin.sum_univ_five, finAdd, finSub, c5S2Star_yDim, c5_erase_ne_univ, c5_erase_eq_iff]
        omega
      · have v0 : B0.yDim (Finset.univ.erase d) hU1 (finAdd d 3) = 7 := by rw [hB0]; simp [Fin.sum_univ_five, finAdd, finSub, c5Mpair_yDim, c5_erase_ne_univ, c5_erase_eq_iff]
        have v1 : B1.yDim (Finset.univ.erase d) hU1 (finAdd d 3) = 12 := by rw [hB1]; simp [Fin.sum_univ_five, finAdd, finSub, c5ST_yDim, c5_erase_ne_univ, c5_erase_eq_iff]
        have v2 : B2.yDim (Finset.univ.erase d) hU1 (finAdd d 3) = 9 := by rw [hB2]; simp [Fin.sum_univ_five, finAdd, finSub, c5S2Star_yDim, c5_erase_ne_univ, c5_erase_eq_iff]
        omega
      · have v0 : B0.yDim (Finset.univ.erase d) hU1 (finAdd d 4) = 17 := by rw [hB0]; simp [Fin.sum_univ_five, finAdd, finSub, c5Mpair_yDim, c5_erase_ne_univ, c5_erase_eq_iff]
        have v1 : B1.yDim (Finset.univ.erase d) hU1 (finAdd d 4) = 15 := by rw [hB1]; simp [Fin.sum_univ_five, finAdd, finSub, c5ST_yDim, c5_erase_ne_univ, c5_erase_eq_iff]
        have v2 : B2.yDim (Finset.univ.erase d) hU1 (finAdd d 4) = 6 := by rw [hB2]; simp [Fin.sum_univ_five, finAdd, finSub, c5S2Star_yDim, c5_erase_ne_univ, c5_erase_eq_iff]
        omega
  have hvalid : S.toSecAggScheme.IsValid := ⟨hdec, hsec⟩
  have hach : S.toSecAggScheme.AchievesRates (1 : ℝ) (51 / 73 : ℝ) (fun e => (S.keyDim e : ℝ) / (S.L : ℝ)) := by
    refine S.achievesRates_of_valid hvalid (fun k => ?_) (fun U1 hU1 k hk => ?_) (fun _ => le_rfl)
    · rw [hX_eq k, hL_eq]; norm_num
    · rw [hL_eq]
      calc (S.yDim U1 hU1 k : ℝ) / 730
          ≤ (510 : ℝ) / 730 := div_le_div_of_nonneg_right (by exact_mod_cast hY_le U1 hU1 k hk) (by norm_num)
        _ = 51 / 73 := by norm_num
  exact subset_closure ⟨S.toSecAggScheme, fun e => (S.keyDim e : ℝ) / (S.L : ℝ), hach⟩

end C5Achievability

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
