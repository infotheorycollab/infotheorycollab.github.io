import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.SeparatorPart3
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.LinearScheme

/-!
# Theorem 8: Asymptotically Exact Universal All-Field Capacity of `K_{2, m}`

This module formalizes:
1. A reusable `LinearSecAgg.directSum` combinator for parallel concatenation of any finite
   family of `LinearSecAgg F H U T` schemes over the same finite field `F`.
2. Parametric single-layer all-field `LinearSecAgg` blocks `k2mLayerA` (`1e:DoubleStar`, `L = 1`)
   and `k2mLayerB` (`2c:T4a`, `L = 1`) on `K_{2, m}` (`m ≥ 2`, `U = m + 1`, `T = 0`), valid over
   every finite field `F` (including `F_2`).
3. Mixing `m` copies of Block A (`2m` layers) with `1` copy of Block B (`2m` layers) at
   blocklength `L = 2 m (m + 1)` achieving `(1, (m + 2) / (2 * (m + 1)))`.
4. **Theorem 8 (`thm_k2m_asymptotic`)**:
   - `m / (2m - 1) ≤ R2` for all `(1, R2) ∈ CommCapacityRegion (K_{2,m}) (m + 1) 0`
   - `(1, (m + 2) / (2 * (m + 1))) ∈ CommCapacityRegion (K_{2,m}) (m + 1) 0` (achieved over every `F` at `L = 2m(m + 1)`)
   - `Filter.Tendsto (fun m => sInf {R2 | (1, R2) ∈ CommCapacityRegion (K_{2, m}) (m + 1) 0}) Filter.atTop (nhds (1 / 2))`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

/-! ### 1. Reusable Direct Sum of a Finite Family of `LinearSecAgg` Schemes -/

section DirectSum

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {K U T : ℕ} {H : Hypergraph K}

/-- Canonical equivalence `Fin (∑ i, d i) ≃ Σ i : ι, Fin (d i)` for any `Fintype ι`. -/
noncomputable def sigmaFinEquiv {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    Fin (∑ i : ι, d i) ≃ (Σ i : ι, Fin (d i)) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Parallel concatenation (direct sum) of a finite family of `LinearSecAgg` schemes over `F`. -/
noncomputable def LinearSecAgg.directSum {ι : Type*} [Fintype ι]
    (S : ι → LinearSecAgg F H U T) (hL : 0 < ∑ i : ι, (S i).L) : LinearSecAgg F H U T where
  L := ∑ i : ι, (S i).L
  hL := hL
  keyDim := fun e => ∑ i : ι, (S i).keyDim e
  xDim := fun k => ∑ i : ι, (S i).xDim k
  yDim := fun U1 hU1 k => ∑ i : ι, (S i).yDim U1 hU1 k
  enc1 := fun k w z idx =>
    let p := sigmaFinEquiv (fun i => (S i).xDim k) idx
    (S p.1).enc1 k
      (fun l => w ((sigmaFinEquiv (fun i => (S i).L)).symm ⟨p.1, l⟩))
      (fun e l => z e ((sigmaFinEquiv (fun i => (S i).keyDim e.1)).symm ⟨p.1, l⟩)) p.2
  enc2 := fun U1 hU1 k hk w z idx =>
    let p := sigmaFinEquiv (fun i => (S i).yDim U1 hU1 k) idx
    (S p.1).enc2 U1 hU1 k hk
      (fun l => w ((sigmaFinEquiv (fun i => (S i).L)).symm ⟨p.1, l⟩))
      (fun e l => z e ((sigmaFinEquiv (fun i => (S i).keyDim e.1)).symm ⟨p.1, l⟩)) p.2
  enc1_add := fun k w₁ w₂ z₁ z₂ => by
    funext idx; dsimp only [Pi.add_apply]
    exact congrFun ((S _).enc1_add k _ _ _ _) _
  enc2_add := fun U1 hU1 k hk w₁ w₂ z₁ z₂ => by
    funext idx; dsimp only [Pi.add_apply]
    exact congrFun ((S _).enc2_add U1 hU1 k hk _ _ _ _) _

lemma LinearSecAgg.directSum_isDecodable {ι : Type*} [Fintype ι]
    (S : ι → LinearSecAgg F H U T) (hL : 0 < ∑ i : ι, (S i).L)
    (hdec : ∀ i : ι, ∀ (U1 U2 : Finset (Fin K)) (hU1 : U ≤ U1.card) (hsub : U2 ⊆ U1), U ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin ((S i).xDim k.1) → F) × (∀ k : ↥U2, Fin ((S i).yDim U1 hU1 k.1) → F)) →
          (Fin (S i).L → F),
        ∀ ω : (S i).toSecAggScheme.Omega,
          dec ((S i).toSecAggScheme.XSet U1 ω, (S i).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (S i).toSecAggScheme.Sigma U1 ω) :
    (LinearSecAgg.directSum S hL).toSecAggScheme.IsDecodable := by
  apply LinearSecAgg.isDecodable_of_decoder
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
    dsimp only [LinearSecAgg.directSum]
    rw [Equiv.apply_symm_apply]; rfl
  have heqY : (fun (k : ↥U2) j => ((LinearSecAgg.directSum S hL).toSecAggScheme.YSet U1 U2 hU1 hsub ω k :
      Fin ((LinearSecAgg.directSum S hL).yDim U1 hU1 k.1) → F)
      ((sigmaFinEquiv (fun i => (S i).yDim U1 hU1 k.1)).symm ⟨p.1, j⟩)) =
      (S p.1).toSecAggScheme.YSet U1 U2 hU1 hsub ωi := by
    funext k j
    change (LinearSecAgg.directSum S hL).enc2 U1 hU1 k.1 (hsub k.2) (ω (Sum.inl k.1))
      (fun e => ω (Sum.inr e.1))
      ((sigmaFinEquiv (fun i => (S i).yDim U1 hU1 k.1)).symm ⟨p.1, j⟩) = _
    dsimp only [LinearSecAgg.directSum]
    rw [Equiv.apply_symm_apply]; rfl
  dsimp only; rw [heqX, heqY, hr]
  dsimp [SecAggScheme.Sigma, SecAggScheme.W, ωi]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (ω (Sum.inl k)) (by rw [hp]; exact Equiv.symm_apply_apply (sigmaFinEquiv (fun i => (S i).L)) idx)

lemma LinearSecAgg.directSum_isSecure {ι : Type*} [Fintype ι]
    (S : ι → LinearSecAgg F H U T) (hL : 0 < ∑ i : ι, (S i).L)
    (hsh : ∀ i : ι, ∀ (U1 C : Finset (Fin K)) (hU1 : U ≤ U1.card), C.card ≤ T →
      ∀ (Δw : Fin K → Fin (S i).L → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin (S i).L, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : {e // e ∈ H.edges}, Fin ((S i).keyDim e) → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, (S i).enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ hk : k ∈ U1, (S i).enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0)) :
    (LinearSecAgg.directSum S hL).toSecAggScheme.IsSecure := by
  apply LinearSecAgg.isSecure_of_keyShift
  intro U1 C hU1 hCT Δw hΔwC hΔwSum
  have hi : ∀ i : ι, ∃ Δz : ∀ e : {e // e ∈ H.edges}, Fin ((S i).keyDim e) → F,
      (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
      (∀ k, (S i).enc1 k (fun l => Δw k ((sigmaFinEquiv (fun j => (S j).L)).symm ⟨i, l⟩)) (fun e => Δz e.1) = 0) ∧
      (∀ k (hk : k ∈ U1), (S i).enc2 U1 hU1 k hk
        (fun l => Δw k ((sigmaFinEquiv (fun j => (S j).L)).symm ⟨i, l⟩)) (fun e => Δz e.1) = 0) := fun i =>
    hsh i U1 C hU1 hCT (fun k l => Δw k ((sigmaFinEquiv (fun j => (S j).L)).symm ⟨i, l⟩))
      (fun k hk => by funext l; exact congrFun (hΔwC k hk) _)
      (fun l => hΔwSum ((sigmaFinEquiv (fun j => (S j).L)).symm ⟨i, l⟩))
  choose Δz hΔzC hΔz1 hΔz2 using hi
  refine ⟨fun e idx =>
    let p := sigmaFinEquiv (fun i => (S i).keyDim e) idx
    Δz p.1 e p.2, ?_, ?_, ?_⟩
  · intro e hnd; funext idx; exact congrFun (hΔzC _ e hnd) _
  · intro k; funext idx; dsimp only [LinearSecAgg.directSum]
    set p := sigmaFinEquiv (fun i => (S i).xDim k) idx
    have harg : (fun (e : {e : ↥H.edges // k ∈ e.1}) l =>
        Δz (sigmaFinEquiv (fun i => (S i).keyDim e.1) ((sigmaFinEquiv (fun i => (S i).keyDim e.1)).symm ⟨p.1, l⟩)).1
          e.1 (sigmaFinEquiv (fun i => (S i).keyDim e.1) ((sigmaFinEquiv (fun i => (S i).keyDim e.1)).symm ⟨p.1, l⟩)).2) =
        fun (e : {e : ↥H.edges // k ∈ e.1}) => Δz p.1 e.1 := by
      funext e l; rw [Equiv.apply_symm_apply]
    simpa using (congrArg (fun g => (S p.1).enc1 k (fun l => Δw k ((sigmaFinEquiv (fun j => (S j).L)).symm ⟨p.1, l⟩)) g p.2) harg).trans
      (congrFun (hΔz1 p.1 k) p.2)
  · intro k hk; funext idx; dsimp only [LinearSecAgg.directSum]
    set p := sigmaFinEquiv (fun i => (S i).yDim U1 hU1 k) idx
    have harg : (fun (e : {e : ↥H.edges // k ∈ e.1}) l =>
        Δz (sigmaFinEquiv (fun i => (S i).keyDim e.1) ((sigmaFinEquiv (fun i => (S i).keyDim e.1)).symm ⟨p.1, l⟩)).1
          e.1 (sigmaFinEquiv (fun i => (S i).keyDim e.1) ((sigmaFinEquiv (fun i => (S i).keyDim e.1)).symm ⟨p.1, l⟩)).2) =
        fun (e : {e : ↥H.edges // k ∈ e.1}) => Δz p.1 e.1 := by
      funext e l; rw [Equiv.apply_symm_apply]
    simpa using (congrArg (fun g => (S p.1).enc2 U1 hU1 k hk (fun l => Δw k ((sigmaFinEquiv (fun j => (S j).L)).symm ⟨p.1, l⟩)) g p.2) harg).trans
      (congrFun (hΔz2 p.1 k hk) p.2)

end DirectSum

/-! ### 2. `K_{2, m}` Helpers and Edge Accessors -/

section K2mHelpers

/-- Center vertex `c ∈ {0, 1}` in `Fin (m + 2)`. -/
def vC (m : ℕ) (c : Fin 2) : Fin (m + 2) := ⟨c.1, by omega⟩

/-- Leaf vertex `r + 2` (`r : Fin m`) in `Fin (m + 2)`. -/
def vL (m : ℕ) (r : Fin m) : Fin (m + 2) := ⟨r.1 + 2, by omega⟩

/-- Extract leaf index `k - 2` when `2 ≤ k.1`. -/
def leafIdx (m : ℕ) (k : Fin (m + 2)) (h : 2 ≤ k.1) : Fin m := ⟨k.1 - 2, by omega⟩

lemma vL_leafIdx (m : ℕ) (k : Fin (m + 2)) (h : 2 ≤ k.1) : k = vL m (leafIdx m k h) := by
  ext; dsimp [vL, leafIdx]; omega

lemma univ_erase_ne {α : Type*} [DecidableEq α] [Fintype α] {a b : α} (h : a ≠ b) :
    (Finset.univ.erase a : Finset α) ≠ Finset.univ.erase b := fun heq =>
  h (by have ha : a ∉ (Finset.univ.erase b : Finset α) := heq ▸ Finset.notMem_erase a Finset.univ
        by_contra hne; exact ha (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))

lemma ite_add_zero_F {F : Type*} [AddMonoid F] (P : Prop) [Decidable P] (a b : F) :
    (if P then a + b else (0 : F)) = (if P then a else 0) + (if P then b else 0) := by
  split_ifs <;> simp

lemma ite_zero_add_F {F : Type*} [AddMonoid F] (P : Prop) [Decidable P] (a b : F) :
    (if P then (0 : F) else a + b) = (if P then 0 else a) + (if P then 0 else b) := by
  split_ifs <;> simp

/-- The opposite center `1 - b`. -/
def oppC (b : Fin 2) : Fin 2 := ⟨1 - b.1, by omega⟩

/-- Next leaf `(i + 1) % m`. -/
def nextL (m : ℕ) (hm : 2 ≤ m) (i : Fin m) : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

lemma oppC_ne (b : Fin 2) : oppC b ≠ b := by fin_cases b <;> decide
lemma oppC_oppC (b : Fin 2) : oppC (oppC b) = b := by fin_cases b <;> decide
lemma fin2_eq_or_oppC (b c : Fin 2) : c = b ∨ c = oppC b := by fin_cases b <;> fin_cases c <;> decide
lemma vC_ne_vL (m : ℕ) (c : Fin 2) (r : Fin m) : vC m c ≠ vL m r := by
  intro h; have := congrArg Fin.val h; dsimp [vC, vL] at this; omega
lemma vC_inj (m : ℕ) : Function.Injective (vC m) := fun a b h => Fin.ext (by simpa [vC] using congrArg Fin.val h)
lemma vL_inj (m : ℕ) : Function.Injective (vL m) := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [vL] at this; omega)
lemma nextL_ne (m : ℕ) (hm : 2 ≤ m) (i : Fin m) : nextL m hm i ≠ i := by
  intro h; have h1 := congrArg Fin.val h; dsimp [nextL] at h1
  by_cases hi : i.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hi] at h1; omega
  · have : i.1 + 1 = m := by omega
    rw [this, Nat.mod_self] at h1; omega

variable (m : ℕ) (hm : 2 ≤ m)

/-- Edge `{vC c, vL r}` as a subtype of `(Hypergraph.completeBipartiteTwo m hm).edges`. -/
def k2mEdgeSub (c : Fin 2) (r : Fin m) : ↥(Hypergraph.completeBipartiteTwo m hm).edges :=
  ⟨k2mEdge m c r, Finset.mem_image.mpr ⟨(c, r), Finset.mem_univ _, rfl⟩⟩

lemma mem_k2mEdge_left (c : Fin 2) (r : Fin m) : vC m c ∈ (k2mEdgeSub m hm c r).1 :=
  Finset.mem_insert_self _ _

lemma mem_k2mEdge_right (c : Fin 2) (r : Fin m) : vL m r ∈ (k2mEdgeSub m hm c r).1 :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

lemma mem_k2mEdge_leaf (c : Fin 2) (k : Fin (m + 2)) (h : 2 ≤ k.1) :
    k ∈ (k2mEdgeSub m hm c (leafIdx m k h)).1 :=
  Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (vL_leafIdx m k h))

lemma k2mEdgeSub_inj : Function.Injective (fun p : Fin 2 × Fin m => k2mEdgeSub m hm p.1 p.2) := by
  rintro ⟨c1, r1⟩ ⟨c2, r2⟩ h
  have h1 : k2mEdge m c1 r1 = k2mEdge m c2 r2 := congrArg Subtype.val h
  have hc1 : vC m c1 ∈ k2mEdge m c2 r2 := h1 ▸ Finset.mem_insert_self _ _
  have hr1 : vL m r1 ∈ k2mEdge m c2 r2 := h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hc : c1 = c2 := by
    rcases Finset.mem_insert.mp hc1 with h' | h'
    · exact vC_inj m h'
    · exact absurd (Finset.mem_singleton.mp h') (vC_ne_vL m c1 r2)
  have hr : r1 = r2 := by
    rcases Finset.mem_insert.mp hr1 with h' | h'
    · exact absurd h'.symm (vC_ne_vL m c2 r1)
    · exact vL_inj m (Finset.mem_singleton.mp h')
  exact Prod.ext hc hr

lemma k2mEdgeSub_bij : Function.Bijective (fun p : Fin 2 × Fin m => k2mEdgeSub m hm p.1 p.2) := by
  refine ⟨k2mEdgeSub_inj m hm, fun e => ?_⟩
  rcases Finset.mem_image.mp e.2 with ⟨p, _, hp⟩
  exact ⟨p, Subtype.ext hp⟩

/-- Build a global key vector on `K_{2,m}` from a function on `Fin 2 × Fin m`. -/
noncomputable def mkK2mZ {F : Type} {d : ℕ} (f : Fin 2 → Fin m → Fin d → F) :
    ∀ _e : ↥(Hypergraph.completeBipartiteTwo m hm).edges, Fin d → F := fun e =>
  let p := (Equiv.ofBijective _ (k2mEdgeSub_bij m hm)).symm e
  f p.1 p.2

lemma mkK2mZ_apply {F : Type} {d : ℕ} (f : Fin 2 → Fin m → Fin d → F) (c : Fin 2) (r : Fin m) :
    mkK2mZ m hm f (k2mEdgeSub m hm c r) = f c r := by
  dsimp only [mkK2mZ]
  have h : (Equiv.ofBijective (fun p : Fin 2 × Fin m => k2mEdgeSub m hm p.1 p.2) (k2mEdgeSub_bij m hm)).symm
      (k2mEdgeSub m hm c r) = (c, r) :=
    (Equiv.ofBijective _ (k2mEdgeSub_bij m hm)).symm_apply_apply (c, r)
  rw [h]

/-- Every survivor set `A` of size `≥ m + 1` in `Fin (m + 2)` is either `univ` or `univ.erase d`. -/
lemma k2m_survivor_cases (A : Finset (Fin (m + 2))) (hA : m + 1 ≤ A.card) :
    A = Finset.univ ∨ ∃ d : Fin (m + 2), A = Finset.univ.erase d := by
  have hle : A.card ≤ m + 2 := le_trans (Finset.card_le_univ A) (by simp)
  by_cases hfull : A.card = m + 2
  · left; exact Finset.eq_univ_of_card A (by simpa using hfull)
  · right
    have hcard : (Finset.univ \ A).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
    refine ⟨d, ?_⟩
    ext x; constructor
    · intro hx; exact Finset.mem_erase.mpr ⟨fun hxd => by
        have : d ∈ Finset.univ \ A := by rw [hd]; exact Finset.mem_singleton_self d
        exact (Finset.mem_sdiff.mp this).2 (hxd ▸ hx), Finset.mem_univ _⟩
    · intro hx; by_contra hna
      have : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hna⟩
      rw [hd] at this; exact (Finset.mem_erase.mp hx).1 (Finset.mem_singleton.mp this)

/-- Decompose a sum over `Fin (m + 2)` into centers `{0, 1}` plus leaves `{2, ..., m + 1}`. -/
lemma sum_fin_k2m {M : Type*} [AddCommMonoid M] (f : Fin (m + 2) → M) :
    ∑ k : Fin (m + 2), f k = f (vC m 0) + f (vC m 1) + ∑ r : Fin m, f (vL m r) := by
  let e : Fin (m + 2) ≃ Fin 2 ⊕ Fin m :=
    { toFun := fun k => if h : k.1 < 2 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 2, by omega⟩
      invFun := fun s => match s with | Sum.inl c => vC m c | Sum.inr r => vL m r
      left_inv := fun k => by ext; dsimp only; split_ifs <;> simp [vC, vL] <;> omega
      right_inv := fun s => by
        cases s with
        | inl c => simp [vC, c.2]
        | inr r => simp [vL] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fin.sum_univ_two]; rfl

end K2mHelpers

/-! ### 3. Single-Layer Block A (`1e:DoubleStar`, `L = 1`) over Every Field `F` -/

private def getW {F : Type} [Field F] [Fintype F] [DecidableEq F] {K U T : ℕ} {H : Hypergraph K}
    (S : LinearSecAgg F H U T) (ω : S.toSecAggScheme.Omega) (k : Fin K) : Fin S.L → F :=
  ω (Sum.inl k)

section K2mBlockA

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]
variable (m : ℕ) (hm : 2 ≤ m)

/-- Round-2 output dimension (0 or 1) of a single layer `(b, i)` of Block A (`1e:DoubleStar`). -/
def k2mA_yDim (b : Fin 2) (i : Fin m) (A : Finset (Fin (m + 2))) (_hA : m + 1 ≤ A.card) (k : Fin (m + 2)) : ℕ :=
  if A = Finset.univ then
    if k = vC m b ∨ k = vL m i then 1 else 0
  else if A = Finset.univ.erase (vC m (oppC b)) then
    if k = vL m i then 1 else 0
  else if A = Finset.univ.erase (vC m b) then
    if k ≠ vC m b then 1 else 0
  else if A = Finset.univ.erase (vL m i) then
    if k = vC m b ∨ k = vL m (nextL m hm i) ∨ k = vC m (oppC b) then 1 else 0
  else
    if k = vC m b then 1 else 0

/-- Round-1 encoder of layer `(b, i)` of Block A (`L = 1`, `keyDim = 4`).
    On edge `(c, r)`: coord `0` = `k_r` (on `b`), coord `1` = `a0` (on `(b, r0)`) / `j` (on `(bbar, r0)`),
    coord `2` = `a_r0` (on `(b, r0)`), coord `3` = Round-2 noise `n`. -/
def k2mA_enc1 (b : Fin 2) (i : Fin m) (k : Fin (m + 2)) (w : Fin 1 → F)
    (z : ∀ e : {e : ↥(Hypergraph.completeBipartiteTwo m hm).edges // k ∈ e.1}, Fin 4 → F) : Fin 1 → F :=
  fun _ =>
    if h1 : k = vC m b then
      w 0 + z ⟨k2mEdgeSub m hm b i, h1 ▸ mem_k2mEdge_left m hm b i⟩ 1 +
        ∑ r : Fin m, z ⟨k2mEdgeSub m hm b r, h1 ▸ mem_k2mEdge_left m hm b r⟩ 0
    else if h2 : k = vC m (oppC b) then
      w 0 - z ⟨k2mEdgeSub m hm (oppC b) i, h2 ▸ mem_k2mEdge_left m hm (oppC b) i⟩ 1
    else if h3 : k = vL m i then
      w 0 + z ⟨k2mEdgeSub m hm b i, h3 ▸ mem_k2mEdge_right m hm b i⟩ 2 -
        z ⟨k2mEdgeSub m hm b i, h3 ▸ mem_k2mEdge_right m hm b i⟩ 0 +
        z ⟨k2mEdgeSub m hm (oppC b) i, h3 ▸ mem_k2mEdge_right m hm (oppC b) i⟩ 1
    else
      have hge2 : 2 ≤ k.1 := by
        by_contra hlt; push Not at hlt
        have hc : k = vC m ⟨k.1, hlt⟩ := by ext; rfl
        have hb : (⟨k.1, hlt⟩ : Fin 2) = b ∨ (⟨k.1, hlt⟩ : Fin 2) = oppC b := fin2_eq_or_oppC b ⟨k.1, hlt⟩
        rcases hb with hb | hb
        · exact h1 (hc.trans (congrArg (vC m) hb))
        · exact h2 (hc.trans (congrArg (vC m) hb))
      let r : Fin m := ⟨k.1 - 2, by omega⟩
      have hkr : k = vL m r := by ext; dsimp [vL, r]; omega
      w 0 - z ⟨k2mEdgeSub m hm b r, hkr ▸ mem_k2mEdge_right m hm b r⟩ 0

/-- Round-2 scalar value of layer `(b, i)` of Block A (returned on `Fin (k2mA_yDim ...)`). -/
def k2mA_enc2_val (b : Fin 2) (i : Fin m) (A : Finset (Fin (m + 2))) (k : Fin (m + 2))
    (z : ∀ e : {e : ↥(Hypergraph.completeBipartiteTwo m hm).edges // k ∈ e.1}, Fin 4 → F) : F :=
  let r1 := nextL m hm i
  if A = Finset.univ then
    if h1 : k = vC m b then
      z ⟨k2mEdgeSub m hm b i, h1 ▸ mem_k2mEdge_left m hm b i⟩ 1 +
      z ⟨k2mEdgeSub m hm b i, h1 ▸ mem_k2mEdge_left m hm b i⟩ 2
    else if h2 : k = vL m i then
      z ⟨k2mEdgeSub m hm b i, h2 ▸ mem_k2mEdge_right m hm b i⟩ 1 +
      z ⟨k2mEdgeSub m hm b i, h2 ▸ mem_k2mEdge_right m hm b i⟩ 2
    else 0
  else if A = Finset.univ.erase (vC m (oppC b)) then
    if h2 : k = vL m i then
      z ⟨k2mEdgeSub m hm b i, h2 ▸ mem_k2mEdge_right m hm b i⟩ 1 +
      z ⟨k2mEdgeSub m hm b i, h2 ▸ mem_k2mEdge_right m hm b i⟩ 2 +
      z ⟨k2mEdgeSub m hm (oppC b) i, h2 ▸ mem_k2mEdge_right m hm (oppC b) i⟩ 1
    else 0
  else if A = Finset.univ.erase (vC m b) then
    if h1 : k = vC m (oppC b) then
      -(∑ r : Fin m, z ⟨k2mEdgeSub m hm (oppC b) r, h1 ▸ mem_k2mEdge_left m hm (oppC b) r⟩ 3)
    else if h2 : k = vL m i then
      z ⟨k2mEdgeSub m hm b i, h2 ▸ mem_k2mEdge_right m hm b i⟩ 2 -
      z ⟨k2mEdgeSub m hm b i, h2 ▸ mem_k2mEdge_right m hm b i⟩ 0 +
      z ⟨k2mEdgeSub m hm (oppC b) i, h2 ▸ mem_k2mEdge_right m hm (oppC b) i⟩ 3
    else if hge2 : 2 ≤ k.1 then
      -z ⟨k2mEdgeSub m hm b (leafIdx m k hge2), mem_k2mEdge_leaf m hm b k hge2⟩ 0 +
       z ⟨k2mEdgeSub m hm (oppC b) (leafIdx m k hge2), mem_k2mEdge_leaf m hm (oppC b) k hge2⟩ 3
    else 0
  else if A = Finset.univ.erase (vL m i) then
    if h1 : k = vC m b then
      z ⟨k2mEdgeSub m hm b i, h1 ▸ mem_k2mEdge_left m hm b i⟩ 1 +
      z ⟨k2mEdgeSub m hm b i, h1 ▸ mem_k2mEdge_left m hm b i⟩ 0 +
      z ⟨k2mEdgeSub m hm b r1, h1 ▸ mem_k2mEdge_left m hm b r1⟩ 3
    else if h2 : k = vL m r1 then
      -z ⟨k2mEdgeSub m hm b r1, h2 ▸ mem_k2mEdge_right m hm b r1⟩ 3 +
       z ⟨k2mEdgeSub m hm (oppC b) r1, h2 ▸ mem_k2mEdge_right m hm (oppC b) r1⟩ 3
    else if h3 : k = vC m (oppC b) then
      -z ⟨k2mEdgeSub m hm (oppC b) i, h3 ▸ mem_k2mEdge_left m hm (oppC b) i⟩ 1 -
       z ⟨k2mEdgeSub m hm (oppC b) r1, h3 ▸ mem_k2mEdge_left m hm (oppC b) r1⟩ 3
    else 0
  else
    -- `A = univ.erase (vL rStar)` for some `rStar ≠ i`:
    if h1 : k = vC m b then
      z ⟨k2mEdgeSub m hm b i, h1 ▸ mem_k2mEdge_left m hm b i⟩ 1 +
      z ⟨k2mEdgeSub m hm b i, h1 ▸ mem_k2mEdge_left m hm b i⟩ 2 +
      ∑ r : Fin m, if vL m r ∉ A then z ⟨k2mEdgeSub m hm b r, h1 ▸ mem_k2mEdge_left m hm b r⟩ 0 else 0
    else 0

/-- Single-layer Block A (`1e:DoubleStar`, `L = 1`) `LinearSecAgg` over any field `F`. -/
abbrev k2mLayerA (b : Fin 2) (i : Fin m) :
    LinearSecAgg F (Hypergraph.completeBipartiteTwo m hm) (m + 1) 0 where
  L := 1
  hL := by omega
  keyDim := fun _ => 4
  xDim := fun _ => 1
  yDim := k2mA_yDim m hm b i
  enc1 := k2mA_enc1 F m hm b i
  enc2 := fun A _hA k _hk _w z _ => k2mA_enc2_val F m hm b i A k z
  enc1_add := by
    intro k w₁ w₂ z₁ z₂; funext idx
    dsimp only [k2mA_enc1, Pi.add_apply]
    split_ifs <;> (try simp only [Pi.add_apply, Finset.sum_add_distrib]) <;> ring
  enc2_add := by
    intro A hA k hk w₁ w₂ z₁ z₂; funext idx
    dsimp only [k2mA_enc2_val, Pi.add_apply]
    split_ifs <;> (try simp only [Pi.add_apply, ite_add_zero_F, Finset.sum_add_distrib]) <;> ring

lemma k2mLayerA_dec (b : Fin 2) (i : Fin m) :
    ∀ (U1 U2 : Finset (Fin (m + 2))) (hU1 : m + 1 ≤ U1.card) (hsub : U2 ⊆ U1), m + 1 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin 1 → F) × (∀ k : ↥U2, Fin (k2mA_yDim m hm b i U1 hU1 k.1) → F)) → (Fin 1 → F),
        ∀ ω : (k2mLayerA F m hm b i).toSecAggScheme.Omega,
          dec ((k2mLayerA F m hm b i).toSecAggScheme.XSet U1 ω,
               (k2mLayerA F m hm b i).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (k2mLayerA F m hm b i).toSecAggScheme.Sigma U1 ω := by
  intro U1 U2 hU1 hsub hU2
  have hb_ne : vC m (oppC b) ≠ vC m b := fun h => oppC_ne b (vC_inj m h)
  have hsum_all : ∀ ω : (k2mLayerA F m hm b i).toSecAggScheme.Omega,
      ∑ k : Fin (m + 2), (k2mLayerA F m hm b i).toSecAggScheme.X k ω 0 =
        (∑ k : Fin (m + 2), getW (k2mLayerA F m hm b i) ω (k) 0) +
        (ω (Sum.inr (k2mEdgeSub m hm b i)) 1 + ω (Sum.inr (k2mEdgeSub m hm b i)) 2) := by
    intro ω
    have hX_b : (k2mLayerA F m hm b i).toSecAggScheme.X (vC m b) ω 0 =
        getW (k2mLayerA F m hm b i) ω ((vC m b)) 0 + ω (Sum.inr (k2mEdgeSub m hm b i)) 1 +
        ∑ r : Fin m, ω (Sum.inr (k2mEdgeSub m hm b r)) 0 := by
      simp [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mLayerA, k2mA_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W, getW]
    have hX_bbar : (k2mLayerA F m hm b i).toSecAggScheme.X (vC m (oppC b)) ω 0 =
        getW (k2mLayerA F m hm b i) ω ((vC m (oppC b))) 0 - ω (Sum.inr (k2mEdgeSub m hm (oppC b) i)) 1 := by
      simp [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mLayerA, k2mA_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W, getW, hb_ne]
    have hX_r : ∀ r : Fin m, (k2mLayerA F m hm b i).toSecAggScheme.X (vL m r) ω 0 =
        getW (k2mLayerA F m hm b i) ω ((vL m r)) 0 - ω (Sum.inr (k2mEdgeSub m hm b r)) 0 +
        (if r = i then ω (Sum.inr (k2mEdgeSub m hm b i)) 2 + ω (Sum.inr (k2mEdgeSub m hm (oppC b) i)) 1 else 0) := by
      intro r
      by_cases hri : r = i
      · subst hri
        dsimp only [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mA_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W]
        simp only [(vC_ne_vL m b r).symm, (vC_ne_vL m (oppC b) r).symm, ↓reduceDIte, ↓reduceIte]
        change getW (k2mLayerA F m hm b r) ω (vL m r) 0 + _ - _ + _ = getW (k2mLayerA F m hm b r) ω (vL m r) 0 - _ + _
        abel
      · have hne : vL m r ≠ vL m i := fun h => hri (vL_inj m h)
        simp only [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mLayerA, k2mA_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W,
          (vC_ne_vL m b r).symm, (vC_ne_vL m (oppC b) r).symm, hne, ↓reduceDIte, hri, ↓reduceIte, add_zero]
        have hr_eq : (⟨(vL m r).1 - 2, by dsimp [vL]; omega⟩ : Fin m) = r := by ext; dsimp [vL]; omega
        rw [hr_eq]; rfl
    rw [sum_fin_k2m m, sum_fin_k2m m]
    have h01 : ∀ g : Fin (m + 2) → F, g (vC m 0) + g (vC m 1) = g (vC m b) + g (vC m (oppC b)) := by
      intro g; fin_cases b <;> simp [oppC, add_comm]
    rw [h01 (fun k => (k2mLayerA F m hm b i).toSecAggScheme.X k ω 0),
        h01 (fun k => getW (k2mLayerA F m hm b i) ω k 0), hX_b, hX_bbar]
    simp_rw [hX_r, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp; ring
  rcases k2m_survivor_cases m U1 hU1 with rfl | ⟨d, rfl⟩
  · -- `U1 = Finset.univ`; `U2` misses at most 1 user, so `vC m b ∈ U2 ∨ vL m i ∈ U2`!
    have hmem : vC m b ∈ U2 ∨ vL m i ∈ U2 := by
      by_contra hnone; push Not at hnone
      have hsub2 : U2 ⊆ (Finset.univ.erase (vC m b)).erase (vL m i) := by
        intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hnone.2 (h ▸ hx), Finset.mem_erase.mpr ⟨fun h => hnone.1 (h ▸ hx), Finset.mem_univ _⟩⟩
      have hcard := Finset.card_le_card hsub2
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(vC_ne_vL m b i).symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
      omega
    by_cases hcb : vC m b ∈ U2
    · refine ⟨fun p _ => (∑ k : Fin (m + 2), p.1 ⟨k, Finset.mem_univ k⟩ 0) -
          p.2 ⟨vC m b, hcb⟩ ⟨0, by simp [k2mA_yDim]⟩, fun ω => ?_⟩
      funext l; fin_cases l
      have h1 := hsum_all ω
      have hY : (k2mLayerA F m hm b i).toSecAggScheme.Y Finset.univ hU1 (vC m b) (Finset.mem_univ _) ω ⟨0, by simp [k2mA_yDim]⟩ =
          ω (Sum.inr (k2mEdgeSub m hm b i)) 1 + ω (Sum.inr (k2mEdgeSub m hm b i)) 2 := by
        simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerA, k2mA_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z]
      change _ = ∑ k : Fin (m + 2), getW (k2mLayerA F m hm b i) ω (k) 0
      dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
      rw [h1, hY]; ring
    · have hli : vL m i ∈ U2 := hmem.resolve_left hcb
      refine ⟨fun p _ => (∑ k : Fin (m + 2), p.1 ⟨k, Finset.mem_univ k⟩ 0) -
          p.2 ⟨vL m i, hli⟩ ⟨0, by simp [k2mA_yDim]⟩, fun ω => ?_⟩
      funext l; fin_cases l
      have h1 := hsum_all ω
      have hY : (k2mLayerA F m hm b i).toSecAggScheme.Y Finset.univ hU1 (vL m i) (Finset.mem_univ _) ω ⟨0, by simp [k2mA_yDim]⟩ =
          ω (Sum.inr (k2mEdgeSub m hm b i)) 1 + ω (Sum.inr (k2mEdgeSub m hm b i)) 2 := by
        simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerA, k2mA_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z, (vC_ne_vL m b i).symm]
      change _ = ∑ k : Fin (m + 2), getW (k2mLayerA F m hm b i) ω (k) 0
      dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
      rw [h1, hY]; ring
  · -- `U1 = Finset.univ.erase d`, so `U2 = U1`!
    have hcard_er : (Finset.univ.erase d : Finset (Fin (m + 2))).card = m + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hEq : U2 = Finset.univ.erase d := Finset.eq_of_subset_of_card_le hsub (by omega)
    subst hEq
    have hne_univ : (Finset.univ.erase d : Finset (Fin (m + 2))) ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h; rw [hcard_er, Finset.card_univ, Fintype.card_fin] at this; omega
    have hsum_er : ∀ (g : Fin (m + 2) → F), ∑ k ∈ Finset.univ.erase d, g k = (∑ k : Fin (m + 2), g k) - g d := fun g => by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ d)]
    by_cases hd1 : d = vC m (oppC b)
    · subst hd1
      have hli : vL m i ∈ Finset.univ.erase (vC m (oppC b)) := Finset.mem_erase.mpr ⟨(vC_ne_vL m (oppC b) i).symm, Finset.mem_univ _⟩
      refine ⟨fun p _ => (∑ k ∈ (Finset.univ.erase (vC m (oppC b))).attach, p.1 k 0) -
          p.2 ⟨vL m i, hli⟩ ⟨0, by simp [k2mA_yDim, hne_univ]⟩, fun ω => ?_⟩
      funext l; fin_cases l
      change _ = ∑ k ∈ Finset.univ.erase (vC m (oppC b)), getW (k2mLayerA F m hm b i) ω (k) 0
      dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
      rw [Finset.sum_attach (Finset.univ.erase (vC m (oppC b))) (fun k => (k2mLayerA F m hm b i).toSecAggScheme.X k ω 0)]
      rw [hsum_er, hsum_er, hsum_all ω]
      have hXd : (k2mLayerA F m hm b i).toSecAggScheme.X (vC m (oppC b)) ω 0 =
          getW (k2mLayerA F m hm b i) ω ((vC m (oppC b))) 0 - ω (Sum.inr (k2mEdgeSub m hm (oppC b) i)) 1 := by
        simp [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mLayerA, k2mA_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W, getW, hb_ne]
      have hY : (k2mLayerA F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vC m (oppC b))) hU1 (vL m i) hli ω
          ⟨0, by simp [k2mA_yDim, hne_univ]⟩ =
          ω (Sum.inr (k2mEdgeSub m hm b i)) 1 + ω (Sum.inr (k2mEdgeSub m hm b i)) 2 +
          ω (Sum.inr (k2mEdgeSub m hm (oppC b) i)) 1 := by
        simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerA, k2mA_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z, hne_univ]
      rw [hXd, hY]; ring
    · by_cases hd2 : d = vC m b
      · subst hd2
        have hne1 : Finset.univ.erase (vC m b) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne hb_ne.symm
        refine ⟨fun p _ => (∑ k ∈ (Finset.univ.erase (vC m b)).attach, p.1 k 0) -
            (∑ k ∈ (Finset.univ.erase (vC m b)).attach,
              p.2 k ⟨0, by simp [k2mA_yDim, hne_univ, hne1, (Finset.mem_erase.mp k.2).1]⟩), fun ω => ?_⟩
        funext l; fin_cases l
        change _ = ∑ k ∈ Finset.univ.erase (vC m b), getW (k2mLayerA F m hm b i) ω (k) 0
        dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
        rw [Finset.sum_attach (Finset.univ.erase (vC m b)) (fun k => (k2mLayerA F m hm b i).toSecAggScheme.X k ω 0)]
        rw [hsum_er, hsum_er, hsum_all ω]
        have hXd : (k2mLayerA F m hm b i).toSecAggScheme.X (vC m b) ω 0 =
            getW (k2mLayerA F m hm b i) ω ((vC m b)) 0 + ω (Sum.inr (k2mEdgeSub m hm b i)) 1 +
            ∑ r : Fin m, ω (Sum.inr (k2mEdgeSub m hm b r)) 0 := by
          simp [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mLayerA, k2mA_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W, getW]
        have hsumY : ∑ k ∈ (Finset.univ.erase (vC m b)).attach,
            (k2mLayerA F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vC m b)) hU1 k.1 k.2 ω
              ⟨0, by simp [k2mA_yDim, hne_univ, hne1, (Finset.mem_erase.mp k.2).1]⟩ =
            ω (Sum.inr (k2mEdgeSub m hm b i)) 2 - ∑ r : Fin m, ω (Sum.inr (k2mEdgeSub m hm b r)) 0 := by
          have hval : ∀ k : ↥(Finset.univ.erase (vC m b)),
              (k2mLayerA F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vC m b)) hU1 k.1 k.2 ω
                ⟨0, by simp [k2mA_yDim, hne_univ, hne1, (Finset.mem_erase.mp k.2).1]⟩ =
              k2mA_enc2_val F m hm b i (Finset.univ.erase (vC m b)) k.1 (fun e => ω (Sum.inr e.1)) := fun _ => rfl
          simp_rw [hval]
          rw [Finset.sum_attach (Finset.univ.erase (vC m b)) (fun k => k2mA_enc2_val F m hm b i (Finset.univ.erase (vC m b)) k (fun e => ω (Sum.inr e.1)))]
          rw [hsum_er, sum_fin_k2m m]
          have h01 : ∀ g : Fin (m + 2) → F, g (vC m 0) + g (vC m 1) = g (vC m b) + g (vC m (oppC b)) := by
            intro g; fin_cases b <;> simp [oppC, add_comm]
          rw [h01 (fun k => k2mA_enc2_val F m hm b i (Finset.univ.erase (vC m b)) k (fun e => ω (Sum.inr e.1)))]
          have hYbbar : k2mA_enc2_val F m hm b i (Finset.univ.erase (vC m b)) (vC m (oppC b)) (fun e => ω (Sum.inr e.1)) =
              -(∑ r : Fin m, ω (Sum.inr (k2mEdgeSub m hm (oppC b) r)) 3) := by
            simp [k2mA_enc2_val, hne_univ, hne1]
          have hYr : ∀ r : Fin m, k2mA_enc2_val F m hm b i (Finset.univ.erase (vC m b)) (vL m r) (fun e => ω (Sum.inr e.1)) =
              -ω (Sum.inr (k2mEdgeSub m hm b r)) 0 + ω (Sum.inr (k2mEdgeSub m hm (oppC b) r)) 3 +
              (if r = i then ω (Sum.inr (k2mEdgeSub m hm b i)) 2 else 0) := by
            intro r; by_cases hri : r = i
            · subst hri; simp [k2mA_enc2_val, hne_univ, hne1, (vC_ne_vL m (oppC b) r).symm]; ring
            · have hne : vL m r ≠ vL m i := fun h => hri (vL_inj m h)
              simp only [k2mA_enc2_val, hne_univ, hne1, (vC_ne_vL m (oppC b) r).symm, hne, ↓reduceDIte, ↓reduceIte, hri, add_zero]
              have hge2 : 2 ≤ (vL m r).1 := by dsimp [vL]; omega
              rw [dif_pos hge2]
              have hl : ∀ c h, k2mEdgeSub m hm c (leafIdx m (vL m r) h) = k2mEdgeSub m hm c r :=
                fun c h => congrArg (k2mEdgeSub m hm c) (by ext; dsimp [leafIdx, vL]; omega)
              rw [hl b, hl (oppC b)]
          rw [hYbbar]; simp_rw [hYr, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq']
          simp; ring
        rw [hXd, hsumY]; ring
      · by_cases hd3 : d = vL m i
        · subst hd3
          have hne1 : Finset.univ.erase (vL m i) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne (vC_ne_vL m (oppC b) i).symm
          have hne2 : Finset.univ.erase (vL m i) ≠ Finset.univ.erase (vC m b) := univ_erase_ne (vC_ne_vL m b i).symm
          let r1 := nextL m hm i
          have hcb : vC m b ∈ Finset.univ.erase (vL m i) := Finset.mem_erase.mpr ⟨vC_ne_vL m b i, Finset.mem_univ _⟩
          have hr1 : vL m r1 ∈ Finset.univ.erase (vL m i) := Finset.mem_erase.mpr ⟨fun h => nextL_ne m hm i (vL_inj m h), Finset.mem_univ _⟩
          have hcbbar : vC m (oppC b) ∈ Finset.univ.erase (vL m i) := Finset.mem_erase.mpr ⟨vC_ne_vL m (oppC b) i, Finset.mem_univ _⟩
          refine ⟨fun p _ => (∑ k ∈ (Finset.univ.erase (vL m i)).attach, p.1 k 0) -
              (p.2 ⟨vC m b, hcb⟩ ⟨0, by simp [k2mA_yDim, hne_univ, hne1, hne2]⟩ +
               p.2 ⟨vL m r1, hr1⟩ ⟨0, by simp [k2mA_yDim, hne_univ, hne1, hne2, r1]⟩ +
               p.2 ⟨vC m (oppC b), hcbbar⟩ ⟨0, by simp [k2mA_yDim, hne_univ, hne1, hne2]⟩), fun ω => ?_⟩
          funext l; fin_cases l
          change _ = ∑ k ∈ Finset.univ.erase (vL m i), getW (k2mLayerA F m hm b i) ω (k) 0
          dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
          rw [Finset.sum_attach (Finset.univ.erase (vL m i)) (fun k => (k2mLayerA F m hm b i).toSecAggScheme.X k ω 0)]
          rw [hsum_er, hsum_er, hsum_all ω]
          have hXd : (k2mLayerA F m hm b i).toSecAggScheme.X (vL m i) ω 0 =
              getW (k2mLayerA F m hm b i) ω ((vL m i)) 0 + ω (Sum.inr (k2mEdgeSub m hm b i)) 2 -
              ω (Sum.inr (k2mEdgeSub m hm b i)) 0 + ω (Sum.inr (k2mEdgeSub m hm (oppC b) i)) 1 := by
            simp [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mLayerA, k2mA_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W, getW,
              (vC_ne_vL m b i).symm, (vC_ne_vL m (oppC b) i).symm]
          have hY1 : (k2mLayerA F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vL m i)) hU1 (vC m b) hcb ω
              ⟨0, by simp [k2mA_yDim, hne_univ, hne1, hne2]⟩ =
              ω (Sum.inr (k2mEdgeSub m hm b i)) 1 + ω (Sum.inr (k2mEdgeSub m hm b i)) 0 +
              ω (Sum.inr (k2mEdgeSub m hm b r1)) 3 := by
            simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerA, k2mA_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z, hne_univ, hne1, hne2, r1]
          have hY2 : (k2mLayerA F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vL m i)) hU1 (vL m r1) hr1 ω
              ⟨0, by simp [k2mA_yDim, hne_univ, hne1, hne2, r1]⟩ =
              -ω (Sum.inr (k2mEdgeSub m hm b r1)) 3 + ω (Sum.inr (k2mEdgeSub m hm (oppC b) r1)) 3 := by
            simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerA, k2mA_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z, hne_univ, hne1, hne2,
              (vC_ne_vL m b r1).symm, r1]
          have hY3 : (k2mLayerA F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vL m i)) hU1 (vC m (oppC b)) hcbbar ω
              ⟨0, by simp [k2mA_yDim, hne_univ, hne1, hne2]⟩ =
              -ω (Sum.inr (k2mEdgeSub m hm (oppC b) i)) 1 - ω (Sum.inr (k2mEdgeSub m hm (oppC b) r1)) 3 := by
            simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerA, k2mA_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z, hne_univ, hne1, hne2,
              hb_ne, vC_ne_vL m (oppC b) r1, r1]
          rw [hXd, hY1, hY2, hY3]; ring
        · -- `d = vL rStar` for some `rStar ≠ i`:
          have hge2 : 2 ≤ d.1 := by
            by_contra hlt; push Not at hlt
            have hc : d = vC m ⟨d.1, hlt⟩ := by ext; rfl
            rcases fin2_eq_or_oppC b ⟨d.1, hlt⟩ with hb | hb
            · exact hd2 (hc.trans (congrArg (vC m) hb))
            · exact hd1 (hc.trans (congrArg (vC m) hb))
          obtain ⟨rStar, rfl⟩ : ∃ rStar : Fin m, d = vL m rStar :=
            ⟨⟨d.1 - 2, by omega⟩, by ext; dsimp [vL]; omega⟩
          have hrne : rStar ≠ i := fun h => hd3 (congrArg (vL m) h)
          have hne1 : Finset.univ.erase (vL m rStar) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne (vC_ne_vL m (oppC b) rStar).symm
          have hne2 : Finset.univ.erase (vL m rStar) ≠ Finset.univ.erase (vC m b) := univ_erase_ne (vC_ne_vL m b rStar).symm
          have hne3 : Finset.univ.erase (vL m rStar) ≠ Finset.univ.erase (vL m i) := univ_erase_ne (fun h => hrne (vL_inj m h))
          have hcb : vC m b ∈ Finset.univ.erase (vL m rStar) := Finset.mem_erase.mpr ⟨vC_ne_vL m b rStar, Finset.mem_univ _⟩
          refine ⟨fun p _ => (∑ k ∈ (Finset.univ.erase (vL m rStar)).attach, p.1 k 0) -
              p.2 ⟨vC m b, hcb⟩ ⟨0, by simp [k2mA_yDim, hne_univ, hne1, hne2, hne3]⟩, fun ω => ?_⟩
          funext l; fin_cases l
          change _ = ∑ k ∈ Finset.univ.erase (vL m rStar), getW (k2mLayerA F m hm b i) ω (k) 0
          dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
          rw [Finset.sum_attach (Finset.univ.erase (vL m rStar)) (fun k => (k2mLayerA F m hm b i).toSecAggScheme.X k ω 0)]
          rw [hsum_er, hsum_er, hsum_all ω]
          have hXd : (k2mLayerA F m hm b i).toSecAggScheme.X (vL m rStar) ω 0 =
              getW (k2mLayerA F m hm b i) ω ((vL m rStar)) 0 - ω (Sum.inr (k2mEdgeSub m hm b rStar)) 0 := by
            simp only [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mLayerA, k2mA_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W,
              (vC_ne_vL m b rStar).symm, (vC_ne_vL m (oppC b) rStar).symm, hd3, ↓reduceDIte]
            have hr_eq : (⟨(vL m rStar).1 - 2, by dsimp [vL]; omega⟩ : Fin m) = rStar := by ext; dsimp [vL]; omega
            rw [hr_eq]; rfl
          have hY : (k2mLayerA F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vL m rStar)) hU1 (vC m b) hcb ω
              ⟨0, by simp [k2mA_yDim, hne_univ, hne1, hne2, hne3]⟩ =
              ω (Sum.inr (k2mEdgeSub m hm b i)) 1 + ω (Sum.inr (k2mEdgeSub m hm b i)) 2 +
              ω (Sum.inr (k2mEdgeSub m hm b rStar)) 0 := by
            simp only [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerA, k2mA_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z,
              hne_univ, hne1, hne2, hne3, ↓reduceIte, ↓reduceDIte]
            have hcond : ∀ r : Fin m, (vL m r ∉ Finset.univ.erase (vL m rStar)) ↔ r = rStar := by
              intro r; simp [Finset.mem_erase, (vL_inj m).eq_iff]
            simp_rw [hcond, Finset.sum_ite_eq']; simp
          rw [hXd, hY]; ring

lemma k2mLayerA_keyShift (b : Fin 2) (i : Fin m) :
    ∀ (U1 C : Finset (Fin (m + 2))) (hU1 : m + 1 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin (m + 2) → Fin 1 → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin 1, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : ↥(Hypergraph.completeBipartiteTwo m hm).edges, Fin 4 → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin (m + 2), (k2mLayerA F m hm b i).enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin (m + 2), ∀ hk : k ∈ U1, (k2mLayerA F m hm b i).enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0) := by
  intro U1 C hU1 hCT Δw _ hSum
  have hC : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCT)
  subst hC; simp only [Finset.sdiff_empty] at hSum
  have hb_ne : vC m (oppC b) ≠ vC m b := fun h => oppC_ne b (vC_inj m h)
  have h01 : ∀ g : Fin (m + 2) → F, g (vC m 0) + g (vC m 1) = g (vC m b) + g (vC m (oppC b)) := by
    intro g; fin_cases b <;> simp [oppC, add_comm]
  let kr (r : Fin m) : F := if r = i then 0 else Δw (vL m r) 0
  let jv : F := Δw (vC m (oppC b)) 0
  let a0 : F := -Δw (vC m b) 0 - ∑ r : Fin m, kr r
  let ar0 : F := -Δw (vL m i) 0 - jv
  let r1 := nextL m hm i
  -- Choose the Round-2 noise coord `3` depending on `U1`:
  let noise (c : Fin 2) (r : Fin m) : F :=
    if U1 = Finset.univ.erase (vC m b) then
      if c = oppC b then (if r = i then -ar0 else kr r) else 0
    else if U1 = Finset.univ.erase (vL m i) then
      if r = r1 then (if c = b then -a0 else -jv) else 0
    else 0
  let Δz := mkK2mZ m hm fun c r =>
    ![if c = b then kr r else 0,
      if c = b then (if r = i then a0 else 0) else (if r = i then jv else 0),
      if c = b ∧ r = i then ar0 else 0,
      noise c r]
  refine ⟨Δz, fun e hnd => absurd (Finset.disjoint_empty_right _) hnd, fun k => ?_, fun k hk => ?_⟩
  · -- Check `enc1 = 0` for all `k` (uses `a0, ar0, jv, kr` independent of `U1`!):
    funext l; fin_cases l
    dsimp only [k2mLayerA, k2mA_enc1, Pi.zero_apply]
    by_cases h1 : k = vC m b
    · subst h1; rw [dif_pos rfl]; simp [Δz, mkK2mZ_apply, a0]; ring
    · rw [dif_neg h1]
      by_cases h2 : k = vC m (oppC b)
      · subst h2; rw [dif_pos rfl]; simp [Δz, mkK2mZ_apply, oppC_ne b, jv]
      · rw [dif_neg h2]
        by_cases h3 : k = vL m i
        · subst h3; rw [dif_pos rfl]; simp [Δz, mkK2mZ_apply, oppC_ne b, kr, ar0]; ring
        · rw [dif_neg h3]
          have hge2 : 2 ≤ k.1 := by
            by_contra hlt; push Not at hlt
            have hc : k = vC m ⟨k.1, hlt⟩ := by ext; rfl
            have hb : (⟨k.1, hlt⟩ : Fin 2) = b ∨ (⟨k.1, hlt⟩ : Fin 2) = oppC b := fin2_eq_or_oppC b ⟨k.1, hlt⟩
            rcases hb with hb | hb
            · exact h1 (hc.trans (congrArg (vC m) hb))
            · exact h2 (hc.trans (congrArg (vC m) hb))
          set r : Fin m := ⟨k.1 - 2, by omega⟩
          have hkr : k = vL m r := by ext; dsimp [vL, r]; omega
          have hri : r ≠ i := fun h => h3 (hkr.trans (congrArg (vL m) h))
          simp [Δz, mkK2mZ_apply, kr, hri, ← hkr]
  · -- Check `enc2 = 0` for all `k ∈ U1`:
    have hs := hSum 0
    have hsum_kr : ∑ r : Fin m, kr r = (∑ r : Fin m, Δw (vL m r) 0) - Δw (vL m i) 0 := by
      dsimp only [kr]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), if_pos rfl, add_zero]
      have hcongr : ∑ r ∈ Finset.univ.erase i, (if r = i then (0 : F) else Δw (vL m r) 0) =
          ∑ r ∈ Finset.univ.erase i, Δw (vL m r) 0 :=
        Finset.sum_congr rfl fun r hr => if_neg (Finset.mem_erase.mp hr).1
      rw [hcongr, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    funext l; dsimp only [k2mLayerA, Pi.zero_apply]
    rcases k2m_survivor_cases m U1 hU1 with rfl | ⟨d, rfl⟩
    · rw [sum_fin_k2m m, h01 (fun k => Δw k 0)] at hs
      dsimp only [k2mA_enc2_val]; rw [if_pos rfl]
      split_ifs <;> simp [Δz, mkK2mZ_apply, a0, ar0, jv, hsum_kr] <;>
        linear_combination (norm := ring) (-hs)
    · have hcard_er : (Finset.univ.erase d : Finset (Fin (m + 2))).card = m + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      have hne_univ : (Finset.univ.erase d : Finset (Fin (m + 2))) ≠ Finset.univ := fun h => by
        have := congrArg Finset.card h; rw [hcard_er, Finset.card_univ, Fintype.card_fin] at this; omega
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ d), sum_fin_k2m m, h01 (fun k => Δw k 0)] at hs
      by_cases hd1 : d = vC m (oppC b)
      · subst hd1; dsimp only [k2mA_enc2_val]; rw [if_neg hne_univ, if_pos rfl]
        split_ifs <;> simp [Δz, mkK2mZ_apply, oppC_ne b, a0, ar0, jv, hsum_kr] <;>
          linear_combination (norm := ring) (-hs)
      · by_cases hd2 : d = vC m b
        · subst hd2
          have hne1 : Finset.univ.erase (vC m b) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne hb_ne.symm
          dsimp only [k2mA_enc2_val]; rw [if_neg hne_univ, if_neg hne1, if_pos rfl]
          split_ifs with h1 h2 h3
          · simp only [Δz, mkK2mZ_apply, noise, ↓reduceIte, Matrix.cons_val]
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), if_pos rfl]
            have hcongr : ∑ r ∈ Finset.univ.erase i, (if r = i then -ar0 else kr r) = ∑ r ∈ Finset.univ.erase i, kr r :=
              Finset.sum_congr rfl fun r hr => if_neg (Finset.mem_erase.mp hr).1
            rw [hcongr, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
            simp only [kr, ↓reduceIte, sub_zero, ar0, jv, hsum_kr]
            linear_combination (norm := ring) (-hs)
          · simp [Δz, mkK2mZ_apply, noise, kr]
          · have hri : leafIdx m k h3 ≠ i := fun h => h2 ((vL_leafIdx m k h3).trans (congrArg (vL m) h))
            simp [Δz, mkK2mZ_apply, noise, kr, hri]
          · rfl
        · by_cases hd3 : d = vL m i
          · subst hd3
            have hne1 : Finset.univ.erase (vL m i) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne (vC_ne_vL m (oppC b) i).symm
            have hne2 : Finset.univ.erase (vL m i) ≠ Finset.univ.erase (vC m b) := univ_erase_ne (vC_ne_vL m b i).symm
            dsimp only [k2mA_enc2_val]; rw [if_neg hne_univ, if_neg hne1, if_neg hne2, if_pos rfl]
            split_ifs
            · simp [Δz, mkK2mZ_apply, noise, hne2, kr, r1]
            · simp [Δz, mkK2mZ_apply, noise, hne2, oppC_ne b, r1]
              dsimp only [a0, jv]; rw [hsum_kr]; linear_combination (norm := ring) (-hs)
            · simp [Δz, mkK2mZ_apply, noise, hne2, oppC_ne b, r1]
            · rfl
          · have hge2 : 2 ≤ d.1 := by
              by_contra hlt; push Not at hlt
              have hc : d = vC m ⟨d.1, hlt⟩ := by ext; rfl
              rcases fin2_eq_or_oppC b ⟨d.1, hlt⟩ with hb | hb
              · exact hd2 (hc.trans (congrArg (vC m) hb))
              · exact hd1 (hc.trans (congrArg (vC m) hb))
            obtain ⟨rStar, rfl⟩ : ∃ rStar : Fin m, d = vL m rStar :=
              ⟨⟨d.1 - 2, by omega⟩, by ext; dsimp [vL]; omega⟩
            have hrne : rStar ≠ i := fun h => hd3 (congrArg (vL m) h)
            have hne1 : Finset.univ.erase (vL m rStar) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne (vC_ne_vL m (oppC b) rStar).symm
            have hne2 : Finset.univ.erase (vL m rStar) ≠ Finset.univ.erase (vC m b) := univ_erase_ne (vC_ne_vL m b rStar).symm
            have hne3 : Finset.univ.erase (vL m rStar) ≠ Finset.univ.erase (vL m i) := univ_erase_ne (fun h => hrne (vL_inj m h))
            dsimp only [k2mA_enc2_val]; rw [if_neg hne_univ, if_neg hne1, if_neg hne2, if_neg hne3]
            split_ifs
            · have hcond : ∀ r : Fin m, (vL m r ∉ Finset.univ.erase (vL m rStar)) ↔ r = rStar := by
                intro r; simp [Finset.mem_erase, (vL_inj m).eq_iff]
              simp_rw [hcond, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
              simp [Δz, mkK2mZ_apply, a0, ar0, jv, kr, hrne, hsum_kr]
              linear_combination (norm := ring) (-hs)
            · rfl

end K2mBlockA

/-! ### 4. Single-Layer Block B (`2c:T4a`, `L = 1`) over Every Field `F` -/

section K2mBlockB

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]
variable (m : ℕ) (hm : 2 ≤ m)

/-- Round-2 output dimension (0 or 1) of a single layer `(b, i)` of Block B (`2c:T4a`). -/
def k2mB_yDim (b : Fin 2) (i : Fin m) (A : Finset (Fin (m + 2))) (_hA : m + 1 ≤ A.card) (k : Fin (m + 2)) : ℕ :=
  let r1 := nextL m hm i
  if A = Finset.univ then
    if k = vC m b ∨ k = vL m i ∨ k = vC m (oppC b) ∨ k = vL m r1 then 1 else 0
  else if A = Finset.univ.erase (vC m (oppC b)) then
    if k = vC m b ∨ (2 ≤ k.1 ∧ k ≠ vL m i) then 1 else 0
  else if A = Finset.univ.erase (vC m b) then
    if k = vC m (oppC b) ∨ k = vL m i then 1 else 0
  else if A = Finset.univ.erase (vL m i) then
    if k = vC m b ∨ (2 ≤ k.1 ∧ k ≠ vL m i) then 1 else 0
  else
    if k = vL m i ∨ k = vC m (oppC b) then 1 else 0

/-- Round-1 encoder of layer `(b, i)` of Block B (`L = 1`, `keyDim = 3`).
    On edge `(c, r)`: coord `0` = `u_{c, r}`, coord `1` = `k0` (on `(b, i)`) / `k_{bbar, r}` (on `(bbar, r)`),
    coord `2` = fresh Round-2 noise `s`. -/
def k2mB_enc1 (b : Fin 2) (i : Fin m) (k : Fin (m + 2)) (w : Fin 1 → F)
    (z : ∀ e : {e : ↥(Hypergraph.completeBipartiteTwo m hm).edges // k ∈ e.1}, Fin 3 → F) : Fin 1 → F :=
  fun _ =>
    let r1 := nextL m hm i
    if h1 : k = vC m b then
      w 0 + z ⟨k2mEdgeSub m hm b i, h1 ▸ mem_k2mEdge_left m hm b i⟩ 1
    else if h2 : k = vC m (oppC b) then
      w 0 + ∑ r : Fin m, if r = i then 0 else z ⟨k2mEdgeSub m hm (oppC b) r, h2 ▸ mem_k2mEdge_left m hm (oppC b) r⟩ 1
    else if h3 : k = vL m i then
      w 0 + z ⟨k2mEdgeSub m hm b i, h3 ▸ mem_k2mEdge_right m hm b i⟩ 0 -
        z ⟨k2mEdgeSub m hm b i, h3 ▸ mem_k2mEdge_right m hm b i⟩ 1
    else
      have hge2 : 2 ≤ k.1 := by
        by_contra hlt; push Not at hlt
        have hc : k = vC m ⟨k.1, hlt⟩ := by ext; rfl
        have hb : (⟨k.1, hlt⟩ : Fin 2) = b ∨ (⟨k.1, hlt⟩ : Fin 2) = oppC b := fin2_eq_or_oppC b ⟨k.1, hlt⟩
        rcases hb with hb | hb
        · exact h1 (hc.trans (congrArg (vC m) hb))
        · exact h2 (hc.trans (congrArg (vC m) hb))
      let r : Fin m := ⟨k.1 - 2, by omega⟩
      have hkr : k = vL m r := by ext; dsimp [vL, r]; omega
      w 0 - z ⟨k2mEdgeSub m hm (oppC b) r, hkr ▸ mem_k2mEdge_right m hm (oppC b) r⟩ 1 -
        (if r = r1 then z ⟨k2mEdgeSub m hm (oppC b) r, hkr ▸ mem_k2mEdge_right m hm (oppC b) r⟩ 0 else 0)

def k2mB_enc2_val (b : Fin 2) (i : Fin m) (A : Finset (Fin (m + 2))) (k : Fin (m + 2))
    (z : ∀ e : {e : ↥(Hypergraph.completeBipartiteTwo m hm).edges // k ∈ e.1}, Fin 3 → F) : F :=
  let r1 := nextL m hm i
  if A = Finset.univ then
    if h1 : k = vC m b then
      z ⟨k2mEdgeSub m hm b i, h1 ▸ mem_k2mEdge_left m hm b i⟩ 0 -
      z ⟨k2mEdgeSub m hm b r1, h1 ▸ mem_k2mEdge_left m hm b r1⟩ 0
    else if h2 : k = vL m i then
      z ⟨k2mEdgeSub m hm (oppC b) i, h2 ▸ mem_k2mEdge_right m hm (oppC b) i⟩ 0 -
      z ⟨k2mEdgeSub m hm b i, h2 ▸ mem_k2mEdge_right m hm b i⟩ 0
    else if h3 : k = vC m (oppC b) then
      z ⟨k2mEdgeSub m hm (oppC b) r1, h3 ▸ mem_k2mEdge_left m hm (oppC b) r1⟩ 0 -
      z ⟨k2mEdgeSub m hm (oppC b) i, h3 ▸ mem_k2mEdge_left m hm (oppC b) i⟩ 0
    else if h4 : k = vL m r1 then
      z ⟨k2mEdgeSub m hm b r1, h4 ▸ mem_k2mEdge_right m hm b r1⟩ 0 -
      z ⟨k2mEdgeSub m hm (oppC b) r1, h4 ▸ mem_k2mEdge_right m hm (oppC b) r1⟩ 0
    else 0
  else if A = Finset.univ.erase (vC m (oppC b)) then
    if h1 : k = vC m b then
      z ⟨k2mEdgeSub m hm b i, h1 ▸ mem_k2mEdge_left m hm b i⟩ 0 +
      ∑ r : Fin m, if r = i then 0 else z ⟨k2mEdgeSub m hm b r, h1 ▸ mem_k2mEdge_left m hm b r⟩ 2
    else if hge2 : 2 ≤ k.1 ∧ k ≠ vL m i then
      -z ⟨k2mEdgeSub m hm (oppC b) (leafIdx m k hge2.1), mem_k2mEdge_leaf m hm (oppC b) k hge2.1⟩ 1 -
       (if leafIdx m k hge2.1 = r1 then z ⟨k2mEdgeSub m hm (oppC b) (leafIdx m k hge2.1), mem_k2mEdge_leaf m hm (oppC b) k hge2.1⟩ 0 else 0) -
       z ⟨k2mEdgeSub m hm b (leafIdx m k hge2.1), mem_k2mEdge_leaf m hm b k hge2.1⟩ 2
    else 0
  else if A = Finset.univ.erase (vC m b) then
    if h1 : k = vC m (oppC b) then
      -z ⟨k2mEdgeSub m hm (oppC b) r1, h1 ▸ mem_k2mEdge_left m hm (oppC b) r1⟩ 0 +
       z ⟨k2mEdgeSub m hm (oppC b) i, h1 ▸ mem_k2mEdge_left m hm (oppC b) i⟩ 2
    else if h2 : k = vL m i then
      z ⟨k2mEdgeSub m hm b i, h2 ▸ mem_k2mEdge_right m hm b i⟩ 0 -
      z ⟨k2mEdgeSub m hm b i, h2 ▸ mem_k2mEdge_right m hm b i⟩ 1 -
      z ⟨k2mEdgeSub m hm (oppC b) i, h2 ▸ mem_k2mEdge_right m hm (oppC b) i⟩ 2
    else 0
  else if A = Finset.univ.erase (vL m i) then
    if h1 : k = vC m b then
      z ⟨k2mEdgeSub m hm b i, h1 ▸ mem_k2mEdge_left m hm b i⟩ 1 +
      ∑ r : Fin m, if r = i then 0 else z ⟨k2mEdgeSub m hm b r, h1 ▸ mem_k2mEdge_left m hm b r⟩ 2
    else if hge2 : 2 ≤ k.1 ∧ k ≠ vL m i then
      -(if leafIdx m k hge2.1 = r1 then z ⟨k2mEdgeSub m hm (oppC b) (leafIdx m k hge2.1), mem_k2mEdge_leaf m hm (oppC b) k hge2.1⟩ 0 else 0) -
       z ⟨k2mEdgeSub m hm b (leafIdx m k hge2.1), mem_k2mEdge_leaf m hm b k hge2.1⟩ 2
    else 0
  else
    -- `A = univ.erase (vL rStar)` for `rStar ≠ i`:
    if h1 : k = vL m i then
      z ⟨k2mEdgeSub m hm b i, h1 ▸ mem_k2mEdge_right m hm b i⟩ 0 +
      z ⟨k2mEdgeSub m hm (oppC b) i, h1 ▸ mem_k2mEdge_right m hm (oppC b) i⟩ 2
    else if h2 : k = vC m (oppC b) then
      (∑ r : Fin m, if vL m r ∉ A then z ⟨k2mEdgeSub m hm (oppC b) r, h2 ▸ mem_k2mEdge_left m hm (oppC b) r⟩ 1 else 0) -
      (if vL m r1 ∈ A then z ⟨k2mEdgeSub m hm (oppC b) r1, h2 ▸ mem_k2mEdge_left m hm (oppC b) r1⟩ 0 else 0) -
      z ⟨k2mEdgeSub m hm (oppC b) i, h2 ▸ mem_k2mEdge_left m hm (oppC b) i⟩ 2
    else 0

/-- Single-layer Block B (`2c:T4a`, `L = 1`) `LinearSecAgg` over any field `F`. -/
abbrev k2mLayerB (b : Fin 2) (i : Fin m) :
    LinearSecAgg F (Hypergraph.completeBipartiteTwo m hm) (m + 1) 0 where
  L := 1
  hL := by omega
  keyDim := fun _ => 3
  xDim := fun _ => 1
  yDim := k2mB_yDim m hm b i
  enc1 := k2mB_enc1 F m hm b i
  enc2 := fun A _hA k _hk _w z _ => k2mB_enc2_val F m hm b i A k z
  enc1_add := by
    intro k w₁ w₂ z₁ z₂; funext idx
    dsimp only [k2mB_enc1, Pi.add_apply]
    split_ifs <;> (try simp only [Pi.add_apply, ite_zero_add_F, ite_add_zero_F, Finset.sum_add_distrib]) <;> ring
  enc2_add := by
    intro A hA k hk w₁ w₂ z₁ z₂; funext idx
    dsimp only [k2mB_enc2_val, Pi.add_apply]
    by_cases hA1 : A = Finset.univ
    · rw [if_pos hA1, if_pos hA1, if_pos hA1]
      split_ifs <;> (try simp only [Pi.add_apply]) <;> ring
    · rw [if_neg hA1, if_neg hA1, if_neg hA1]
      by_cases hA2 : A = Finset.univ.erase (vC m (oppC b))
      · rw [if_pos hA2, if_pos hA2, if_pos hA2]
        split_ifs <;> (try simp only [Pi.add_apply, ite_zero_add_F, Finset.sum_add_distrib]) <;> ring
      · rw [if_neg hA2, if_neg hA2, if_neg hA2]
        by_cases hA3 : A = Finset.univ.erase (vC m b)
        · rw [if_pos hA3, if_pos hA3, if_pos hA3]
          split_ifs <;> (try simp only [Pi.add_apply]) <;> ring
        · rw [if_neg hA3, if_neg hA3, if_neg hA3]
          by_cases hA4 : A = Finset.univ.erase (vL m i)
          · rw [if_pos hA4, if_pos hA4, if_pos hA4]
            split_ifs <;> (try simp only [Pi.add_apply, ite_zero_add_F, Finset.sum_add_distrib]) <;> ring
          · rw [if_neg hA4, if_neg hA4, if_neg hA4]
            split_ifs <;> (try simp only [Pi.add_apply, ite_add_zero_F, Finset.sum_add_distrib]) <;> ring

lemma k2mLayerB_dec (b : Fin 2) (i : Fin m) :
    ∀ (U1 U2 : Finset (Fin (m + 2))) (hU1 : m + 1 ≤ U1.card) (hsub : U2 ⊆ U1), m + 1 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin 1 → F) × (∀ k : ↥U2, Fin (k2mB_yDim m hm b i U1 hU1 k.1) → F)) → (Fin 1 → F),
        ∀ ω : (k2mLayerB F m hm b i).toSecAggScheme.Omega,
          dec ((k2mLayerB F m hm b i).toSecAggScheme.XSet U1 ω,
               (k2mLayerB F m hm b i).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (k2mLayerB F m hm b i).toSecAggScheme.Sigma U1 ω := by
  intro U1 U2 hU1 hsub hU2
  let r1 := nextL m hm i
  have hr1_ne : r1 ≠ i := nextL_ne m hm i
  have hb_ne : vC m (oppC b) ≠ vC m b := fun h => oppC_ne b (vC_inj m h)
  have hsum_all : ∀ ω : (k2mLayerB F m hm b i).toSecAggScheme.Omega,
      ∑ k : Fin (m + 2), (k2mLayerB F m hm b i).toSecAggScheme.X k ω 0 =
        (∑ k : Fin (m + 2), getW (k2mLayerB F m hm b i) ω (k) 0) +
        (ω (Sum.inr (k2mEdgeSub m hm b i)) 0 - ω (Sum.inr (k2mEdgeSub m hm (oppC b) r1)) 0) := by
    intro ω
    have hX_b : (k2mLayerB F m hm b i).toSecAggScheme.X (vC m b) ω 0 =
        getW (k2mLayerB F m hm b i) ω ((vC m b)) 0 + ω (Sum.inr (k2mEdgeSub m hm b i)) 1 := by
      simp [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W, getW]
    have hX_bbar : (k2mLayerB F m hm b i).toSecAggScheme.X (vC m (oppC b)) ω 0 =
        getW (k2mLayerB F m hm b i) ω ((vC m (oppC b))) 0 +
        ∑ r : Fin m, if r = i then 0 else ω (Sum.inr (k2mEdgeSub m hm (oppC b) r)) 1 := by
      simp [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W, getW, hb_ne]
    have hX_r : ∀ r : Fin m, (k2mLayerB F m hm b i).toSecAggScheme.X (vL m r) ω 0 =
        getW (k2mLayerB F m hm b i) ω ((vL m r)) 0 -
        (if r = i then 0 else ω (Sum.inr (k2mEdgeSub m hm (oppC b) r)) 1) +
        (if r = i then ω (Sum.inr (k2mEdgeSub m hm b i)) 0 - ω (Sum.inr (k2mEdgeSub m hm b i)) 1 else 0) -
        (if r = r1 then ω (Sum.inr (k2mEdgeSub m hm (oppC b) r1)) 0 else 0) := by
      intro r; by_cases hri : r = i
      · subst hri
        dsimp only [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mB_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W]
        simp only [(vC_ne_vL m b r).symm, (vC_ne_vL m (oppC b) r).symm, ↓reduceDIte, ↓reduceIte, hr1_ne.symm]
        change getW (k2mLayerB F m hm b r) ω (vL m r) 0 + _ - _ = getW (k2mLayerB F m hm b r) ω (vL m r) 0 - 0 + _ - 0
        abel
      · have hne : vL m r ≠ vL m i := fun h => hri (vL_inj m h)
        simp only [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W,
          (vC_ne_vL m b r).symm, (vC_ne_vL m (oppC b) r).symm, hne, ↓reduceDIte, hri, ↓reduceIte, add_zero]
        have hr_eq : (⟨(vL m r).1 - 2, by dsimp [vL]; omega⟩ : Fin m) = r := by ext; dsimp [vL]; omega
        rw [hr_eq]; dsimp only [r1]
        by_cases hrr1 : r = nextL m hm i
        · subst hrr1; simp [getW]
        · simp [hrr1, getW]
    rw [sum_fin_k2m m, sum_fin_k2m m]
    have h01 : ∀ g : Fin (m + 2) → F, g (vC m 0) + g (vC m 1) = g (vC m b) + g (vC m (oppC b)) := by
      intro g; fin_cases b <;> simp [oppC, add_comm]
    rw [h01 (fun k => (k2mLayerB F m hm b i).toSecAggScheme.X k ω 0),
        h01 (fun k => getW (k2mLayerB F m hm b i) ω k 0), hX_b, hX_bbar]
    simp_rw [hX_r, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp; ring
  rcases k2m_survivor_cases m U1 hU1 with rfl | ⟨d, rfl⟩
  · -- `U1 = Finset.univ`: the 4 users `{vC b, vL i, vC bbar, vL r1}` send a zero-sum 4-tuple,
    -- and `u_{b, i} - u_{bbar, r1} = -(Y_{vL i} + Y_{vC bbar}) = Y_{vC b} + Y_{vL r1}`!
    -- Since `U2` misses at most 1 user, EITHER `{vL i, vC bbar} ⊆ U2` OR `{vC b, vL r1} ⊆ U2`!
    by_cases hpair : vL m i ∈ U2 ∧ vC m (oppC b) ∈ U2
    · refine ⟨fun p _ => (∑ k : Fin (m + 2), p.1 ⟨k, Finset.mem_univ k⟩ 0) +
          (p.2 ⟨vL m i, hpair.1⟩ ⟨0, by simp [k2mB_yDim]⟩ +
           p.2 ⟨vC m (oppC b), hpair.2⟩ ⟨0, by simp [k2mB_yDim]⟩), fun ω => ?_⟩
      funext l; fin_cases l
      change _ = ∑ k : Fin (m + 2), getW (k2mLayerB F m hm b i) ω (k) 0
      dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
      rw [hsum_all ω]
      have hY1 : (k2mLayerB F m hm b i).toSecAggScheme.Y Finset.univ hU1 (vL m i) (Finset.mem_univ _) ω ⟨0, by simp [k2mB_yDim]⟩ =
          ω (Sum.inr (k2mEdgeSub m hm (oppC b) i)) 0 - ω (Sum.inr (k2mEdgeSub m hm b i)) 0 := by
        simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z, (vC_ne_vL m b i).symm]
      have hY2 : (k2mLayerB F m hm b i).toSecAggScheme.Y Finset.univ hU1 (vC m (oppC b)) (Finset.mem_univ _) ω ⟨0, by simp [k2mB_yDim]⟩ =
          ω (Sum.inr (k2mEdgeSub m hm (oppC b) r1)) 0 - ω (Sum.inr (k2mEdgeSub m hm (oppC b) i)) 0 := by
        simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z, hb_ne, vC_ne_vL m (oppC b) i, r1]
      rw [hY1, hY2]; ring
    · have hpair2 : vC m b ∈ U2 ∧ vL m r1 ∈ U2 := by
        have hdrop : ∃ d0, U2 = Finset.univ.erase d0 := by
          rcases k2m_survivor_cases m U2 hU2 with rfl | hd0
          · exfalso; exact hpair ⟨Finset.mem_univ _, Finset.mem_univ _⟩
          · exact hd0
        rcases hdrop with ⟨d0, rfl⟩
        have hd0_in : d0 = vL m i ∨ d0 = vC m (oppC b) := by
          by_contra hne; push Not at hne
          exact hpair ⟨Finset.mem_erase.mpr ⟨Ne.symm hne.1, Finset.mem_univ _⟩,
                       Finset.mem_erase.mpr ⟨Ne.symm hne.2, Finset.mem_univ _⟩⟩
        rcases hd0_in with rfl | rfl
        · exact ⟨Finset.mem_erase.mpr ⟨vC_ne_vL m b i, Finset.mem_univ _⟩,
                 Finset.mem_erase.mpr ⟨fun h => hr1_ne (vL_inj m h), Finset.mem_univ _⟩⟩
        · exact ⟨Finset.mem_erase.mpr ⟨hb_ne.symm, Finset.mem_univ _⟩,
                 Finset.mem_erase.mpr ⟨(vC_ne_vL m (oppC b) r1).symm, Finset.mem_univ _⟩⟩
      refine ⟨fun p _ => (∑ k : Fin (m + 2), p.1 ⟨k, Finset.mem_univ k⟩ 0) -
          (p.2 ⟨vC m b, hpair2.1⟩ ⟨0, by simp [k2mB_yDim]⟩ +
           p.2 ⟨vL m r1, hpair2.2⟩ ⟨0, by simp [k2mB_yDim, r1]⟩), fun ω => ?_⟩
      funext l; fin_cases l
      change _ = ∑ k : Fin (m + 2), getW (k2mLayerB F m hm b i) ω (k) 0
      dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
      rw [hsum_all ω]
      have hY1 : (k2mLayerB F m hm b i).toSecAggScheme.Y Finset.univ hU1 (vC m b) (Finset.mem_univ _) ω ⟨0, by simp [k2mB_yDim]⟩ =
          ω (Sum.inr (k2mEdgeSub m hm b i)) 0 - ω (Sum.inr (k2mEdgeSub m hm b r1)) 0 := by
        simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z, r1]
      have hY2 : (k2mLayerB F m hm b i).toSecAggScheme.Y Finset.univ hU1 (vL m r1) (Finset.mem_univ _) ω ⟨0, by dsimp only [k2mB_yDim, r1]; rw [if_pos rfl, if_pos (Or.inr (Or.inr (Or.inr rfl)))]; omega⟩ =
          ω (Sum.inr (k2mEdgeSub m hm b r1)) 0 - ω (Sum.inr (k2mEdgeSub m hm (oppC b) r1)) 0 := by
        simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z,
          (vC_ne_vL m b r1).symm, (vC_ne_vL m (oppC b) r1).symm, (vL_inj m).eq_iff, hr1_ne, r1]
      rw [hY1, hY2]; ring
  · have hcard_er : (Finset.univ.erase d : Finset (Fin (m + 2))).card = m + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hEq : U2 = Finset.univ.erase d := Finset.eq_of_subset_of_card_le hsub (by omega)
    subst hEq
    have hne_univ : (Finset.univ.erase d : Finset (Fin (m + 2))) ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h; rw [hcard_er, Finset.card_univ, Fintype.card_fin] at this; omega
    have hsum_er : ∀ (g : Fin (m + 2) → F), ∑ k ∈ Finset.univ.erase d, g k = (∑ k : Fin (m + 2), g k) - g d := fun g => by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ d)]
    by_cases hd1 : d = vC m (oppC b)
    · subst hd1
      have hcb : vC m b ∈ Finset.univ.erase (vC m (oppC b)) := Finset.mem_erase.mpr ⟨hb_ne.symm, Finset.mem_univ _⟩
      refine ⟨fun p _ => (∑ k ∈ (Finset.univ.erase (vC m (oppC b))).attach, p.1 k 0) -
          (p.2 ⟨vC m b, hcb⟩ ⟨0, by simp [k2mB_yDim, hne_univ]⟩ +
           ∑ r : Fin m, if hri : r = i then 0 else
             p.2 ⟨vL m r, Finset.mem_erase.mpr ⟨(vC_ne_vL m (oppC b) r).symm, Finset.mem_univ _⟩⟩
               ⟨0, by dsimp only [k2mB_yDim]; rw [if_neg hne_univ, if_pos rfl, if_pos (Or.inr ⟨by dsimp [vL]; omega, fun h => hri (vL_inj m h)⟩)]; omega⟩), fun ω => ?_⟩
      funext l; fin_cases l
      change _ = ∑ k ∈ Finset.univ.erase (vC m (oppC b)), getW (k2mLayerB F m hm b i) ω (k) 0
      dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
      rw [Finset.sum_attach (Finset.univ.erase (vC m (oppC b))) (fun k => (k2mLayerB F m hm b i).toSecAggScheme.X k ω 0)]
      rw [hsum_er, hsum_er, hsum_all ω]
      have hXd : (k2mLayerB F m hm b i).toSecAggScheme.X (vC m (oppC b)) ω 0 =
          getW (k2mLayerB F m hm b i) ω ((vC m (oppC b))) 0 + ∑ r : Fin m, if r = i then 0 else ω (Sum.inr (k2mEdgeSub m hm (oppC b) r)) 1 := by
        simp [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W, getW, hb_ne]
      have hYb : (k2mLayerB F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vC m (oppC b))) hU1 (vC m b) hcb ω
          ⟨0, by simp [k2mB_yDim, hne_univ]⟩ =
          ω (Sum.inr (k2mEdgeSub m hm b i)) 0 +
          ∑ r : Fin m, if r = i then 0 else ω (Sum.inr (k2mEdgeSub m hm b r)) 2 := by
        simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z, hne_univ]
      have hYr : ∀ r : Fin m, (if hri : r = i then (0 : F) else
            (k2mLayerB F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vC m (oppC b))) hU1 (vL m r)
              (Finset.mem_erase.mpr ⟨(vC_ne_vL m (oppC b) r).symm, Finset.mem_univ _⟩) ω
              ⟨0, by dsimp only [k2mB_yDim]; rw [if_neg hne_univ, if_pos rfl, if_pos (Or.inr ⟨by dsimp [vL]; omega, fun h => hri (vL_inj m h)⟩)]; omega⟩) =
          -(if r = i then 0 else ω (Sum.inr (k2mEdgeSub m hm (oppC b) r)) 1) -
          (if r = i then 0 else ω (Sum.inr (k2mEdgeSub m hm b r)) 2) -
          (if r = r1 then ω (Sum.inr (k2mEdgeSub m hm (oppC b) r1)) 0 else 0) := by
        intro r; by_cases hri : r = i
        · subst hri; simp [hr1_ne.symm]
        · have hne : vL m r ≠ vL m i := fun h => hri (vL_inj m h)
          simp only [hri, ↓reduceDIte, ↓reduceIte, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc2_val,
            SecAggScheme.ZUser, SecAggScheme.Z, hne_univ, (vC_ne_vL m b r).symm, hne]
          have hge2 : 2 ≤ (vL m r).1 := by dsimp [vL]; omega
          have hr_eq : leafIdx m (vL m r) hge2 = r := by ext; dsimp [leafIdx, vL]; omega
          have hcond : 2 ≤ (vL m r).1 ∧ vL m r ≠ vL m i := ⟨hge2, hne⟩
          rw [dif_pos hcond]; dsimp only [r1]
          rw [show ∀ c, k2mEdgeSub m hm c (leafIdx m (vL m r) hcond.1) = k2mEdgeSub m hm c r from fun c => congrArg (k2mEdgeSub m hm c) hr_eq, hr_eq]
          by_cases hrr1 : r = nextL m hm i
          · subst hrr1; simp; abel
          · simp [hrr1]
      rw [hXd, hYb]; simp_rw [hYr, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq']
      simp; ring
    · by_cases hd2 : d = vC m b
      · subst hd2
        have hne1 : Finset.univ.erase (vC m b) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne hb_ne.symm
        have hcbbar : vC m (oppC b) ∈ Finset.univ.erase (vC m b) := Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ _⟩
        have hli : vL m i ∈ Finset.univ.erase (vC m b) := Finset.mem_erase.mpr ⟨(vC_ne_vL m b i).symm, Finset.mem_univ _⟩
        refine ⟨fun p _ => (∑ k ∈ (Finset.univ.erase (vC m b)).attach, p.1 k 0) -
            (p.2 ⟨vC m (oppC b), hcbbar⟩ ⟨0, by simp [k2mB_yDim, hne_univ, hne1]⟩ +
             p.2 ⟨vL m i, hli⟩ ⟨0, by simp [k2mB_yDim, hne_univ, hne1]⟩), fun ω => ?_⟩
        funext l; fin_cases l
        change _ = ∑ k ∈ Finset.univ.erase (vC m b), getW (k2mLayerB F m hm b i) ω (k) 0
        dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
        rw [Finset.sum_attach (Finset.univ.erase (vC m b)) (fun k => (k2mLayerB F m hm b i).toSecAggScheme.X k ω 0)]
        rw [hsum_er, hsum_er, hsum_all ω]
        have hXd : (k2mLayerB F m hm b i).toSecAggScheme.X (vC m b) ω 0 =
            getW (k2mLayerB F m hm b i) ω ((vC m b)) 0 + ω (Sum.inr (k2mEdgeSub m hm b i)) 1 := by
          simp [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W, getW]
        have hY1 : (k2mLayerB F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vC m b)) hU1 (vC m (oppC b)) hcbbar ω
            ⟨0, by simp [k2mB_yDim, hne_univ, hne1]⟩ =
            -ω (Sum.inr (k2mEdgeSub m hm (oppC b) r1)) 0 + ω (Sum.inr (k2mEdgeSub m hm (oppC b) i)) 2 := by
          simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z, hne_univ, hne1, r1]
        have hY2 : (k2mLayerB F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vC m b)) hU1 (vL m i) hli ω
            ⟨0, by simp [k2mB_yDim, hne_univ, hne1]⟩ =
            ω (Sum.inr (k2mEdgeSub m hm b i)) 0 - ω (Sum.inr (k2mEdgeSub m hm b i)) 1 - ω (Sum.inr (k2mEdgeSub m hm (oppC b) i)) 2 := by
          simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z, hne_univ, hne1,
            (vC_ne_vL m (oppC b) i).symm]
        rw [hXd, hY1, hY2]; ring
      · by_cases hd3 : d = vL m i
        · subst hd3
          have hne1 : Finset.univ.erase (vL m i) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne (vC_ne_vL m (oppC b) i).symm
          have hne2 : Finset.univ.erase (vL m i) ≠ Finset.univ.erase (vC m b) := univ_erase_ne (vC_ne_vL m b i).symm
          have hcb : vC m b ∈ Finset.univ.erase (vL m i) := Finset.mem_erase.mpr ⟨vC_ne_vL m b i, Finset.mem_univ _⟩
          refine ⟨fun p _ => (∑ k ∈ (Finset.univ.erase (vL m i)).attach, p.1 k 0) -
              (p.2 ⟨vC m b, hcb⟩ ⟨0, by simp [k2mB_yDim, hne_univ, hne1, hne2]⟩ +
               ∑ r : Fin m, if hri : r = i then 0 else
                 p.2 ⟨vL m r, Finset.mem_erase.mpr ⟨fun h => hri (vL_inj m h), Finset.mem_univ _⟩⟩
                   ⟨0, by dsimp only [k2mB_yDim]; rw [if_neg hne_univ, if_neg hne1, if_neg hne2, if_pos rfl, if_pos (Or.inr ⟨by dsimp [vL]; omega, fun h => hri (vL_inj m h)⟩)]; omega⟩), fun ω => ?_⟩
          funext l; fin_cases l
          change _ = ∑ k ∈ Finset.univ.erase (vL m i), getW (k2mLayerB F m hm b i) ω (k) 0
          dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
          rw [Finset.sum_attach (Finset.univ.erase (vL m i)) (fun k => (k2mLayerB F m hm b i).toSecAggScheme.X k ω 0)]
          rw [hsum_er, hsum_er, hsum_all ω]
          have hXd : (k2mLayerB F m hm b i).toSecAggScheme.X (vL m i) ω 0 =
              getW (k2mLayerB F m hm b i) ω ((vL m i)) 0 + ω (Sum.inr (k2mEdgeSub m hm b i)) 0 - ω (Sum.inr (k2mEdgeSub m hm b i)) 1 := by
            simp [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W, getW,
              (vC_ne_vL m b i).symm, (vC_ne_vL m (oppC b) i).symm]
          have hYb : (k2mLayerB F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vL m i)) hU1 (vC m b) hcb ω
              ⟨0, by simp [k2mB_yDim, hne_univ, hne1, hne2]⟩ =
              ω (Sum.inr (k2mEdgeSub m hm b i)) 1 + ∑ r : Fin m, if r = i then 0 else ω (Sum.inr (k2mEdgeSub m hm b r)) 2 := by
            simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z, hne_univ, hne1, hne2]
          have hYr : ∀ r : Fin m, (if hri : r = i then (0 : F) else
                (k2mLayerB F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vL m i)) hU1 (vL m r)
                  (Finset.mem_erase.mpr ⟨fun h => hri (vL_inj m h), Finset.mem_univ _⟩) ω
                  ⟨0, by dsimp only [k2mB_yDim]; rw [if_neg hne_univ, if_neg hne1, if_neg hne2, if_pos rfl, if_pos (Or.inr ⟨by dsimp [vL]; omega, fun h => hri (vL_inj m h)⟩)]; omega⟩) =
              -(if r = i then 0 else ω (Sum.inr (k2mEdgeSub m hm b r)) 2) -
              (if r = r1 then ω (Sum.inr (k2mEdgeSub m hm (oppC b) r1)) 0 else 0) := by
            intro r; by_cases hri : r = i
            · subst hri; simp [hr1_ne.symm]
            · have hne : vL m r ≠ vL m i := fun h => hri (vL_inj m h)
              simp only [hri, ↓reduceDIte, ↓reduceIte, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc2_val,
                SecAggScheme.ZUser, SecAggScheme.Z, hne_univ, hne1, hne2, (vC_ne_vL m b r).symm, hne]
              have hge2 : 2 ≤ (vL m r).1 := by dsimp [vL]; omega
              have hr_eq : leafIdx m (vL m r) hge2 = r := by ext; dsimp [leafIdx, vL]; omega
              have hcond : 2 ≤ (vL m r).1 ∧ vL m r ≠ vL m i := ⟨hge2, hne⟩
              rw [dif_pos hcond]; dsimp only [r1]
              rw [show ∀ c, k2mEdgeSub m hm c (leafIdx m (vL m r) hcond.1) = k2mEdgeSub m hm c r from fun c => congrArg (k2mEdgeSub m hm c) hr_eq, hr_eq]
              by_cases hrr1 : r = nextL m hm i
              · subst hrr1; simp; abel
              · simp [hrr1]
          rw [hXd, hYb]; simp_rw [hYr, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq']; simp; ring
        · have hge2 : 2 ≤ d.1 := by
            by_contra hlt; push Not at hlt
            have hc : d = vC m ⟨d.1, hlt⟩ := by ext; rfl
            rcases fin2_eq_or_oppC b ⟨d.1, hlt⟩ with hb | hb
            · exact hd2 (hc.trans (congrArg (vC m) hb))
            · exact hd1 (hc.trans (congrArg (vC m) hb))
          obtain ⟨rStar, rfl⟩ : ∃ rStar : Fin m, d = vL m rStar :=
            ⟨⟨d.1 - 2, by omega⟩, by ext; dsimp [vL]; omega⟩
          have hrne : rStar ≠ i := fun h => hd3 (congrArg (vL m) h)
          have hne1 : Finset.univ.erase (vL m rStar) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne (vC_ne_vL m (oppC b) rStar).symm
          have hne2 : Finset.univ.erase (vL m rStar) ≠ Finset.univ.erase (vC m b) := univ_erase_ne (vC_ne_vL m b rStar).symm
          have hne3 : Finset.univ.erase (vL m rStar) ≠ Finset.univ.erase (vL m i) := univ_erase_ne (fun h => hrne (vL_inj m h))
          have hli : vL m i ∈ Finset.univ.erase (vL m rStar) := Finset.mem_erase.mpr ⟨fun h => hrne (vL_inj m h.symm), Finset.mem_univ _⟩
          have hcbbar : vC m (oppC b) ∈ Finset.univ.erase (vL m rStar) := Finset.mem_erase.mpr ⟨vC_ne_vL m (oppC b) rStar, Finset.mem_univ _⟩
          refine ⟨fun p _ => (∑ k ∈ (Finset.univ.erase (vL m rStar)).attach, p.1 k 0) -
              (p.2 ⟨vL m i, hli⟩ ⟨0, by simp [k2mB_yDim, hne_univ, hne1, hne2, hne3]⟩ +
               p.2 ⟨vC m (oppC b), hcbbar⟩ ⟨0, by simp [k2mB_yDim, hne_univ, hne1, hne2, hne3]⟩), fun ω => ?_⟩
          funext l; fin_cases l
          change _ = ∑ k ∈ Finset.univ.erase (vL m rStar), getW (k2mLayerB F m hm b i) ω (k) 0
          dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
          rw [Finset.sum_attach (Finset.univ.erase (vL m rStar)) (fun k => (k2mLayerB F m hm b i).toSecAggScheme.X k ω 0)]
          rw [hsum_er, hsum_er, hsum_all ω]
          have hXd : (k2mLayerB F m hm b i).toSecAggScheme.X (vL m rStar) ω 0 =
              getW (k2mLayerB F m hm b i) ω ((vL m rStar)) 0 - ω (Sum.inr (k2mEdgeSub m hm (oppC b) rStar)) 1 -
              (if rStar = r1 then ω (Sum.inr (k2mEdgeSub m hm (oppC b) r1)) 0 else 0) := by
            simp only [SecAggScheme.X, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc1, SecAggScheme.ZUser, SecAggScheme.Z, SecAggScheme.W,
              (vC_ne_vL m b rStar).symm, (vC_ne_vL m (oppC b) rStar).symm, hd3, ↓reduceDIte]
            have hr_eq : (⟨(vL m rStar).1 - 2, by dsimp [vL]; omega⟩ : Fin m) = rStar := by ext; dsimp [vL]; omega
            rw [hr_eq]; dsimp only [r1]
            by_cases hrr1 : rStar = nextL m hm i
            · subst hrr1; simp [getW]
            · simp [hrr1, getW]
          have hY1 : (k2mLayerB F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vL m rStar)) hU1 (vL m i) hli ω
              ⟨0, by simp [k2mB_yDim, hne_univ, hne1, hne2, hne3]⟩ =
              ω (Sum.inr (k2mEdgeSub m hm b i)) 0 + ω (Sum.inr (k2mEdgeSub m hm (oppC b) i)) 2 := by
            simp [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z, hne_univ, hne1, hne2, hne3]
          have hY2 : (k2mLayerB F m hm b i).toSecAggScheme.Y (Finset.univ.erase (vL m rStar)) hU1 (vC m (oppC b)) hcbbar ω
              ⟨0, by simp [k2mB_yDim, hne_univ, hne1, hne2, hne3]⟩ =
              ω (Sum.inr (k2mEdgeSub m hm (oppC b) rStar)) 1 -
              (if rStar ≠ r1 then ω (Sum.inr (k2mEdgeSub m hm (oppC b) r1)) 0 else 0) -
              ω (Sum.inr (k2mEdgeSub m hm (oppC b) i)) 2 := by
            simp only [SecAggScheme.Y, LinearSecAgg.toSecAggScheme, k2mLayerB, k2mB_enc2_val, SecAggScheme.ZUser, SecAggScheme.Z,
              hne_univ, hne1, hne2, hne3, vC_ne_vL m (oppC b) i, ↓reduceIte, ↓reduceDIte]
            have hcond : ∀ r : Fin m, (vL m r ∉ Finset.univ.erase (vL m rStar)) ↔ r = rStar := by
              intro r; simp [Finset.mem_erase, (vL_inj m).eq_iff]
            have hcond2 : (vL m r1 ∈ Finset.univ.erase (vL m rStar)) ↔ rStar ≠ r1 := by
              simp [Finset.mem_erase, (vL_inj m).eq_iff, ne_comm]
            simp_rw [hcond, Finset.sum_ite_eq']
            rw [if_pos (Finset.mem_univ _), if_congr hcond2 rfl rfl]
          rw [hXd, hY1, hY2]
          by_cases hrr1 : rStar = r1 <;> simp [hrr1] <;> ring

lemma k2mLayerB_keyShift (b : Fin 2) (i : Fin m) :
    ∀ (U1 C : Finset (Fin (m + 2))) (hU1 : m + 1 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin (m + 2) → Fin 1 → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin 1, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : ↥(Hypergraph.completeBipartiteTwo m hm).edges, Fin 3 → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin (m + 2), (k2mLayerB F m hm b i).enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin (m + 2), ∀ hk : k ∈ U1, (k2mLayerB F m hm b i).enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0) := by
  intro U1 C hU1 hCT Δw _ hSum
  have hC : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCT)
  subst hC; simp only [Finset.sdiff_empty] at hSum
  let r1 := nextL m hm i
  have hr1_ne : r1 ≠ i := nextL_ne m hm i
  have hb_ne : vC m (oppC b) ≠ vC m b := fun h => oppC_ne b (vC_inj m h)
  have h01 : ∀ g : Fin (m + 2) → F, g (vC m 0) + g (vC m 1) = g (vC m b) + g (vC m (oppC b)) := by
    intro g; fin_cases b <;> simp [oppC, add_comm]
  let k0 : F := -Δw (vC m b) 0
  let ubi : F := -Δw (vC m b) 0 - Δw (vL m i) 0
  let ubbar1 : F := Δw (vC m (oppC b)) 0 + ∑ r : Fin m, if r = i then 0 else Δw (vL m r) 0
  let kbbar (r : Fin m) : F := if r = i then 0 else if r = r1 then Δw (vL m r1) 0 - ubbar1 else Δw (vL m r) 0
  -- Choose `u` on the 4-cycle: all equal to `ubi` when `U1 = univ` (since `ubi = ubbar1` when `∑ Δw = 0`!),
  -- and `u(b, i) = ubi`, `u(bbar, r1) = ubbar1` otherwise!
  let uval (c : Fin 2) (r : Fin m) : F :=
    if c = oppC b ∧ r = r1 then ubbar1 else ubi
  let sval (c : Fin 2) (r : Fin m) : F :=
    if U1 = Finset.univ.erase (vC m (oppC b)) then
      if c = b ∧ r ≠ i then -Δw (vL m r) 0 else 0
    else if U1 = Finset.univ.erase (vC m b) then
      if c = oppC b ∧ r = i then -Δw (vL m i) 0 else 0
    else if U1 = Finset.univ.erase (vL m i) then
      if c = b ∧ r = r1 then -ubbar1 else 0
    else
      if c = oppC b ∧ r = i then -ubi else 0
  let Δz := mkK2mZ m hm fun c r =>
    ![uval c r, if c = b then (if r = i then k0 else 0) else kbbar r, sval c r]
  have hsum_kbbar : ∑ r : Fin m, (if r = i then 0 else kbbar r) = -Δw (vC m (oppC b)) 0 := by
    have h1 : ∀ r : Fin m, (if r = i then (0 : F) else kbbar r) =
        (if r = i then 0 else Δw (vL m r) 0) - (if r = r1 then ubbar1 else 0) := by
      intro r; by_cases hri : r = i
      · subst hri; simp [hr1_ne.symm]
      · by_cases hrr1 : r = r1
        · subst hrr1; simp [kbbar, hri]
        · simp [kbbar, hri, hrr1]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp [ubbar1]
  refine ⟨Δz, fun e hnd => absurd (Finset.disjoint_empty_right _) hnd, fun k => ?_, fun k hk => ?_⟩
  · funext l; fin_cases l
    dsimp only [k2mLayerB, k2mB_enc1, Pi.zero_apply]
    by_cases h1 : k = vC m b
    · subst h1; rw [dif_pos rfl]; simp [Δz, mkK2mZ_apply, k0]
    · rw [dif_neg h1]
      by_cases h2 : k = vC m (oppC b)
      · subst h2; rw [dif_pos rfl]; simp [Δz, mkK2mZ_apply, oppC_ne b, hsum_kbbar]
      · rw [dif_neg h2]
        by_cases h3 : k = vL m i
        · subst h3; rw [dif_pos rfl]; simp [Δz, mkK2mZ_apply, uval, oppC_ne b, hr1_ne.symm, ubi, k0]
        · rw [dif_neg h3]
          have hge2 : 2 ≤ k.1 := by
            by_contra hlt; push Not at hlt
            have hc : k = vC m ⟨k.1, hlt⟩ := by ext; rfl
            have hb : (⟨k.1, hlt⟩ : Fin 2) = b ∨ (⟨k.1, hlt⟩ : Fin 2) = oppC b := fin2_eq_or_oppC b ⟨k.1, hlt⟩
            rcases hb with hb | hb
            · exact h1 (hc.trans (congrArg (vC m) hb))
            · exact h2 (hc.trans (congrArg (vC m) hb))
          set r : Fin m := ⟨k.1 - 2, by omega⟩
          have hkr : k = vL m r := by ext; dsimp [vL, r]; omega
          have hri : r ≠ i := fun h => h3 (hkr.trans (congrArg (vL m) h))
          simp [Δz, mkK2mZ_apply, oppC_ne b, kbbar, hri, uval, r1, ← hkr]
          by_cases hrr1 : r = nextL m hm i
          · rw [hkr, hrr1]; simp
          · simp [hrr1]
  · have hs := hSum 0
    have hsum_er_i : ∑ r : Fin m, (if r = i then (0 : F) else Δw (vL m r) 0) =
        (∑ r : Fin m, Δw (vL m r) 0) - Δw (vL m i) 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), if_pos rfl, add_zero]
      rw [Finset.sum_congr rfl (fun r hr => if_neg (Finset.mem_erase.mp hr).1), Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    funext l; dsimp only [k2mLayerB, Pi.zero_apply]
    rcases k2m_survivor_cases m U1 hU1 with rfl | ⟨d, rfl⟩
    · rw [sum_fin_k2m m, h01 (fun k => Δw k 0)] at hs
      dsimp only [k2mB_enc2_val]; rw [if_pos rfl]
      split_ifs <;> simp [Δz, mkK2mZ_apply, uval, oppC_ne b, (oppC_ne b).symm, hr1_ne.symm, ubi, ubbar1, hsum_er_i, r1] <;> (first | linear_combination hs | linear_combination -hs)
    · have hcard_er : (Finset.univ.erase d : Finset (Fin (m + 2))).card = m + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      have hne_univ : (Finset.univ.erase d : Finset (Fin (m + 2))) ≠ Finset.univ := fun h => by
        have := congrArg Finset.card h; rw [hcard_er, Finset.card_univ, Fintype.card_fin] at this; omega
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ d), sum_fin_k2m m, h01 (fun k => Δw k 0)] at hs
      by_cases hd1 : d = vC m (oppC b)
      · subst hd1; dsimp only [k2mB_enc2_val]; rw [if_neg hne_univ, if_pos rfl]
        by_cases h1 : k = vC m b
        · rw [dif_pos h1]
          simp only [Δz, mkK2mZ_apply, uval, oppC_ne b, (oppC_ne b).symm, false_and, ↓reduceIte, sval, true_and,
            Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail,
            Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one]
          have hcongr : ∑ r : Fin m, (if r = i then (0 : F) else if r ≠ i then -Δw (vL m r) 0 else 0) =
              -(∑ r : Fin m, if r = i then 0 else Δw (vL m r) 0) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_; split_ifs <;> ring
          rw [hcongr, hsum_er_i]; dsimp only [ubi]; linear_combination -hs
        · rw [dif_neg h1]
          by_cases h2 : 2 ≤ k.1 ∧ k ≠ vL m i
          · rw [dif_pos h2]
            have hri : leafIdx m k h2.1 ≠ i := fun h => h2.2 ((vL_leafIdx m k h2.1).trans (congrArg (vL m) h))
            by_cases hrr1 : leafIdx m k h2.1 = nextL m hm i
            · rw [if_pos hrr1]
              simp [Δz, mkK2mZ_apply, oppC_ne b, (oppC_ne b).symm, kbbar, hri, uval, sval, r1, hrr1, hr1_ne]
            · rw [if_neg hrr1]
              simp [Δz, mkK2mZ_apply, oppC_ne b, (oppC_ne b).symm, kbbar, hri, uval, sval, r1, hrr1]
          · rw [dif_neg h2]
      · by_cases hd2 : d = vC m b
        · subst hd2
          have hne1 : Finset.univ.erase (vC m b) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne hb_ne.symm
          dsimp only [k2mB_enc2_val]; rw [if_neg hne_univ, if_neg hne1, if_pos rfl]
          split_ifs
          · simp [Δz, mkK2mZ_apply, uval, sval, hne1, ubbar1, hsum_er_i, r1]; linear_combination -hs
          · simp [Δz, mkK2mZ_apply, uval, sval, hne1, oppC_ne b, (oppC_ne b).symm, ubi, k0]; ring
          · rfl
        · by_cases hd3 : d = vL m i
          · subst hd3
            have hne1 : Finset.univ.erase (vL m i) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne (vC_ne_vL m (oppC b) i).symm
            have hne2 : Finset.univ.erase (vL m i) ≠ Finset.univ.erase (vC m b) := univ_erase_ne (vC_ne_vL m b i).symm
            dsimp only [k2mB_enc2_val]; rw [if_neg hne_univ, if_neg hne1, if_neg hne2, if_pos rfl]
            by_cases h1 : k = vC m b
            · rw [dif_pos h1]
              simp only [Δz, mkK2mZ_apply, sval, hne1, hne2, ↓reduceIte, true_and,
                Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail,
                Function.comp_apply, Fin.succ_zero_eq_one]
              have hcongr : ∑ r : Fin m, (if r = i then (0 : F) else if r = r1 then -ubbar1 else 0) = -ubbar1 := by
                have h2' : ∀ r : Fin m, (if r = i then (0 : F) else if r = r1 then -ubbar1 else 0) = if r = r1 then -ubbar1 else 0 := by
                  intro r; by_cases hri : r = i; subst hri; simp [hr1_ne.symm]; simp [hri]
                simp_rw [h2', Finset.sum_ite_eq']; simp
              rw [hcongr]; dsimp only [k0, ubbar1]; rw [hsum_er_i]; linear_combination -hs
            · rw [dif_neg h1]
              by_cases h2 : 2 ≤ k.1 ∧ k ≠ vL m i
              · rw [dif_pos h2]
                by_cases hrr1 : leafIdx m k h2.1 = nextL m hm i
                · rw [if_pos hrr1]
                  simp [Δz, mkK2mZ_apply, uval, sval, hne1, hne2, oppC_ne b, (oppC_ne b).symm, r1, hrr1]
                · rw [if_neg hrr1]
                  simp [Δz, mkK2mZ_apply, uval, sval, hne1, hne2, oppC_ne b, (oppC_ne b).symm, r1, hrr1]
              · rw [dif_neg h2]
          · have hge2 : 2 ≤ d.1 := by
              by_contra hlt; push Not at hlt
              have hc : d = vC m ⟨d.1, hlt⟩ := by ext; rfl
              rcases fin2_eq_or_oppC b ⟨d.1, hlt⟩ with hb | hb
              · exact hd2 (hc.trans (congrArg (vC m) hb))
              · exact hd1 (hc.trans (congrArg (vC m) hb))
            obtain ⟨rStar, rfl⟩ : ∃ rStar : Fin m, d = vL m rStar :=
              ⟨⟨d.1 - 2, by omega⟩, by ext; dsimp [vL]; omega⟩
            have hrne : rStar ≠ i := fun h => hd3 (congrArg (vL m) h)
            have hne1 : Finset.univ.erase (vL m rStar) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne (vC_ne_vL m (oppC b) rStar).symm
            have hne2 : Finset.univ.erase (vL m rStar) ≠ Finset.univ.erase (vC m b) := univ_erase_ne (vC_ne_vL m b rStar).symm
            have hne3 : Finset.univ.erase (vL m rStar) ≠ Finset.univ.erase (vL m i) := univ_erase_ne (fun h => hrne (vL_inj m h))
            dsimp only [k2mB_enc2_val]; rw [if_neg hne_univ, if_neg hne1, if_neg hne2, if_neg hne3]
            by_cases h1 : k = vL m i
            · rw [dif_pos h1]
              simp [Δz, mkK2mZ_apply, uval, sval, hne1, hne2, hne3, oppC_ne b, (oppC_ne b).symm, ubi]; ring
            · rw [dif_neg h1]
              by_cases h2 : k = vC m (oppC b)
              · rw [dif_pos h2]
                have hcond : ∀ r : Fin m, (vL m r ∉ Finset.univ.erase (vL m rStar)) ↔ r = rStar := by
                  intro r; simp [Finset.mem_erase, (vL_inj m).eq_iff]
                have hcond2 : (vL m r1 ∈ Finset.univ.erase (vL m rStar)) ↔ rStar ≠ r1 := by
                  simp [Finset.mem_erase, (vL_inj m).eq_iff, ne_comm]
                simp_rw [hcond, Finset.sum_ite_eq']
                rw [if_pos (Finset.mem_univ _), if_congr hcond2 rfl rfl]
                by_cases hrr1 : rStar = nextL m hm i
                · subst hrr1
                  simp [Δz, mkK2mZ_apply, oppC_ne b, (oppC_ne b).symm, kbbar, hrne, uval, sval, hne1, hne2, hne3, r1, ubi, ubbar1, hsum_er_i]
                  linear_combination -hs
                · simp [Δz, mkK2mZ_apply, oppC_ne b, (oppC_ne b).symm, kbbar, hrne, uval, sval, hne1, hne2, hne3, r1, hrr1, ubi, ubbar1, hsum_er_i]
                  linear_combination -hs
              · rw [dif_neg h2]

end K2mBlockB

/-! ### 5. Combined `L = 2 m (m + 1)` All-Field Scheme and Theorem 8 (`thm:k2m-asymptotic`) -/

section Theorem8

/-- Combined all-field `LinearSecAgg` on `K_{2, m}` (`L = 2 m (m + 1)`) mixing `m` copies of
    Block A (`2m` layers) with `1` copy of Block B (`2m` layers), achieving `(1, (m + 2)/(2(m + 1)))`. -/
noncomputable def k2mCombinedScheme (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hm : 2 ≤ m) :
    LinearSecAgg F (Hypergraph.completeBipartiteTwo m hm) (m + 1) 0 :=
  let fam : (Fin m ⊕ Unit) × (Fin 2 × Fin m) →
      LinearSecAgg F (Hypergraph.completeBipartiteTwo m hm) (m + 1) 0 := fun p =>
    match p.1 with
    | Sum.inl _ => k2mLayerA F m hm p.2.1 p.2.2
    | Sum.inr _ => k2mLayerB F m hm p.2.1 p.2.2
  LinearSecAgg.directSum fam (by
    have hcard : ∑ p : (Fin m ⊕ Unit) × (Fin 2 × Fin m), (fam p).L = 2 * m * (m + 1) := by
      have h1 : ∀ p, (fam p).L = 1 := fun p => by rcases p with ⟨_ | _, _, _⟩ <;> dsimp only [fam] <;> rfl
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_unit, smul_eq_mul, mul_one]; ring
    rw [hcard]; positivity)

lemma k2mCombinedScheme_L (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) (hm : 2 ≤ m) :
    (k2mCombinedScheme F m hm).L = 2 * m * (m + 1) := by
  dsimp only [k2mCombinedScheme, LinearSecAgg.directSum]
  have h1 : ∀ p : (Fin m ⊕ Unit) × (Fin 2 × Fin m),
      (match p.1 with | Sum.inl _ => k2mLayerA F m hm p.2.1 p.2.2 | Sum.inr _ => k2mLayerB F m hm p.2.1 p.2.2).L = 1 :=
    fun p => by rcases p with ⟨_ | _, _, _⟩ <;> rfl
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit, smul_eq_mul, mul_one]; ring

lemma k2mCombinedScheme_achieves (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ Re : ↥(Hypergraph.completeBipartiteTwo m hm).edges → ℝ,
      (k2mCombinedScheme F m hm).toSecAggScheme.AchievesRates 1 (((m + 2 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) Re := by
  let S := k2mCombinedScheme F m hm
  have hL : S.L = 2 * m * (m + 1) := k2mCombinedScheme_L F m hm
  have hval : S.toSecAggScheme.IsValid := by
    refine ⟨LinearSecAgg.directSum_isDecodable _ _ (fun p => ?_),
            LinearSecAgg.directSum_isSecure _ _ (fun p => ?_)⟩
    · rcases p with ⟨_ | _, b, i⟩
      · exact k2mLayerA_dec F m hm b i
      · exact k2mLayerB_dec F m hm b i
    · rcases p with ⟨_ | _, b, i⟩
      · exact k2mLayerA_keyShift F m hm b i
      · exact k2mLayerB_keyShift F m hm b i
  -- Bound `yDim`: for every `A` (`|A| ≥ m + 1`) and `k ∈ A`, `S.yDim A hA k ≤ m * (m + 2)`!
  have hyDim_le : ∀ (A : Finset (Fin (m + 2))) (hA : m + 1 ≤ A.card) (k : Fin (m + 2)),
      k ∈ A → S.yDim A hA k ≤ m * (m + 2) := by
    intro A hA k hk
    have hsplit : S.yDim A hA k =
        m * (∑ b : Fin 2, ∑ i : Fin m, k2mA_yDim m hm b i A hA k) +
        (∑ b : Fin 2, ∑ i : Fin m, k2mB_yDim m hm b i A hA k) := by
      dsimp only [S, k2mCombinedScheme, LinearSecAgg.directSum]
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      simp_rw [Fintype.sum_unique, Fintype.sum_prod_type]
    rw [hsplit]
    -- Helper: `∑ i : Fin m, (if nextL m hm i = r then 1 else 0) = 1`:
    have hnext_bij : Function.Bijective (nextL m hm) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => ?_, rfl⟩
      have h1 := congrArg Fin.val hij; dsimp [nextL] at h1
      have h2 : i.1 % m = j.1 % m := Nat.ModEq.add_right_cancel' 1 h1
      rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h2; exact Fin.ext h2
    have hsum_next : ∀ r : Fin m, ∑ i : Fin m, (if nextL m hm i = r then (1 : ℕ) else 0) = 1 := fun r => by
      obtain ⟨i0, hi0⟩ := hnext_bij.2 r
      rw [Finset.sum_eq_single i0]
      · simp [hi0]
      · intro i _ hne; rw [if_neg (fun h => hne (hnext_bij.1 (h.trans hi0.symm)))]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Bound Block A sum and Block B sum by cases on `A` and `k` (center vs leaf):
    have hAB : (∑ b : Fin 2, ∑ i : Fin m, k2mA_yDim m hm b i A hA k) * m +
        (∑ b : Fin 2, ∑ i : Fin m, k2mB_yDim m hm b i A hA k) ≤ m * (m + 2) := by
      rcases k2m_survivor_cases m A hA with rfl | ⟨d, rfl⟩
      · -- `A = Finset.univ`:
        by_cases hk2 : k.1 < 2
        · obtain ⟨c, rfl⟩ : ∃ c : Fin 2, k = vC m c := ⟨⟨k.1, hk2⟩, by ext; rfl⟩
          have hA_c : ∑ b : Fin 2, ∑ i : Fin m, k2mA_yDim m hm b i Finset.univ hA (vC m c) = m := by
            have h1 : ∀ (b : Fin 2) (i : Fin m), k2mA_yDim m hm b i Finset.univ hA (vC m c) = if c = b then 1 else 0 := by
              intro b i; simp [k2mA_yDim, vC_ne_vL m c i, (vC_inj m).eq_iff]
            simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]
            fin_cases c <;> simp [Fin.sum_univ_two]
          have hB_c : ∑ b : Fin 2, ∑ i : Fin m, k2mB_yDim m hm b i Finset.univ hA (vC m c) = 2 * m := by
            have h1 : ∀ (b : Fin 2) (i : Fin m), k2mB_yDim m hm b i Finset.univ hA (vC m c) = 1 := by
              intro b i; simp only [k2mB_yDim, ↓reduceIte]
              have hcb : c = b ∨ c = oppC b := by fin_cases c <;> fin_cases b <;> decide
              rcases hcb with rfl | rfl <;> simp
            simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
          rw [hA_c, hB_c]; nlinarith
        · obtain ⟨r, rfl⟩ : ∃ r : Fin m, k = vL m r := ⟨⟨k.1 - 2, by omega⟩, by ext; dsimp [vL]; omega⟩
          have hA_r : ∑ b : Fin 2, ∑ i : Fin m, k2mA_yDim m hm b i Finset.univ hA (vL m r) = 2 := by
            have h1 : ∀ (b : Fin 2) (i : Fin m), k2mA_yDim m hm b i Finset.univ hA (vL m r) = if i = r then 1 else 0 := by
              intro b i; simp [k2mA_yDim, (vC_ne_vL m b r).symm, (vL_inj m).eq_iff, eq_comm]
            simp_rw [h1, Finset.sum_ite_eq']; simp [Fin.sum_univ_two]
          have hB_r : ∑ b : Fin 2, ∑ i : Fin m, k2mB_yDim m hm b i Finset.univ hA (vL m r) ≤ 4 := by
            have h1 : ∀ (b : Fin 2) (i : Fin m), k2mB_yDim m hm b i Finset.univ hA (vL m r) ≤
                (if i = r then 1 else 0) + (if nextL m hm i = r then 1 else 0) := by
              intro b i; simp only [k2mB_yDim, ↓reduceIte, (vC_ne_vL m b r).symm, (vC_ne_vL m (oppC b) r).symm,
                false_or, (vL_inj m).eq_iff, eq_comm]
              split_ifs <;> omega
            calc _ ≤ ∑ _b : Fin 2, ∑ i : Fin m, ((if i = r then 1 else 0) + (if nextL m hm i = r then 1 else 0)) :=
                  Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => h1 b i
              _ = 4 := by simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', hsum_next r]; simp [Fin.sum_univ_two]
          rw [hA_r]; nlinarith
      · -- `A = Finset.univ.erase d`:
        have hcard_er : (Finset.univ.erase d : Finset (Fin (m + 2))).card = m + 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
        have hne_univ : (Finset.univ.erase d : Finset (Fin (m + 2))) ≠ Finset.univ := fun h => by
          have := congrArg Finset.card h; rw [hcard_er, Finset.card_univ, Fintype.card_fin] at this; omega
        have hkd : k ≠ d := (Finset.mem_erase.mp hk).1
        by_cases hd2 : d.1 < 2
        · -- Center dropout `d = vC m c0`:
          obtain ⟨c0, rfl⟩ : ∃ c0 : Fin 2, d = vC m c0 := ⟨⟨d.1, hd2⟩, by ext; rfl⟩
          by_cases hk2 : k.1 < 2
          · -- Surviving center `k = vC m (oppC c0)`:
            have hkc : k = vC m (oppC c0) := by
              have hne : (⟨k.1, hk2⟩ : Fin 2) ≠ c0 := fun h => hkd (Fin.ext (by simpa [vC] using congrArg Fin.val h))
              have heq : (⟨k.1, hk2⟩ : Fin 2) = oppC c0 := by
                rcases fin2_eq_or_oppC c0 ⟨k.1, hk2⟩ with h | h
                · exact absurd h hne
                · exact h
              exact Fin.ext (by simpa [vC] using congrArg Fin.val heq)
            clear hk2; subst hkc
            have hA_c : ∑ b : Fin 2, ∑ i : Fin m, k2mA_yDim m hm b i (Finset.univ.erase (vC m c0)) hA (vC m (oppC c0)) = m := by
              have h1 : ∀ (b : Fin 2) (i : Fin m), k2mA_yDim m hm b i (Finset.univ.erase (vC m c0)) hA (vC m (oppC c0)) =
                  if b = c0 then 1 else 0 := by
                intro b i; dsimp only [k2mA_yDim]; rw [if_neg hne_univ]
                by_cases hbc : b = c0
                · subst hbc
                  have hne1 : Finset.univ.erase (vC m b) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne (fun h => oppC_ne b (vC_inj m h.symm))
                  rw [if_neg hne1, if_pos rfl, if_pos (fun h => oppC_ne b (vC_inj m h)), if_pos rfl]
                · have hbo : oppC b = c0 := by fin_cases b <;> fin_cases c0 <;> simp [oppC] at hbc ⊢
                  rw [hbo, if_pos rfl, if_neg (vC_ne_vL m (oppC c0) i), if_neg hbc]
              simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]
              fin_cases c0 <;> simp [Fin.sum_univ_two]
            have hB_c : ∑ b : Fin 2, ∑ i : Fin m, k2mB_yDim m hm b i (Finset.univ.erase (vC m c0)) hA (vC m (oppC c0)) = 2 * m := by
              have h1 : ∀ (b : Fin 2) (i : Fin m), k2mB_yDim m hm b i (Finset.univ.erase (vC m c0)) hA (vC m (oppC c0)) = 1 := by
                intro b i; dsimp only [k2mB_yDim]; rw [if_neg hne_univ]
                by_cases hbc : b = c0
                · subst hbc
                  have hne1 : Finset.univ.erase (vC m b) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne (fun h => oppC_ne b (vC_inj m h.symm))
                  rw [if_neg hne1, if_pos rfl]; simp
                · have hbo : oppC b = c0 := by fin_cases b <;> fin_cases c0 <;> simp [oppC] at hbc ⊢
                  have hcb : b = oppC c0 := by rw [← hbo, oppC_oppC]
                  rw [hbo, if_pos rfl, ← hcb]; simp
              simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
            rw [hA_c, hB_c]; nlinarith
          · -- Surviving leaf `k = vL m r`:
            obtain ⟨r, rfl⟩ : ∃ r : Fin m, k = vL m r := ⟨⟨k.1 - 2, by omega⟩, by ext; dsimp [vL]; omega⟩
            have hA_r : ∑ b : Fin 2, ∑ i : Fin m, k2mA_yDim m hm b i (Finset.univ.erase (vC m c0)) hA (vL m r) = m + 1 := by
              have h1 : ∀ (b : Fin 2) (i : Fin m), k2mA_yDim m hm b i (Finset.univ.erase (vC m c0)) hA (vL m r) =
                  if b = c0 then 1 else if i = r then 1 else 0 := by
                intro b i; dsimp only [k2mA_yDim]; rw [if_neg hne_univ]
                by_cases hbc : b = c0
                · subst hbc
                  have hne1 : Finset.univ.erase (vC m b) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne (fun h => oppC_ne b (vC_inj m h.symm))
                  rw [if_neg hne1, if_pos rfl, if_pos (vC_ne_vL m b r).symm, if_pos rfl]
                · have hbo : oppC b = c0 := by fin_cases b <;> fin_cases c0 <;> simp [oppC] at hbc ⊢
                  rw [hbo, if_pos rfl, if_neg hbc]; simp [(vL_inj m).eq_iff, eq_comm]
              simp_rw [h1]; fin_cases c0 <;> simp [Fin.sum_univ_two, Finset.sum_ite_eq', add_comm]
            have hB_r : ∑ b : Fin 2, ∑ i : Fin m, k2mB_yDim m hm b i (Finset.univ.erase (vC m c0)) hA (vL m r) = m := by
              have h1 : ∀ (b : Fin 2) (i : Fin m), k2mB_yDim m hm b i (Finset.univ.erase (vC m c0)) hA (vL m r) =
                  if b = c0 then (if i = r then 1 else 0) else (if i = r then 0 else 1) := by
                intro b i; dsimp only [k2mB_yDim]; rw [if_neg hne_univ]
                by_cases hbc : b = c0
                · subst hbc
                  have hne1 : Finset.univ.erase (vC m b) ≠ Finset.univ.erase (vC m (oppC b)) := univ_erase_ne (fun h => oppC_ne b (vC_inj m h.symm))
                  rw [if_neg hne1, if_pos rfl, if_pos rfl]
                  simp [(vC_ne_vL m (oppC b) r).symm, (vL_inj m).eq_iff, eq_comm]
                · have hbo : oppC b = c0 := by fin_cases b <;> fin_cases c0 <;> simp [oppC] at hbc ⊢
                  rw [hbo, if_pos rfl, if_neg hbc]
                  have hge2 : 2 ≤ (vL m r).1 := by dsimp [vL]; omega
                  simp [(vC_ne_vL m b r).symm, hge2, (vL_inj m).eq_iff, eq_comm]
              simp_rw [h1]
              have hsum_ne : ∑ i : Fin m, (if i = r then (0 : ℕ) else 1) = m - 1 := by
                rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), if_pos rfl, add_zero]
                rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_erase.mp hi).1),
                    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
              fin_cases c0 <;> simp [Fin.sum_univ_two, Finset.sum_ite_eq', hsum_ne] <;> omega
            rw [hA_r, hB_r]; nlinarith
        · -- Leaf dropout `d = vL m r0`:
          obtain ⟨r0, rfl⟩ : ∃ r0 : Fin m, d = vL m r0 := ⟨⟨d.1 - 2, by omega⟩, by ext; dsimp [vL]; omega⟩
          have hne_c : ∀ c : Fin 2, Finset.univ.erase (vL m r0) ≠ Finset.univ.erase (vC m c) := fun c =>
            univ_erase_ne (vC_ne_vL m c r0).symm
          by_cases hk2 : k.1 < 2
          · -- Surviving center `k = vC m c`:
            obtain ⟨c, rfl⟩ : ∃ c : Fin 2, k = vC m c := ⟨⟨k.1, hk2⟩, by ext; rfl⟩
            have hA_c : ∑ b : Fin 2, ∑ i : Fin m, k2mA_yDim m hm b i (Finset.univ.erase (vL m r0)) hA (vC m c) = m + 1 := by
              have h1 : ∀ (b : Fin 2) (i : Fin m), k2mA_yDim m hm b i (Finset.univ.erase (vL m r0)) hA (vC m c) =
                  if i = r0 then 1 else if b = c then 1 else 0 := by
                intro b i; dsimp only [k2mA_yDim]; rw [if_neg hne_univ, if_neg (hne_c (oppC b)), if_neg (hne_c b)]
                by_cases hir : i = r0
                · subst hir; rw [if_pos rfl, if_pos rfl]
                  have hcb : c = b ∨ c = oppC b := by fin_cases c <;> fin_cases b <;> decide
                  rcases hcb with rfl | rfl <;> simp
                · have hne_l : Finset.univ.erase (vL m r0) ≠ Finset.univ.erase (vL m i) :=
                    univ_erase_ne (fun h => hir (vL_inj m h).symm)
                  rw [if_neg hne_l, if_neg hir]; simp [(vC_inj m).eq_iff, eq_comm]
              simp_rw [h1]
              have hsum_ne : ∑ i : Fin m, (if i = r0 then (1 : ℕ) else 0) = 1 := by simp [Finset.sum_ite_eq']
              fin_cases c <;> simp [Fin.sum_univ_two, hsum_ne] <;> omega
            have hB_c : ∑ b : Fin 2, ∑ i : Fin m, k2mB_yDim m hm b i (Finset.univ.erase (vL m r0)) hA (vC m c) = m := by
              have h1 : ∀ (b : Fin 2) (i : Fin m), k2mB_yDim m hm b i (Finset.univ.erase (vL m r0)) hA (vC m c) =
                  if i = r0 then (if b = c then 1 else 0) else (if b = oppC c then 1 else 0) := by
                intro b i; dsimp only [k2mB_yDim]; rw [if_neg hne_univ, if_neg (hne_c (oppC b)), if_neg (hne_c b)]
                by_cases hir : i = r0
                · subst hir; rw [if_pos rfl, if_pos rfl]
                  have hlt2 : ¬ 2 ≤ (vC m c).1 := by dsimp [vC]; omega
                  simp [hlt2, (vC_inj m).eq_iff, eq_comm]
                · have hne_l : Finset.univ.erase (vL m r0) ≠ Finset.univ.erase (vL m i) :=
                    univ_erase_ne (fun h => hir (vL_inj m h).symm)
                  rw [if_neg hne_l, if_neg hir]
                  have hbo : (vC m c = vC m (oppC b)) ↔ b = oppC c := by
                    rw [(vC_inj m).eq_iff]; fin_cases b <;> fin_cases c <;> decide
                  simp [vC_ne_vL m c i, hbo]
              simp_rw [h1]
              have hsum_ne : ∑ i : Fin m, (if i = r0 then (0 : ℕ) else 1) = m - 1 := by
                rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r0), if_pos rfl, add_zero]
                rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_erase.mp hi).1),
                    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
              fin_cases c <;> simp [Fin.sum_univ_two, oppC, Finset.sum_ite_eq', hsum_ne] <;> omega
            rw [hA_c, hB_c]; nlinarith
          · -- Surviving leaf `k = vL m r` (`r ≠ r0`):
            obtain ⟨r, rfl⟩ : ∃ r : Fin m, k = vL m r := ⟨⟨k.1 - 2, by omega⟩, by ext; dsimp [vL]; omega⟩
            have hrr0 : r ≠ r0 := fun h => hkd (congrArg (vL m) h)
            have hA_r : ∑ b : Fin 2, ∑ i : Fin m, k2mA_yDim m hm b i (Finset.univ.erase (vL m r0)) hA (vL m r) ≤ 2 := by
              have h1 : ∀ (b : Fin 2) (i : Fin m), k2mA_yDim m hm b i (Finset.univ.erase (vL m r0)) hA (vL m r) ≤
                  if i = r0 then 1 else 0 := by
                intro b i; dsimp only [k2mA_yDim]; rw [if_neg hne_univ, if_neg (hne_c (oppC b)), if_neg (hne_c b)]
                by_cases hir : i = r0
                · subst hir; rw [if_pos rfl, if_pos rfl]; split_ifs <;> omega
                · have hne_l : Finset.univ.erase (vL m r0) ≠ Finset.univ.erase (vL m i) :=
                    univ_erase_ne (fun h => hir (vL_inj m h).symm)
                  rw [if_neg hne_l, if_neg hir, if_neg (vC_ne_vL m b r).symm]
              calc _ ≤ ∑ _b : Fin 2, ∑ i : Fin m, (if i = r0 then 1 else 0) :=
                    Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => h1 b i
                _ = 2 := by simp [Finset.sum_ite_eq', Fin.sum_univ_two]
            have hB_r : ∑ b : Fin 2, ∑ i : Fin m, k2mB_yDim m hm b i (Finset.univ.erase (vL m r0)) hA (vL m r) = 4 := by
              have h1 : ∀ (b : Fin 2) (i : Fin m), k2mB_yDim m hm b i (Finset.univ.erase (vL m r0)) hA (vL m r) =
                  if i = r0 ∨ i = r then 1 else 0 := by
                intro b i; dsimp only [k2mB_yDim]; rw [if_neg hne_univ, if_neg (hne_c (oppC b)), if_neg (hne_c b)]
                by_cases hir : i = r0
                · subst hir; rw [if_pos rfl, if_pos (Or.inr ⟨by dsimp [vL]; omega, fun h => hrr0 (vL_inj m h)⟩)]
                  simp
                · have hne_l : Finset.univ.erase (vL m r0) ≠ Finset.univ.erase (vL m i) :=
                    univ_erase_ne (fun h => hir (vL_inj m h).symm)
                  rw [if_neg hne_l]; simp [hir, (vC_ne_vL m (oppC b) r).symm, (vL_inj m).eq_iff, eq_comm]
              simp_rw [h1]
              have hsum2 : ∑ i : Fin m, (if i = r0 ∨ i = r then (1 : ℕ) else 0) = 2 := by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                have hf : (Finset.univ.filter fun i : Fin m => i = r0 ∨ i = r) = ({r0, r} : Finset (Fin m)) := by
                  ext x; simp [Finset.mem_insert, Finset.mem_singleton]
                rw [hf, Finset.card_pair hrr0.symm]
              simp [hsum2, Fin.sum_univ_two]
            rw [hB_r]; nlinarith
    linarith
  refine ⟨fun e => (S.keyDim e : ℝ) / (S.L : ℝ), S.achievesRates_of_valid hval ?_ ?_ (fun _ => le_rfl)⟩
  · intro k
    have hx : S.xDim k = 2 * m * (m + 1) := by
      dsimp only [S, k2mCombinedScheme, LinearSecAgg.directSum]
      have h1 : ∀ p : (Fin m ⊕ Unit) × (Fin 2 × Fin m),
          (match p.1 with | Sum.inl _ => k2mLayerA F m hm p.2.1 p.2.2 | Sum.inr _ => k2mLayerB F m hm p.2.1 p.2.2).xDim k = 1 :=
        fun p => by rcases p with ⟨_ | _, _, _⟩ <;> rfl
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_unit, smul_eq_mul, mul_one]; ring
    rw [hx, hL, div_self (by positivity)]
  · intro A hA k hk
    have hy : (S.yDim A hA k : ℝ) ≤ ((m * (m + 2) : ℕ) : ℝ) := by exact_mod_cast hyDim_le A hA k hk
    rw [hL]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    calc (S.yDim A hA k : ℝ) / ((2 * m * (m + 1) : ℕ) : ℝ)
        ≤ ((m * (m + 2) : ℕ) : ℝ) / ((2 * m * (m + 1) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hy (by positivity)
      _ = ((m + 2 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]

/-- **Theorem 8 (`thm:k2m-asymptotic`):**
    For every `m ≥ 2` on `K_{2, m}` at `(K, U, T) = (m + 2, m + 1, 0)`:
    1. Every `(1, R2) ∈ CommCapacityRegion (K_{2,m}) (m + 1) 0` satisfies `m / (2m - 1) ≤ R2`.
    2. Over every finite field `F`, `k2mCombinedScheme F m hm` at `L = 2 m (m + 1)` achieves
       `(1, (m + 2) / (2 * (m + 1)))`, so `(1, (m + 2) / (2 * (m + 1))) ∈ CommCapacityRegion`.
    3. Consequently, `R_2^*(K_{2,m}, m + 1, 0)|_{R_1 = 1} := sInf {R2 | (1, R2) ∈ CommCapacityRegion}`
       satisfies `m / (2m - 1) ≤ R_2^*(m) ≤ (m + 2) / (2 * (m + 1))` for all `m ≥ 2` and
       converges to `1 / 2` as `m → ∞`. -/
theorem thm_k2m_asymptotic :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      (∀ R2 : ℝ, ((1 : ℝ), R2) ∈ CommCapacityRegion (Hypergraph.completeBipartiteTwo m hm) (m + 1) 0 →
        (m : ℝ) / ((2 * m - 1 : ℕ) : ℝ) ≤ R2) ∧
      ((1 : ℝ), ((m + 2 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) ∈
        CommCapacityRegion (Hypergraph.completeBipartiteTwo m hm) (m + 1) 0) ∧
    Filter.Tendsto
      (fun m : ℕ => if hm : 2 ≤ m then
        sInf {R2 : ℝ | ((1 : ℝ), R2) ∈ CommCapacityRegion (Hypergraph.completeBipartiteTwo m hm) (m + 1) 0}
        else 1 / 2)
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hbounds : ∀ (m : ℕ) (hm : 2 ≤ m),
      (∀ R2 : ℝ, ((1 : ℝ), R2) ∈ CommCapacityRegion (Hypergraph.completeBipartiteTwo m hm) (m + 1) 0 →
        (m : ℝ) / ((2 * m - 1 : ℕ) : ℝ) ≤ R2) ∧
      ((1 : ℝ), ((m + 2 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) ∈
        CommCapacityRegion (Hypergraph.completeBipartiteTwo m hm) (m + 1) 0 := by
    intro m hm
    constructor
    · intro R2 hmem
      have hsub : CommCapacityRegion (Hypergraph.completeBipartiteTwo m hm) (m + 1) 0 ⊆
          {p : ℝ × ℝ | ((2 * m - 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * p.1 + ((2 * m - 1 : ℕ) : ℝ) * p.2} := by
        refine closure_minimal ?_ (isClosed_le continuous_const
          ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))
        rintro ⟨r1, r2⟩ ⟨sch, Re, hach⟩
        exact thm_separator_k2m_converse m hm sch hach.1 hach
      have h1 : ((2 * m - 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * 1 + ((2 * m - 1 : ℕ) : ℝ) * R2 := hsub hmem
      have h2m1_pos : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m - 1)
      have hcast : ((2 * m - 1 : ℕ) : ℝ) - ((m - 1 : ℕ) : ℝ) = (m : ℝ) := by
        have : (2 * m - 1) - (m - 1) = m := by omega
        have hle : m - 1 ≤ 2 * m - 1 := by omega
        rw [← Nat.cast_sub hle, this]
      rw [div_le_iff₀ h2m1_pos]; linarith
    · obtain ⟨Re, hach⟩ := k2mCombinedScheme_achieves (ZMod 2) m hm
      exact subset_closure ⟨(k2mCombinedScheme (ZMod 2) m hm).toSecAggScheme, Re, hach⟩
  refine ⟨hbounds, ?_⟩
  -- Squeeze theorem: `m / (2m - 1) ≤ f m ≤ (m + 2) / (2 * (m + 1))` for all `m ≥ 2`, both → `1 / 2`!
  have hlo : Filter.Tendsto (fun m : ℕ => (m : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) Filter.atTop (nhds (1 / 2 : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N 2, fun m hm => ?_⟩
    have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
    have hmN : N ≤ m := le_trans (le_max_left _ _) hm
    have h2m1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
    have hpos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    rw [Real.dist_eq, h2m1]
    have hdiff : (m : ℝ) / (2 * (m : ℝ) - 1) - 1 / 2 = 1 / (2 * (2 * (m : ℝ) - 1)) := by
      have hne : 2 * (m : ℝ) - 1 ≠ 0 := ne_of_gt hpos
      rw [div_sub_div _ _ hne (by norm_num : (2 : ℝ) ≠ 0)]; ring
    rw [hdiff, abs_of_pos (by positivity)]
    have h1 : (1 / ε) < (m : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hmN)
    have h2 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    nlinarith
  have hhi : Filter.Tendsto (fun m : ℕ => ((m + 2 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) Filter.atTop (nhds (1 / 2 : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N 2, fun m hm => ?_⟩
    have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
    have hmN : N ≤ m := le_trans (le_max_left _ _) hm
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [Real.dist_eq]; push_cast
    have hdiff : ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1)) - 1 / 2 = 1 / (2 * ((m : ℝ) + 1)) := by
      field_simp [ne_of_gt hpos]; ring
    rw [hdiff, abs_of_pos (by positivity)]
    have h1 : (1 / ε) < (m : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hmN)
    have h2 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    rw [dif_pos hm]
    exact le_csInf ⟨_, (hbounds m hm).2⟩ (fun R2 hR2 => (hbounds m hm).1 R2 hR2)
  · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    rw [dif_pos hm]
    exact csInf_le ⟨(m : ℝ) / ((2 * m - 1 : ℕ) : ℝ), fun R2 hR2 => (hbounds m hm).1 R2 hR2⟩ (hbounds m hm).2

end Theorem8

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
