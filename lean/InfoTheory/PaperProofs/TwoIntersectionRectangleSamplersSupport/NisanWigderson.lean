import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.PublicCoin
import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.RankCleanup
import Mathlib.Data.Nat.Log

/-! Deterministic communication complexity and Proposition 3 (Appendix A:
self-contained Nisan--Wigderson hereditary monochromatic-rectangle reduction). -/

namespace InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers

open Finset
open scoped BigOperators Matrix

/-! ### Deterministic Communication Complexity -/

/-- The Boolean output of a deterministic protocol `p` on `(x, y)`. -/
def Protocol.output {X Y : Type*} {c : ℕ} (p : Protocol X Y c) (x : X) (y : Y) : Bool :=
  p.leaf (p.transcript x y)

/-- A deterministic protocol `p` computes a Boolean matrix `M`. -/
def Computes {X Y : Type*} {c : ℕ} (p : Protocol X Y c) (M : X → Y → Bool) : Prop :=
  ∀ x y, p.output x y = M x y

/-- Deterministic two-party communication complexity `D(M)`. -/
noncomputable def detCommCost {X Y : Type*} (M : X → Y → Bool) : ℕ :=
  sInf {c : ℕ | ∃ p : Protocol X Y c, Computes p M}

theorem detCommCost_le {X Y : Type*} {M : X → Y → Bool} {c : ℕ}
    (p : Protocol X Y c) (hp : Computes p M) : detCommCost M ≤ c :=
  Nat.sInf_le ⟨p, hp⟩

/-- Pad a protocol with `k` ignored bits to increase depth by `k`. -/
def Protocol.pad {X Y : Type*} {c : ℕ} (p : Protocol X Y c) : (k : ℕ) → Protocol X Y (c + k)
  | 0 => p
  | k + 1 => .alice (fun _ => false) (fun _ => p.pad k)

theorem Protocol.output_pad {X Y : Type*} {c : ℕ} (p : Protocol X Y c) (k : ℕ) (x : X) (y : Y) :
    (p.pad k).output x y = p.output x y := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [Protocol.pad, Protocol.output, Protocol.transcript, Protocol.leaf] using ih

/-- Transport a protocol along a depth equality. -/
def Protocol.castDepth {X Y : Type*} {c c' : ℕ} (h : c = c') (p : Protocol X Y c) :
    Protocol X Y c' :=
  h ▸ p

theorem Protocol.output_castDepth {X Y : Type*} {c c' : ℕ} (h : c = c')
    (p : Protocol X Y c) (x : X) (y : Y) :
    (p.castDepth h).output x y = p.output x y := by
  subst h; rfl

/-- Weaken depth from `c` to any `c' ≥ c`. -/
def Protocol.weaken {X Y : Type*} {c c' : ℕ} (h : c ≤ c') (p : Protocol X Y c) :
    Protocol X Y c' :=
  (p.pad (c' - c)).castDepth (Nat.add_sub_of_le h)

theorem Protocol.output_weaken {X Y : Type*} {c c' : ℕ} (h : c ≤ c')
    (p : Protocol X Y c) (x : X) (y : Y) :
    (p.weaken h).output x y = p.output x y := by
  rw [Protocol.weaken, Protocol.output_castDepth, Protocol.output_pad]

/-- Pull back a protocol along local maps `f : X' → X`, `g : Y' → Y`. -/
def Protocol.pullback {X Y X' Y' : Type*} {c : ℕ}
    (f : X' → X) (g : Y' → Y) : Protocol X Y c → Protocol X' Y' c
  | .done b => .done b
  | .alice bit next => .alice (fun x' => bit (f x')) (fun b => (next b).pullback f g)
  | .bob bit next => .bob (fun y' => bit (g y')) (fun b => (next b).pullback f g)

theorem Protocol.output_pullback {X Y X' Y' : Type*} {c : ℕ}
    (f : X' → X) (g : Y' → Y) (p : Protocol X Y c) (x' : X') (y' : Y') :
    (p.pullback f g).output x' y' = p.output (f x') (g y') := by
  induction p with
  | done b => rfl
  | alice bit next ih =>
    simpa [Protocol.pullback, Protocol.output, Protocol.transcript, Protocol.leaf] using ih (bit (f x'))
  | bob bit next ih =>
    simpa [Protocol.pullback, Protocol.output, Protocol.transcript, Protocol.leaf] using ih (bit (g y'))

/-- Negate the leaf output of a protocol. -/
def Protocol.neg {X Y : Type*} {c : ℕ} : Protocol X Y c → Protocol X Y c
  | .done b => .done (!b)
  | .alice bit next => .alice bit (fun b => (next b).neg)
  | .bob bit next => .bob bit (fun b => (next b).neg)

theorem Protocol.output_neg {X Y : Type*} {c : ℕ} (p : Protocol X Y c) (x : X) (y : Y) :
    p.neg.output x y = !(p.output x y) := by
  induction p with
  | done b => rfl
  | alice bit next ih =>
    simpa [Protocol.neg, Protocol.output, Protocol.transcript, Protocol.leaf] using ih (bit x)
  | bob bit next ih =>
    simpa [Protocol.neg, Protocol.output, Protocol.transcript, Protocol.leaf] using ih (bit y)

theorem detCommCost_neg {X Y : Type*} (M : X → Y → Bool) :
    detCommCost (fun x y => !(M x y)) = detCommCost M := by
  unfold detCommCost
  congr 1
  ext c
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.neg, fun x y => by rw [Protocol.output_neg, hp x y, Bool.not_not]⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.neg, fun x y => by rw [Protocol.output_neg, hp x y]⟩

/-- Alice sends a `k`-bit natural number `< 2^k`, then runs `cont` on the received value. -/
def Protocol.aliceSendBits {X Y : Type*} {c : ℕ} :
    (k : ℕ) → (X → ℕ) → (ℕ → Protocol X Y c) → Protocol X Y (k + c)
  | 0, _, cont => (cont 0).castDepth (by omega)
  | k + 1, f, cont =>
    (Protocol.alice (fun x => decide (f x % 2 = 1)) fun b =>
      Protocol.aliceSendBits k (fun x => f x / 2)
        (fun q => cont (2 * q + if b then 1 else 0))).castDepth (by omega)

theorem Protocol.output_aliceSendBits {X Y : Type*} {c : ℕ}
    (k : ℕ) (f : X → ℕ) (cont : ℕ → Protocol X Y c) (x : X) (y : Y) (hf : f x < 2 ^ k) :
    (Protocol.aliceSendBits k f cont).output x y = (cont (f x)).output x y := by
  induction k generalizing f cont with
  | zero =>
    have h0 : f x = 0 := by omega
    simp [Protocol.aliceSendBits, Protocol.output_castDepth, h0]
  | succ k ih =>
    simp only [Protocol.aliceSendBits, Protocol.output_castDepth]
    change (Protocol.aliceSendBits k (fun x' => f x' / 2)
      (fun q => cont (2 * q + if decide (f x % 2 = 1) then 1 else 0))).output x y = _
    have hdiv : f x / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    rw [ih _ _ hdiv]
    congr 2
    by_cases hmod : f x % 2 = 1 <;> simp [hmod] <;> omega

/-- Bob sends a `k`-bit natural number `< 2^k`, then runs `cont` on the received value. -/
def Protocol.bobSendBits {X Y : Type*} {c : ℕ} :
    (k : ℕ) → (Y → ℕ) → (ℕ → Protocol X Y c) → Protocol X Y (k + c)
  | 0, _, cont => (cont 0).castDepth (by omega)
  | k + 1, g, cont =>
    (Protocol.bob (fun y => decide (g y % 2 = 1)) fun b =>
      Protocol.bobSendBits k (fun y => g y / 2)
        (fun q => cont (2 * q + if b then 1 else 0))).castDepth (by omega)

theorem Protocol.output_bobSendBits {X Y : Type*} {c : ℕ}
    (k : ℕ) (g : Y → ℕ) (cont : ℕ → Protocol X Y c) (x : X) (y : Y) (hg : g y < 2 ^ k) :
    (Protocol.bobSendBits k g cont).output x y = (cont (g y)).output x y := by
  induction k generalizing g cont with
  | zero =>
    have h0 : g y = 0 := by omega
    simp [Protocol.bobSendBits, Protocol.output_castDepth, h0]
  | succ k ih =>
    simp only [Protocol.bobSendBits, Protocol.output_castDepth]
    change (Protocol.bobSendBits k (fun y' => g y' / 2)
      (fun q => cont (2 * q + if decide (g y % 2 = 1) then 1 else 0))).output x y = _
    have hdiv : g y / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    rw [ih _ _ hdiv]
    congr 2
    by_cases hmod : g y % 2 = 1 <;> simp [hmod] <;> omega

/-- Any Boolean matrix of real rank `0` has `D(M) = 0`. -/
theorem detCommCost_rank_zero {X Y : Type*} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (hr : (boolMatrix M).rank = 0) :
    detCommCost M = 0 := by
  classical
  have hzero : ∀ x y, M x y = false := by
    intro x y
    by_contra h
    have htrue : M x y = true := by cases hm : M x y <;> simp_all
    have hne : (boolMatrix M).mulVecLin (Pi.single y 1) ≠ 0 := by
      intro h0
      have := congrFun h0 x
      simp [boolMatrix, boolEntry, htrue, Matrix.mulVec, dotProduct, Pi.single_apply] at this
    have hpos : 0 < (boolMatrix M).rank := by
      unfold Matrix.rank
      exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨(boolMatrix M).mulVecLin (Pi.single y 1), LinearMap.mem_range_self _ _⟩,
          fun h0 => hne (congrArg Subtype.val h0)⟩
    omega
  exact Nat.eq_zero_of_le_zero (detCommCost_le (.done false) fun x y => by simp [Protocol.output, Protocol.leaf, hzero x y])

/-- Any Boolean matrix of real rank at most `1` has a 2-bit deterministic protocol. -/
theorem protocol_of_rank_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (hr : (boolMatrix M).rank ≤ 1) :
    ∃ p : Protocol X Y 2, Computes p M := by
  classical
  by_cases hall : ∀ x y, M x y = false
  · refine ⟨(Protocol.done false).pad 2, fun x y => ?_⟩
    rw [Protocol.output_pad]; simp [Protocol.output, Protocol.leaf, hall x y]
  · push Not at hall
    obtain ⟨x₀, y₀, hne⟩ := hall
    have htrue : M x₀ y₀ = true := by cases h : M x₀ y₀ <;> simp_all
    -- Since rank ≤ 1, every column is a scalar multiple of column y₀, hence M x y = (M x y₀ && M x₀ y)
    have hfact : ∀ x y, M x y = (M x y₀ && M x₀ y) := by
      intro x y
      let v₀ : X → ℝ := (boolMatrix M).mulVecLin (Pi.single y₀ 1)
      let v : X → ℝ := (boolMatrix M).mulVecLin (Pi.single y 1)
      have hv₀_val : ∀ x', v₀ x' = boolEntry (M x' y₀) := fun x' => by
        simp [v₀, boolMatrix, Matrix.mulVec, dotProduct]
      have hv_val : ∀ x', v x' = boolEntry (M x' y) := fun x' => by
        simp [v, boolMatrix, Matrix.mulVec, dotProduct]
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0
        have := congrFun h0 x₀
        rw [hv₀_val] at this
        simp [boolEntry, htrue] at this
      have hspan : Submodule.span ℝ {v₀} = LinearMap.range (boolMatrix M).mulVecLin := by
        apply Submodule.eq_of_le_of_finrank_le
        · rw [Submodule.span_singleton_le_iff_mem]
          exact LinearMap.mem_range_self _ _
        · rw [finrank_span_singleton hv₀_ne]
          exact hr
      have hv_mem : v ∈ Submodule.span ℝ {v₀} := by
        rw [hspan]; exact LinearMap.mem_range_self _ _
      rw [Submodule.mem_span_singleton] at hv_mem
      obtain ⟨c, hc⟩ := hv_mem
      have hx₀ : c * boolEntry (M x₀ y₀) = boolEntry (M x₀ y) := by
        have := congrFun hc x₀
        simp only [Pi.smul_apply, smul_eq_mul, hv₀_val, hv_val] at this
        exact this
      have hx : c * boolEntry (M x y₀) = boolEntry (M x y) := by
        have := congrFun hc x
        simp only [Pi.smul_apply, smul_eq_mul, hv₀_val, hv_val] at this
        exact this
      simp only [htrue, boolEntry, ↓reduceIte, mul_one] at hx₀
      rw [hx₀] at hx
      cases h1 : M x y₀ <;> cases h2 : M x₀ y <;> cases h3 : M x y <;>
        simp_all [boolEntry]
    refine ⟨.alice (fun x => M x y₀) fun a => .bob (fun y => M x₀ y) fun b => .done (a && b), ?_⟩
    intro x y
    simp [Protocol.output, Protocol.transcript, Protocol.leaf, hfact x y]

theorem detCommCost_rank_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (hr : (boolMatrix M).rank ≤ 1) :
    detCommCost M ≤ 2 := by
  obtain ⟨p, hp⟩ := protocol_of_rank_le_one M hr
  exact detCommCost_le p hp

/-! ### Submatrices and Rank-Splitting Inequality -/

/-- Submatrix of `M` restricted to `A × B`. -/
def subMatrix {X Y : Type*} (M : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    A → B → Bool :=
  fun x y => M x.1 y.1

lemma subMatrix_rank_le {X Y : Type*} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) {A₁ A₂ : Finset X} {B₁ B₂ : Finset Y}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    (boolMatrix (subMatrix M A₁ B₁)).rank ≤ (boolMatrix (subMatrix M A₂ B₂)).rank := by
  classical
  -- Express subMatrix M A₁ B₁ = P * subMatrix M A₂ B₂ * Q
  let P : Matrix A₁ A₂ ℝ := fun a₁ a₂ => if a₁.1 = a₂.1 then 1 else 0
  let Q : Matrix B₂ B₁ ℝ := fun b₂ b₁ => if b₂.1 = b₁.1 then 1 else 0
  have hEq : boolMatrix (subMatrix M A₁ B₁) = P * boolMatrix (subMatrix M A₂ B₂) * Q := by
    ext a₁ b₁
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [P, Q, boolMatrix, subMatrix]
    have ha : (⟨a₁.1, hA a₁.2⟩ : A₂) ∈ (Finset.univ : Finset A₂) := Finset.mem_univ _
    have hb : (⟨b₁.1, hB b₁.2⟩ : B₂) ∈ (Finset.univ : Finset B₂) := Finset.mem_univ _
    rw [Finset.sum_eq_single (⟨b₁.1, hB b₁.2⟩ : B₂)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (⟨a₁.1, hA a₁.2⟩ : A₂)]
      · simp
      · intro a₂ _ hne
        have : a₁.1 ≠ a₂.1 := fun h => hne (Subtype.ext h.symm)
        simp [this]
      · intro h; exact absurd ha h
    · intro b₂ _ hne
      have : b₂.1 ≠ b₁.1 := fun h => hne (Subtype.ext h)
      simp [this]
    · intro h; exact absurd hb h
  rw [hEq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Rank-splitting inequality (Eq. `rank-split` in `main.tex`):
for any monochromatic rectangle `A × B ⊆ X' × Y'`,
`rank(M|_{A × Y'}) + rank(M|_{X' × B}) ≤ rank(M|_{X' × Y'}) + 1`. -/
theorem rank_split_of_monochromatic {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) {X' A : Finset X} {Y' B : Finset Y}
    (hA : A ⊆ X') (hB : B ⊆ Y') (hmono : IsMonochromatic M A B) :
    (boolMatrix (subMatrix M A Y')).rank + (boolMatrix (subMatrix M X' B)).rank ≤
      (boolMatrix (subMatrix M X' Y')).rank + 1 := by
  classical
  let N : Matrix X' Y' ℝ := boolMatrix (subMatrix M X' Y')
  let V : Submodule ℝ (Y' → ℝ) := LinearMap.range Nᵀ.mulVecLin
  have hV_dim : Module.finrank ℝ V = N.rank := by
    change Nᵀ.rank = N.rank
    exact Matrix.rank_transpose N
  -- Row space of M|_{A × Y'} inside Y' → ℝ
  let NA : Matrix A Y' ℝ := boolMatrix (subMatrix M A Y')
  let RA : Submodule ℝ (Y' → ℝ) := LinearMap.range NAᵀ.mulVecLin
  have hRA_dim : Module.finrank ℝ RA = NA.rank := by
    change NAᵀ.rank = NA.rank
    exact Matrix.rank_transpose NA
  have hRA_le_V : RA ≤ V := by
    rintro v ⟨u, rfl⟩
    refine ⟨fun x => if hx : x.1 ∈ A then u ⟨x.1, hx⟩ else 0, ?_⟩
    ext y
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      NA, N, boolMatrix, subMatrix]
    have hsum : ∑ x : X', boolEntry (M x.1 y.1) * (if hx : x.1 ∈ A then u ⟨x.1, hx⟩ else 0) =
        ∑ a : A, boolEntry (M a.1 y.1) * u a := by
      rw [← Finset.sum_filter_of_ne (p := fun x : X' => x.1 ∈ A)]
      · refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h; exact Subtype.ext (congrArg (Subtype.val : A → X) h)
        · intro a _; exact ⟨⟨a.1, hA a.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩
        · intro x hx
          have hxA : x.1 ∈ A := (Finset.mem_filter.mp hx).2
          simp [hxA]
      · intro x _ hne
        by_contra hnot
        simp [hnot] at hne
    exact hsum
  -- Coordinate projection πB : (Y' → ℝ) →ₗ[ℝ] (B → ℝ)
  let πB : (Y' → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun v b => v ⟨b.1, hB b.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Rank-nullity on πB|_RA and πB|_V
  have hrn_RA := LinearMap.finrank_range_add_finrank_ker (πB.domRestrict RA)
  have hrn_V := LinearMap.finrank_range_add_finrank_ker (πB.domRestrict V)
  -- dim(range (πB|_RA)) ≤ 1 since M|_{A × B} is monochromatic
  have hrange_RA : Module.finrank ℝ (LinearMap.range (πB.domRestrict RA)) ≤ 1 := by
    obtain ⟨c, hc⟩ := hmono
    let onesB : B → ℝ := fun _ => 1
    have hle_span : LinearMap.range (πB.domRestrict RA) ≤ Submodule.span ℝ {onesB} := by
      rintro w ⟨⟨v, hv⟩, rfl⟩
      obtain ⟨u, rfl⟩ := hv
      rw [Submodule.mem_span_singleton]
      refine ⟨(∑ a : A, u a) * boolEntry c, ?_⟩
      ext b
      simp only [LinearMap.domRestrict_apply, πB, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        NA, boolMatrix, subMatrix, Pi.smul_apply, smul_eq_mul, onesB, mul_one]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [hc a.1 a.2 b.1 b.2]
      ring
    have hspan_le1 : Module.finrank ℝ (Submodule.span ℝ {onesB}) ≤ 1 := by
      by_cases h0 : onesB = 0
      · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton h0]
    exact (Submodule.finrank_mono hle_span).trans hspan_le1
  -- dim(range (πB|_V)) = rank(M|_{X' × B})
  have hrange_V : Module.finrank ℝ (LinearMap.range (πB.domRestrict V)) =
      (boolMatrix (subMatrix M X' B)).rank := by
    let NB : Matrix X' B ℝ := boolMatrix (subMatrix M X' B)
    have hEq : LinearMap.range (πB.domRestrict V) = LinearMap.range NBᵀ.mulVecLin := by
      ext w
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
      constructor
      · rintro ⟨v, ⟨u, rfl⟩, rfl⟩
        exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨Nᵀ.mulVecLin u, ⟨u, rfl⟩, rfl⟩
    rw [hEq]
    change NBᵀ.rank = NB.rank
    exact Matrix.rank_transpose NB
  -- ker (πB|_RA) embeds injectively into ker (πB|_V)
  have hker_le : Module.finrank ℝ (LinearMap.ker (πB.domRestrict RA)) ≤
      Module.finrank ℝ (LinearMap.ker (πB.domRestrict V)) := by
    let incl : LinearMap.ker (πB.domRestrict RA) →ₗ[ℝ] LinearMap.ker (πB.domRestrict V) :=
      { toFun := fun x => ⟨⟨x.1.1, hRA_le_V x.1.2⟩, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := by
      intro x₁ x₂ h
      exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) h))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  rw [hRA_dim] at hrn_RA
  rw [hV_dim, hrange_V] at hrn_V
  change NA.rank + (boolMatrix (subMatrix M X' B)).rank ≤ N.rank + 1
  omega

/-! ### Deduplication and Cardinality Bound `≤ 2^r` -/

private lemma card_le_two_pow_rank_of_distinct_rows {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool)
    (hdist : ∀ x₁ x₂ : X, (∀ y : Y, M x₁ y = M x₂ y) → x₁ = x₂) :
    Fintype.card X ≤ 2 ^ (boolMatrix M).rank := by
  classical
  let A := boolMatrix M
  let colSet : Set (X → ℝ) := Set.range (fun y : Y => fun x : X => A x y)
  let W : Submodule ℝ (X → ℝ) := Submodule.span ℝ colSet
  have hW_le : W ≤ LinearMap.range A.mulVecLin := by
    rw [Submodule.span_le]
    rintro v ⟨y, rfl⟩
    refine ⟨Pi.single y (1 : ℝ), ?_⟩
    ext x
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hW_dim : Module.finrank ℝ W ≤ A.rank := Submodule.finrank_mono hW_le
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent ℝ colSet
  have hs_fin : s.Finite := Set.Finite.subset (Set.finite_range _) hs_sub
  let sFin : Finset (X → ℝ) := hs_fin.toFinset
  have hs_card : sFin.card ≤ A.rank := by
    let f : sFin → W := fun v => ⟨v.1, Submodule.subset_span (hs_sub (hs_fin.mem_toFinset.mp v.2))⟩
    have hf_indep : LinearIndependent ℝ f := by
      have hli : LinearIndependent ℝ (fun v : sFin => (v.1 : X → ℝ)) := by
        let g : sFin → s := fun v => ⟨v.1, hs_fin.mem_toFinset.mp v.2⟩
        have hg : Function.Injective g := fun a b h => Subtype.ext (congrArg (Subtype.val : s → X → ℝ) h)
        exact hs_indep.comp g hg
      exact LinearIndependent.of_comp W.subtype hli
    have hle := hf_indep.fintype_card_le_finrank
    simp only [Fintype.card_coe] at hle
    exact hle.trans hW_dim
  -- Lift each basis column in sFin to an index in Y
  by_cases hY : Nonempty Y
  · have hchoose : ∀ v ∈ sFin, ∃ y : Y, (fun x => A x y) = v := fun v hv =>
      hs_sub (hs_fin.mem_toFinset.mp hv)
    let pick (v : X → ℝ) : Y := if hv : v ∈ sFin then (hchoose v hv).choose else Classical.arbitrary Y
    let Ccols : Finset Y := sFin.image pick
    have hCcols_card : Ccols.card ≤ A.rank := Finset.card_image_le.trans hs_card
    have hs_sub_C : s ⊆ (fun y : Y => fun x : X => A x y) '' (Ccols : Set Y) := by
      intro v hv
      have hv' : v ∈ sFin := hs_fin.mem_toFinset.mpr hv
      refine ⟨pick v, Finset.mem_image_of_mem pick hv', ?_⟩
      simp only [pick, hv', ↓reduceDIte]
      exact (hchoose v hv').choose_spec
    -- Restriction of row x to Ccols is injective
    have hinj : Function.Injective (fun (x : X) (y : Ccols) => M x y.1) := by
      intro x₁ x₂ heq
      apply hdist
      intro y
      have hcol_mem : (fun x => A x y) ∈ Submodule.span ℝ ((fun y' : Y => fun x : X => A x y') '' (Ccols : Set Y)) := by
        have h1 : (fun x => A x y) ∈ W := Submodule.subset_span ⟨y, rfl⟩
        rw [show W = Submodule.span ℝ s from hs_span.symm] at h1
        exact Submodule.span_mono hs_sub_C h1
      let diffEval : (X → ℝ) →ₗ[ℝ] ℝ :=
        LinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x₁ -
        LinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x₂
      have hvan : ∀ v ∈ Submodule.span ℝ ((fun y' : Y => fun x : X => A x y') '' (Ccols : Set Y)),
          diffEval v = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ (map_zero diffEval)
          (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
          (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hv
        rintro _ ⟨y', hy', rfl⟩
        have hxy' : M x₁ y' = M x₂ y' := congrFun heq ⟨y', hy'⟩
        simp [diffEval, A, boolMatrix, hxy']
      have h0 : A x₁ y - A x₂ y = 0 := hvan (fun x => A x y) hcol_mem
      have hEq : boolEntry (M x₁ y) = boolEntry (M x₂ y) := by
        dsimp only [A, boolMatrix] at h0; linarith
      cases h1 : M x₁ y <;> cases h2 : M x₂ y <;> simp_all [boolEntry]
    have hcard_le : Fintype.card X ≤ Fintype.card (Ccols → Bool) :=
      Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hcard_le
    exact hcard_le.trans (Nat.pow_le_pow_right (by norm_num) hCcols_card)
  · -- Y is empty, so all rows are equal, hence |X| ≤ 1 ≤ 2^rank
    have hsub : Subsingleton X := ⟨fun x₁ x₂ => hdist x₁ x₂ (fun y => absurd ⟨y⟩ hY)⟩
    have hle1 : Fintype.card X ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    exact hle1.trans (Nat.one_le_pow _ _ (by norm_num))

/-! ### Hereditary Peeling and One-Round Protocol -/

/-- The hereditary `γ`-dense monochromatic rectangle property on `M`. -/
def HasHereditaryMonoRect {X Y : Type*} (M : X → Y → Bool) (γ : ℝ) : Prop :=
  ∀ (X' : Finset X) (Y' : Finset Y), X'.Nonempty → Y'.Nonempty →
    ∃ (A : Finset X) (B : Finset Y), A ⊆ X' ∧ B ⊆ Y' ∧ A.Nonempty ∧ B.Nonempty ∧
      IsMonochromatic M A B ∧ γ * (X'.card : ℝ) * (Y'.card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ)

/-- One step of the Nisan--Wigderson greedy peeling decomposition. -/
private structure PeelStep (X Y : Type*) where
  isRow : Bool
  A : Finset X
  B : Finset Y
  Xprev : Finset X
  Yprev : Finset Y

/-- Existence of a greedy peeling decomposition terminating in `T ≤ ⌊2r ln 2 / γ⌋ + 1` steps. -/
private lemma greedy_peeling_exists {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hhered : HasHereditaryMonoRect M γ)
    (X' : Finset X) (Y' : Finset Y) (r' : ℕ)
    (hr' : (boolMatrix (subMatrix M X' Y')).rank ≤ r') :
    ∃ (L : List (PeelStep X Y)),
      ((L.length : ℝ) ≤ 1 ∨ (1 - γ) ^ (L.length - 1) * ((X'.card : ℝ) * (Y'.card : ℝ)) ≥ 1) ∧
      (∀ (x : X) (y : Y), x ∈ X' → y ∈ Y' →
        ∃ t : Fin L.length,
          let st := L[t]
          (st.isRow = true ∧ x ∈ st.A ∧ y ∈ st.Yprev) ∨
          (st.isRow = false ∧ x ∈ st.Xprev ∧ y ∈ st.B)) ∧
      (∀ t : Fin L.length,
        let st := L[t]
        (st.isRow = true → st.A ⊆ X' ∧ st.Yprev ⊆ Y' ∧
          (boolMatrix (subMatrix M st.A st.Yprev)).rank ≤ (r' + 1) / 2) ∧
        (st.isRow = false → st.Xprev ⊆ X' ∧ st.B ⊆ Y' ∧
          (boolMatrix (subMatrix M st.Xprev st.B)).rank ≤ (r' + 1) / 2)) ∧
      -- Disjointness: Alice's row sets are pairwise disjoint, Bob's col sets are pairwise disjoint,
      -- and if x is in row step t₁ and y is in col step t₂, then earlier step contains (x, y).
      (∀ (t₁ t₂ : Fin L.length), t₁ ≠ t₂ →
        (L[t₁].isRow = true → L[t₂].isRow = true → Disjoint L[t₁].A L[t₂].A) ∧
        (L[t₁].isRow = false → L[t₂].isRow = false → Disjoint L[t₁].B L[t₂].B)) ∧
      (∀ (t : Fin L.length) (x : X) (y : Y), x ∈ X' → y ∈ Y' →
        (∀ s : Fin L.length, s.val < t.val → L[s].isRow = true → x ∉ L[s].A) →
        (∀ s : Fin L.length, s.val < t.val → L[s].isRow = false → y ∉ L[s].B) →
        x ∈ L[t].Xprev ∧ y ∈ L[t].Yprev) := by
  -- Strong induction on n = X'.card * Y'.card
  suffices h : ∀ (n : ℕ) (Xc : Finset X) (Yc : Finset Y),
      Xc.card * Yc.card ≤ n →
      (boolMatrix (subMatrix M Xc Yc)).rank ≤ r' →
      ∃ (L : List (PeelStep X Y)),
        (L.length = 0 ∨ (1 : ℝ) ≤ (1 - γ) ^ (L.length - 1) * ((Xc.card : ℝ) * (Yc.card : ℝ))) ∧
        (∀ x ∈ Xc, ∀ y ∈ Yc,
          ∃ t : Fin L.length,
            (L[t].isRow = true ∧ x ∈ L[t].A ∧ y ∈ L[t].Yprev) ∨
            (L[t].isRow = false ∧ x ∈ L[t].Xprev ∧ y ∈ L[t].B)) ∧
        (∀ t : Fin L.length,
          (L[t].isRow = true → L[t].A ⊆ Xc ∧ L[t].Yprev ⊆ Yc ∧
            (boolMatrix (subMatrix M L[t].A L[t].Yprev)).rank ≤ (r' + 1) / 2) ∧
          (L[t].isRow = false → L[t].Xprev ⊆ Xc ∧ L[t].B ⊆ Yc ∧
            (boolMatrix (subMatrix M L[t].Xprev L[t].B)).rank ≤ (r' + 1) / 2)) ∧
        (∀ (t₁ t₂ : Fin L.length), t₁ ≠ t₂ →
          (L[t₁].isRow = true → L[t₂].isRow = true → Disjoint L[t₁].A L[t₂].A) ∧
          (L[t₁].isRow = false → L[t₂].isRow = false → Disjoint L[t₁].B L[t₂].B)) ∧
        (∀ (t : Fin L.length) (x : X) (y : Y), x ∈ Xc → y ∈ Yc →
          (∀ s : Fin L.length, s.val < t.val → L[s].isRow = true → x ∉ L[s].A) →
          (∀ s : Fin L.length, s.val < t.val → L[s].isRow = false → y ∉ L[s].B) →
          x ∈ L[t].Xprev ∧ y ∈ L[t].Yprev) by
    obtain ⟨L, hlen, hcov, hrk, hdisj, hprev⟩ := h (X'.card * Y'.card) X' Y' le_rfl hr'
    refine ⟨L, ?_, fun x y hx hy => hcov x hx y hy, hrk, hdisj, hprev⟩
    rcases hlen with h0 | h1
    · left; simp [h0]
    · right; exact h1
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Xc Yc hcard hrk
    by_cases hne : Xc.Nonempty ∧ Yc.Nonempty
    · obtain ⟨hXne, hYne⟩ := hne
      obtain ⟨A, B, hAX, hBY, hAne, hBne, hmono, harea⟩ := hhered Xc Yc hXne hYne
      have hsplit := rank_split_of_monochromatic M hAX hBY hmono
      have hXpos : (0 : ℝ) < Xc.card := by exact_mod_cast hXne.card_pos
      have hYpos : (0 : ℝ) < Yc.card := by exact_mod_cast hYne.card_pos
      have hAleX : (A.card : ℝ) ≤ Xc.card := by exact_mod_cast Finset.card_le_card hAX
      have hBleY : (B.card : ℝ) ≤ Yc.card := by exact_mod_cast Finset.card_le_card hBY
      have hA_lb : γ * Xc.card ≤ A.card := by
        have : γ * Xc.card * Yc.card ≤ A.card * Yc.card :=
          harea.trans (mul_le_mul_of_nonneg_left hBleY (Nat.cast_nonneg _))
        exact le_of_mul_le_mul_right this hYpos
      have hB_lb : γ * Yc.card ≤ B.card := by
        have : γ * Xc.card * Yc.card ≤ Xc.card * B.card :=
          harea.trans (mul_le_mul_of_nonneg_right hAleX (Nat.cast_nonneg _))
        have h' : Xc.card * (γ * Yc.card) ≤ Xc.card * B.card := by linarith
        exact le_of_mul_le_mul_left h' hXpos
      by_cases hrow : (boolMatrix (subMatrix M A Yc)).rank ≤ (r' + 1) / 2
      · -- Row step: remove A from Xc
        let Xnext := Xc \ A
        have hXnext_sub : Xnext ⊆ Xc := Finset.sdiff_subset
        have hXnext_card : Xnext.card + A.card = Xc.card := Finset.card_sdiff_add_card_eq_card hAX
        have hlt : Xnext.card * Yc.card < n := by
          have hApos : 0 < A.card := hAne.card_pos
          have hltX : Xnext.card < Xc.card := by omega
          have hYposN : 0 < Yc.card := hYne.card_pos
          calc Xnext.card * Yc.card < Xc.card * Yc.card := Nat.mul_lt_mul_of_pos_right hltX hYposN
            _ ≤ n := hcard
        have hrk_next : (boolMatrix (subMatrix M Xnext Yc)).rank ≤ r' :=
          (subMatrix_rank_le M hXnext_sub subset_rfl).trans hrk
        obtain ⟨L', hlen', hcov', hrk', hdisj', hprev'⟩ :=
          ih (Xnext.card * Yc.card) hlt Xnext Yc le_rfl hrk_next
        let st : PeelStep X Y := ⟨true, A, B, Xc, Yc⟩
        refine ⟨st :: L', ?_, ?_, ?_, ?_, ?_⟩
        · -- Length bound
          right
          rcases hlen' with h0 | h1
          · simp only [List.length_cons, h0, zero_add, Nat.sub_self, pow_zero, one_mul]
            have : 1 ≤ Xc.card * Yc.card := Nat.mul_pos hXne.card_pos hYne.card_pos
            exact_mod_cast this
          · by_cases hL0 : L'.length = 0
            · simp only [List.length_cons, hL0, zero_add, Nat.sub_self, pow_zero, one_mul]
              have : 1 ≤ Xc.card * Yc.card := Nat.mul_pos hXne.card_pos hYne.card_pos
              exact_mod_cast this
            · have hshrink : (Xnext.card : ℝ) * (Yc.card : ℝ) ≤ (1 - γ) * ((Xc.card : ℝ) * (Yc.card : ℝ)) := by
                have hXnextR : (Xnext.card : ℝ) = (Xc.card : ℝ) - A.card := by
                  have : (Xnext.card : ℝ) + A.card = Xc.card := by exact_mod_cast hXnext_card
                  linarith
                rw [hXnextR]
                nlinarith
              have hexp : (st :: L').length - 1 = (L'.length - 1) + 1 := by simp; omega
              rw [hexp, pow_succ]
              have hpow_nn : 0 ≤ (1 - γ) ^ (L'.length - 1) := pow_nonneg (by linarith) _
              calc (1 : ℝ) ≤ (1 - γ) ^ (L'.length - 1) * ((Xnext.card : ℝ) * (Yc.card : ℝ)) := h1
                _ ≤ (1 - γ) ^ (L'.length - 1) * ((1 - γ) * ((Xc.card : ℝ) * (Yc.card : ℝ))) :=
                    mul_le_mul_of_nonneg_left hshrink hpow_nn
                _ = (1 - γ) ^ (L'.length - 1) * (1 - γ) * ((Xc.card : ℝ) * (Yc.card : ℝ)) := by ring
        · -- Coverage
          intro x hx y hy
          by_cases hxA : x ∈ A
          · exact ⟨⟨0, by simp⟩, Or.inl ⟨rfl, hxA, hy⟩⟩
          · have hxNext : x ∈ Xnext := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
            obtain ⟨t, ht⟩ := hcov' x hxNext y hy
            exact ⟨⟨t.val + 1, by simp [t.isLt]⟩, ht⟩
        · -- Rank and subset bounds
          intro t
          rcases t with ⟨_ | k, ht⟩
          · constructor
            · intro _; exact ⟨hAX, subset_rfl, hrow⟩
            · intro h; simp [st] at h
          · have hk : k < L'.length := by simpa using ht
            have h := hrk' ⟨k, hk⟩
            constructor
            · intro hr; obtain ⟨h1, h2, h3⟩ := h.1 hr; exact ⟨h1.trans hXnext_sub, h2, h3⟩
            · intro hc; obtain ⟨h1, h2, h3⟩ := h.2 hc; exact ⟨h1.trans hXnext_sub, h2, h3⟩
        · -- Disjointness
          intro t₁ t₂ hne
          rcases t₁ with ⟨_ | k₁, ht₁⟩ <;> rcases t₂ with ⟨_ | k₂, ht₂⟩
          · exact absurd rfl hne
          · constructor
            · intro _ hr2
              have hsub2 := (hrk' ⟨k₂, by simpa using ht₂⟩).1 hr2 |>.1
              exact Finset.disjoint_sdiff.mono_right hsub2
            · intro h; simp [st] at h
          · constructor
            · intro hr1 _
              have hsub1 := (hrk' ⟨k₁, by simpa using ht₁⟩).1 hr1 |>.1
              exact Finset.disjoint_sdiff.symm.mono_left hsub1
            · intro _ h; simp [st] at h
          · exact hdisj' ⟨k₁, by simpa using ht₁⟩ ⟨k₂, by simpa using ht₂⟩
              (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
        · -- Previous membership
          intro t x y hx hy hnoRow hnoCol
          rcases t with ⟨_ | k, ht⟩
          · exact ⟨hx, hy⟩
          · have hxNotA : x ∉ A := hnoRow ⟨0, by simp⟩ (by simp) rfl
            have hxNext : x ∈ Xnext := Finset.mem_sdiff.mpr ⟨hx, hxNotA⟩
            exact hprev' ⟨k, by simpa using ht⟩ x y hxNext hy
              (fun s hs hsr => hnoRow ⟨s.val + 1, by simp [s.isLt]⟩ (by simpa using hs) hsr)
              (fun s hs hsc => hnoCol ⟨s.val + 1, by simp [s.isLt]⟩ (by simpa using hs) hsc)
      · -- Column step: remove B from Yc
        have hcol : (boolMatrix (subMatrix M Xc B)).rank ≤ (r' + 1) / 2 := by omega
        let Ynext := Yc \ B
        have hYnext_sub : Ynext ⊆ Yc := Finset.sdiff_subset
        have hYnext_card : Ynext.card + B.card = Yc.card := Finset.card_sdiff_add_card_eq_card hBY
        have hlt : Xc.card * Ynext.card < n := by
          have hBpos : 0 < B.card := hBne.card_pos
          have hltY : Ynext.card < Yc.card := by omega
          have hXposN : 0 < Xc.card := hXne.card_pos
          calc Xc.card * Ynext.card < Xc.card * Yc.card := Nat.mul_lt_mul_of_pos_left hltY hXposN
            _ ≤ n := hcard
        have hrk_next : (boolMatrix (subMatrix M Xc Ynext)).rank ≤ r' :=
          (subMatrix_rank_le M subset_rfl hYnext_sub).trans hrk
        obtain ⟨L', hlen', hcov', hrk', hdisj', hprev'⟩ :=
          ih (Xc.card * Ynext.card) hlt Xc Ynext le_rfl hrk_next
        let st : PeelStep X Y := ⟨false, A, B, Xc, Yc⟩
        refine ⟨st :: L', ?_, ?_, ?_, ?_, ?_⟩
        · right
          rcases hlen' with h0 | h1
          · simp only [List.length_cons, h0, zero_add, Nat.sub_self, pow_zero, one_mul]
            have : 1 ≤ Xc.card * Yc.card := Nat.mul_pos hXne.card_pos hYne.card_pos
            exact_mod_cast this
          · by_cases hL0 : L'.length = 0
            · simp only [List.length_cons, hL0, zero_add, Nat.sub_self, pow_zero, one_mul]
              have : 1 ≤ Xc.card * Yc.card := Nat.mul_pos hXne.card_pos hYne.card_pos
              exact_mod_cast this
            · have hshrink : (Xc.card : ℝ) * (Ynext.card : ℝ) ≤ (1 - γ) * ((Xc.card : ℝ) * (Yc.card : ℝ)) := by
                have hYnextR : (Ynext.card : ℝ) = (Yc.card : ℝ) - B.card := by
                  have : (Ynext.card : ℝ) + B.card = Yc.card := by exact_mod_cast hYnext_card
                  linarith
                rw [hYnextR]
                nlinarith
              have hexp : (st :: L').length - 1 = (L'.length - 1) + 1 := by simp; omega
              rw [hexp, pow_succ]
              have hpow_nn : 0 ≤ (1 - γ) ^ (L'.length - 1) := pow_nonneg (by linarith) _
              calc (1 : ℝ) ≤ (1 - γ) ^ (L'.length - 1) * ((Xc.card : ℝ) * (Ynext.card : ℝ)) := h1
                _ ≤ (1 - γ) ^ (L'.length - 1) * ((1 - γ) * ((Xc.card : ℝ) * (Yc.card : ℝ))) :=
                    mul_le_mul_of_nonneg_left hshrink hpow_nn
                _ = (1 - γ) ^ (L'.length - 1) * (1 - γ) * ((Xc.card : ℝ) * (Yc.card : ℝ)) := by ring
        · intro x hx y hy
          by_cases hyB : y ∈ B
          · exact ⟨⟨0, by simp⟩, Or.inr ⟨rfl, hx, hyB⟩⟩
          · have hyNext : y ∈ Ynext := Finset.mem_sdiff.mpr ⟨hy, hyB⟩
            obtain ⟨t, ht⟩ := hcov' x hx y hyNext
            exact ⟨⟨t.val + 1, by simp [t.isLt]⟩, ht⟩
        · intro t
          rcases t with ⟨_ | k, ht⟩
          · constructor
            · intro h; simp [st] at h
            · intro _; exact ⟨subset_rfl, hBY, hcol⟩
          · have hk : k < L'.length := by simpa using ht
            have h := hrk' ⟨k, hk⟩
            constructor
            · intro hr; obtain ⟨h1, h2, h3⟩ := h.1 hr; exact ⟨h1, h2.trans hYnext_sub, h3⟩
            · intro hc; obtain ⟨h1, h2, h3⟩ := h.2 hc; exact ⟨h1, h2.trans hYnext_sub, h3⟩
        · intro t₁ t₂ hne
          rcases t₁ with ⟨_ | k₁, ht₁⟩ <;> rcases t₂ with ⟨_ | k₂, ht₂⟩
          · exact absurd rfl hne
          · constructor
            · intro h; simp [st] at h
            · intro _ hc2
              have hsub2 := (hrk' ⟨k₂, by simpa using ht₂⟩).2 hc2 |>.2.1
              exact Finset.disjoint_sdiff.mono_right hsub2
          · constructor
            · intro _ h; simp [st] at h
            · intro hc1 _
              have hsub1 := (hrk' ⟨k₁, by simpa using ht₁⟩).2 hc1 |>.2.1
              exact Finset.disjoint_sdiff.symm.mono_left hsub1
          · exact hdisj' ⟨k₁, by simpa using ht₁⟩ ⟨k₂, by simpa using ht₂⟩
              (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
        · intro t x y hx hy hnoRow hnoCol
          rcases t with ⟨_ | k, ht⟩
          · exact ⟨hx, hy⟩
          · have hyNotB : y ∉ B := hnoCol ⟨0, by simp⟩ (by simp) rfl
            have hyNext : y ∈ Ynext := Finset.mem_sdiff.mpr ⟨hy, hyNotB⟩
            exact hprev' ⟨k, by simpa using ht⟩ x y hx hyNext
              (fun s hs hsr => hnoRow ⟨s.val + 1, by simp [s.isLt]⟩ (by simpa using hs) hsr)
              (fun s hs hsc => hnoCol ⟨s.val + 1, by simp [s.isLt]⟩ (by simpa using hs) hsc)
    · -- Either Xc or Yc is empty: empty peeling list
      refine ⟨[], Or.inl rfl, ?_, ?_, ?_, ?_⟩
      · intro x hx y hy; exact absurd ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hne
      · intro t; exact Fin.elim0 t
      · intro t₁; exact Fin.elim0 t₁
      · intro t; exact Fin.elim0 t

/-- One-round Nisan--Wigderson protocol reducing rank from `r'` to `≤ (r' + 1) / 2` in `2k + 1` bits. -/
private lemma one_round_reduction {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hhered : HasHereditaryMonoRect M γ)
    (r : ℕ) (hXcard : Fintype.card X ≤ 2 ^ r) (hYcard : Fintype.card Y ≤ 2 ^ r)
    (k : ℕ) (hk : ⌊2 * (r : ℝ) * Real.log 2 / γ⌋₊ + 2 ≤ 2 ^ k)
    (X' : Finset X) (Y' : Finset Y) (r' c_sub : ℕ)
    (hr' : (boolMatrix (subMatrix M X' Y')).rank ≤ r')
    (hsub : ∀ (A : Finset X) (B : Finset Y), A ⊆ X' → B ⊆ Y' →
      (boolMatrix (subMatrix M A B)).rank ≤ (r' + 1) / 2 →
      ∃ p : Protocol A B c_sub, Computes p (subMatrix M A B)) :
    ∃ p : Protocol X' Y' (2 * k + 1 + c_sub), Computes p (subMatrix M X' Y') := by
  classical
  obtain ⟨L, hlen, hcov, hrk, hdisj, hprev⟩ := greedy_peeling_exists M hγ hγ1 hhered X' Y' r' hr'
  set T := L.length
  have hT_bound : T ≤ ⌊2 * (r : ℝ) * Real.log 2 / γ⌋₊ + 1 := by
    rcases hlen with hle1 | hge1
    · have : T ≤ 1 := by exact_mod_cast hle1
      omega
    · by_contra hgt
      push Not at hgt
      have ht_gt : 2 * (r : ℝ) * Real.log 2 / γ < ((T - 1 : ℕ) : ℝ) := by
        have h1 : ⌊2 * (r : ℝ) * Real.log 2 / γ⌋₊ + 1 ≤ T - 1 := by omega
        have h2 : 2 * (r : ℝ) * Real.log 2 / γ < (⌊2 * (r : ℝ) * Real.log 2 / γ⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h3 : ((⌊2 * (r : ℝ) * Real.log 2 / γ⌋₊ + 1 : ℕ) : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := by
          exact_mod_cast h1
        push_cast at h3
        linarith
      have hcard_le : (X'.card : ℝ) * (Y'.card : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
        have h1 : X'.card ≤ 2 ^ r := (Finset.card_le_univ X').trans hXcard
        have h2 : Y'.card ≤ 2 ^ r := (Finset.card_le_univ Y').trans hYcard
        have h3 : X'.card * Y'.card ≤ 2 ^ (2 * r) := by
          calc X'.card * Y'.card ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul h1 h2
            _ = 2 ^ (2 * r) := by rw [← pow_add, two_mul]
        exact_mod_cast h3
      have hexp_le : (1 - γ) ^ (T - 1) ≤ Real.exp (-γ * ((T - 1 : ℕ) : ℝ)) := by
        have h1 := Real.add_one_le_exp (-γ)
        have h2 : (1 - γ) ^ (T - 1) ≤ (Real.exp (-γ)) ^ (T - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
        rw [← Real.exp_nat_mul] at h2
        simpa [mul_comm] using h2
      have h2r_eq : (2 : ℝ) ^ (2 * r) = Real.exp (2 * (r : ℝ) * Real.log 2) := by
        rw [show (2 : ℝ) ^ (2 * r) = (Real.exp (Real.log 2)) ^ (2 * r) by
          rw [Real.exp_log (by norm_num)]]
        rw [← Real.exp_nat_mul]
        push_cast; ring_nf
      have hlt1 : (1 - γ) ^ (T - 1) * ((X'.card : ℝ) * (Y'.card : ℝ)) < 1 := by
        calc (1 - γ) ^ (T - 1) * ((X'.card : ℝ) * (Y'.card : ℝ))
            ≤ Real.exp (-γ * ((T - 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (2 * r) := by
              apply mul_le_mul hexp_le hcard_le (by positivity) (Real.exp_pos _).le
          _ = Real.exp (-γ * ((T - 1 : ℕ) : ℝ) + 2 * (r : ℝ) * Real.log 2) := by
              rw [h2r_eq, ← Real.exp_add]
          _ < Real.exp 0 := by
              apply Real.exp_lt_exp.mpr
              have := (div_lt_iff₀ hγ).mp ht_gt
              linarith
          _ = 1 := Real.exp_zero
      linarith
  have hT1_lt : T + 1 ≤ 2 ^ k := by omega
  -- Alice's step index tA(x) ∈ {0, ..., T} (T means "none")
  let tA (x : X') : ℕ :=
    if h : ∃ t : Fin T, L[t].isRow = true ∧ x.1 ∈ L[t].A then h.choose.val else T
  -- Bob's step index tB(y) ∈ {0, ..., T} (T means "none")
  let tB (y : Y') : ℕ :=
    if h : ∃ t : Fin T, L[t].isRow = false ∧ y.1 ∈ L[t].B then h.choose.val else T
  have htA_lt (x : X') : tA x < 2 ^ k := by
    dsimp [tA]; split_ifs with h
    · exact lt_of_lt_of_le h.choose.isLt (by omega)
    · omega
  have htB_lt (y : Y') : tB y < 2 ^ k := by
    dsimp [tB]; split_ifs with h
    · exact lt_of_lt_of_le h.choose.isLt (by omega)
    · omega
  -- For any step t < T, pick the sub-protocol for that step
  let rowProto (t : ℕ) : Protocol X' Y' c_sub :=
    if ht : t < T then
      if hr : L[t].isRow = true then
        let st := L[t]
        let hst := (hrk ⟨t, ht⟩).1 hr
        let p := (hsub st.A st.Yprev hst.1 hst.2.1 hst.2.2).choose
        if hAne : st.A.Nonempty then
          if hYne : st.Yprev.Nonempty then
            p.pullback
              (fun x => if hx : x.1 ∈ st.A then ⟨x.1, hx⟩ else ⟨hAne.choose, hAne.choose_spec⟩)
              (fun y => if hy : y.1 ∈ st.Yprev then ⟨y.1, hy⟩ else ⟨hYne.choose, hYne.choose_spec⟩)
          else (Protocol.done false).pad c_sub |>.castDepth (by omega)
        else (Protocol.done false).pad c_sub |>.castDepth (by omega)
      else (Protocol.done false).pad c_sub |>.castDepth (by omega)
    else (Protocol.done false).pad c_sub |>.castDepth (by omega)
  let colProto (t : ℕ) : Protocol X' Y' c_sub :=
    if ht : t < T then
      if hc : L[t].isRow = false then
        let st := L[t]
        let hst := (hrk ⟨t, ht⟩).2 hc
        let p := (hsub st.Xprev st.B hst.1 hst.2.1 hst.2.2).choose
        if hXne : st.Xprev.Nonempty then
          if hBne : st.B.Nonempty then
            p.pullback
              (fun x => if hx : x.1 ∈ st.Xprev then ⟨x.1, hx⟩ else ⟨hXne.choose, hXne.choose_spec⟩)
              (fun y => if hy : y.1 ∈ st.B then ⟨y.1, hy⟩ else ⟨hBne.choose, hBne.choose_spec⟩)
          else (Protocol.done false).pad c_sub |>.castDepth (by omega)
        else (Protocol.done false).pad c_sub |>.castDepth (by omega)
      else (Protocol.done false).pad c_sub |>.castDepth (by omega)
    else (Protocol.done false).pad c_sub |>.castDepth (by omega)
  -- Build the 1-round protocol: Alice sends tA (k bits), Bob sends (tB < tA) (1 bit) + tB (k bits)
  let proto : Protocol X' Y' (2 * k + 1 + c_sub) :=
    (Protocol.aliceSendBits k tA fun a =>
      Protocol.bob (fun y => decide (tB y < a)) fun bobWins =>
        if bobWins then
          Protocol.bobSendBits k tB fun b => colProto b
        else
          ((rowProto a).pad k).castDepth (by omega)).castDepth (by omega)
  refine ⟨proto, ?_⟩
  intro x y
  simp only [proto, Protocol.output_castDepth]
  rw [Protocol.output_aliceSendBits k tA _ x y (htA_lt x)]
  -- Unfold Bob's comparison bit
  change (if decide (tB y < tA x) then
      Protocol.bobSendBits k tB fun b => colProto b
    else
      ((rowProto (tA x)).pad k).castDepth (by omega)).output x y = M x.1 y.1
  -- Show that tA x and tB y cannot both be T, and cannot be equal
  have hnot_both : tA x < T ∨ tB y < T := by
    obtain ⟨t, ht⟩ := hcov x.1 y.1 x.2 y.2
    rcases ht with ⟨hr, hxA, _⟩ | ⟨hc, _, hyB⟩
    · left
      have hex : ∃ t' : Fin T, L[t'].isRow = true ∧ x.1 ∈ L[t'].A := ⟨t, hr, hxA⟩
      dsimp only [tA]; rw [dif_pos hex]
      exact hex.choose.isLt
    · right
      have hex : ∃ t' : Fin T, L[t'].isRow = false ∧ y.1 ∈ L[t'].B := ⟨t, hc, hyB⟩
      dsimp only [tB]; rw [dif_pos hex]
      exact hex.choose.isLt
  have hne_t : tA x ≠ tB y := by
    intro heq
    rcases hnot_both with ha | hb
    · have hexA : ∃ t' : Fin T, L[t'].isRow = true ∧ x.1 ∈ L[t'].A := by
        by_contra h; dsimp only [tA] at ha; rw [dif_neg h] at ha; omega
      have hexB : ∃ t' : Fin T, L[t'].isRow = false ∧ y.1 ∈ L[t'].B := by
        by_contra h; dsimp only [tB] at heq; rw [dif_neg h] at heq; omega
      dsimp only [tA, tB] at heq
      rw [dif_pos hexA, dif_pos hexB] at heq
      have hfin : hexA.choose = hexB.choose := Fin.ext heq
      have h1 := hexA.choose_spec.1
      have h2 := hexB.choose_spec.1
      rw [hfin] at h1
      rw [h1] at h2
      exact Bool.noConfusion h2
    · have hexB : ∃ t' : Fin T, L[t'].isRow = false ∧ y.1 ∈ L[t'].B := by
        by_contra h; dsimp only [tB] at hb; rw [dif_neg h] at hb; omega
      have hexA : ∃ t' : Fin T, L[t'].isRow = true ∧ x.1 ∈ L[t'].A := by
        by_contra h; dsimp only [tA] at heq; rw [dif_neg h] at heq; omega
      dsimp only [tA, tB] at heq
      rw [dif_pos hexA, dif_pos hexB] at heq
      have hfin : hexA.choose = hexB.choose := Fin.ext heq
      have h1 := hexA.choose_spec.1
      have h2 := hexB.choose_spec.1
      rw [hfin] at h1
      rw [h1] at h2
      exact Bool.noConfusion h2
  -- Uniqueness of tA and tB: x is not in any earlier row step, y is not in any earlier col step
  have hnoRow_before (s : Fin T) (hs : s.val < tA x) (hsr : L[s].isRow = true) : x.1 ∉ L[s].A := by
    intro hmem
    have hex : ∃ t' : Fin T, L[t'].isRow = true ∧ x.1 ∈ L[t'].A := ⟨s, hsr, hmem⟩
    dsimp only [tA] at hs; rw [dif_pos hex] at hs
    have hneq : s ≠ hex.choose := fun h => by rw [h] at hs; omega
    exact Finset.disjoint_left.mp ((hdisj s hex.choose hneq).1 hsr hex.choose_spec.1) hmem hex.choose_spec.2
  have hnoCol_before (s : Fin T) (hs : s.val < tB y) (hsc : L[s].isRow = false) : y.1 ∉ L[s].B := by
    intro hmem
    have hex : ∃ t' : Fin T, L[t'].isRow = false ∧ y.1 ∈ L[t'].B := ⟨s, hsc, hmem⟩
    dsimp only [tB] at hs; rw [dif_pos hex] at hs
    have hneq : s ≠ hex.choose := fun h => by rw [h] at hs; omega
    exact Finset.disjoint_left.mp ((hdisj s hex.choose hneq).2 hsc hex.choose_spec.1) hmem hex.choose_spec.2
  by_cases hlt : tB y < tA x
  · -- Bob wins: tB y < tA x, so tB y < T
    simp only [hlt, decide_true, ↓reduceIte]
    rw [Protocol.output_bobSendBits k tB _ x y (htB_lt y)]
    have htb_lt : tB y < T := by
      have : tA x ≤ T := by dsimp [tA]; split_ifs with h; exact le_of_lt h.choose.isLt; exact le_rfl
      omega
    have hexB : ∃ t' : Fin T, L[t'].isRow = false ∧ y.1 ∈ L[t'].B := by
      by_contra h; dsimp only [tB] at htb_lt; rw [dif_neg h] at htb_lt; omega
    have htB_eq : tB y = hexB.choose.val := by dsimp only [tB]; rw [dif_pos hexB]
    have hcolB : L[tB y].isRow = false := by
      have := hexB.choose_spec.1; simpa [htB_eq] using this
    have hyB : y.1 ∈ L[tB y].B := by
      have := hexB.choose_spec.2; simpa [htB_eq] using this
    have hxPrev : x.1 ∈ L[tB y].Xprev := by
      have hp := hprev ⟨tB y, htb_lt⟩ x.1 y.1 x.2 y.2
        (fun s hs hsr => hnoRow_before s (lt_trans hs hlt) hsr)
        (fun s hs hsc => hnoCol_before s hs hsc)
      exact hp.1
    have hXne : L[tB y].Xprev.Nonempty := ⟨x.1, hxPrev⟩
    have hBne : L[tB y].B.Nonempty := ⟨y.1, hyB⟩
    simp only [colProto, htb_lt, hcolB, hXne, hBne, ↓reduceDIte]
    rw [Protocol.output_pullback]
    simp only [hxPrev, hyB, ↓reduceDIte]
    exact (hsub L[tB y].Xprev L[tB y].B ((hrk ⟨tB y, htb_lt⟩).2 hcolB).1
      ((hrk ⟨tB y, htb_lt⟩).2 hcolB).2.1 ((hrk ⟨tB y, htb_lt⟩).2 hcolB).2.2).choose_spec
      ⟨x.1, hxPrev⟩ ⟨y.1, hyB⟩
  · -- Alice wins: tA x < tB y, so tA x < T
    have hltA : tA x < tB y := by omega
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Protocol.output_castDepth,
      Protocol.output_pad]
    have hta_lt : tA x < T := by
      have : tB y ≤ T := by dsimp [tB]; split_ifs with h; exact le_of_lt h.choose.isLt; exact le_rfl
      omega
    have hexA : ∃ t' : Fin T, L[t'].isRow = true ∧ x.1 ∈ L[t'].A := by
      by_contra h; dsimp only [tA] at hta_lt; rw [dif_neg h] at hta_lt; omega
    have htA_eq : tA x = hexA.choose.val := by dsimp only [tA]; rw [dif_pos hexA]
    have hrowA : L[tA x].isRow = true := by
      have := hexA.choose_spec.1; simpa [htA_eq] using this
    have hxA : x.1 ∈ L[tA x].A := by
      have := hexA.choose_spec.2; simpa [htA_eq] using this
    have hyPrev : y.1 ∈ L[tA x].Yprev := by
      have hp := hprev ⟨tA x, hta_lt⟩ x.1 y.1 x.2 y.2
        (fun s hs hsr => hnoRow_before s hs hsr)
        (fun s hs hsc => hnoCol_before s (lt_trans hs hltA) hsc)
      exact hp.2
    have hAne : L[tA x].A.Nonempty := ⟨x.1, hxA⟩
    have hYne : L[tA x].Yprev.Nonempty := ⟨y.1, hyPrev⟩
    simp only [rowProto, hta_lt, hrowA, hAne, hYne, ↓reduceDIte]
    rw [Protocol.output_pullback]
    simp only [hxA, hyPrev, ↓reduceDIte]
    exact (hsub L[tA x].A L[tA x].Yprev ((hrk ⟨tA x, hta_lt⟩).1 hrowA).1
      ((hrk ⟨tA x, hta_lt⟩).1 hrowA).2.1 ((hrk ⟨tA x, hta_lt⟩).1 hrowA).2.2).choose_spec
      ⟨x.1, hxA⟩ ⟨y.1, hyPrev⟩

/-- Proposition 3 (Appendix A: Nisan--Wigderson Hereditary Rectangle Reduction):
if `M` has real rank `r ≥ 2` and every nonempty submatrix contains a monochromatic rectangle
of relative area `≥ γ ∈ (0, 1]`, then
`D(M) ≤ (⌊log₂(r - 1)⌋ + 1) * (2 * ⌈log₂(2r ln 2 / γ + 2)⌉ + 1) + 2`. -/
theorem nisan_wigderson_hereditary_reduction {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hr2 : 2 ≤ (boolMatrix M).rank)
    (hhered : HasHereditaryMonoRect M γ) :
    let r : ℕ := (boolMatrix M).rank
    detCommCost M ≤
      (Nat.log 2 (r - 1) + 1) *
        (2 * ⌈log2 (2 * (r : ℝ) * Real.log 2 / γ + 2)⌉₊ + 1) + 2 := by
  classical
  dsimp only
  set r : ℕ := (boolMatrix M).rank
  -- Step 1: Deduplicate identical rows and identical columns
  let rowSetoid : Setoid X := ⟨fun x₁ x₂ => ∀ y, M x₁ y = M x₂ y,
    ⟨fun _ _ => rfl, fun h y => (h y).symm, fun h1 h2 y => (h1 y).trans (h2 y)⟩⟩
  let colSetoid : Setoid Y := ⟨fun y₁ y₂ => ∀ x, M x y₁ = M x y₂,
    ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h1 h2 x => (h1 x).trans (h2 x)⟩⟩
  let X0 := Quotient rowSetoid
  let Y0 := Quotient colSetoid
  let πX : X → X0 := Quotient.mk rowSetoid
  let πY : Y → Y0 := Quotient.mk colSetoid
  let σX : X0 → X := Quotient.out
  let σY : Y0 → Y := Quotient.out
  let M0 : X0 → Y0 → Bool := fun x0 y0 => M (σX x0) (σY y0)
  have hM0_eq : ∀ x y, M0 (πX x) (πY y) = M x y := by
    intro x y
    have hx : ∀ y', M (σX (πX x)) y' = M x y' := Quotient.mk_out x
    have hy : ∀ x', M x' (σY (πY y)) = M x' y := Quotient.mk_out y
    dsimp [M0]
    rw [hx, hy]
  have hσX_inj : Function.Injective σX := Quotient.out_injective
  have hσY_inj : Function.Injective σY := Quotient.out_injective
  have hdistX : ∀ x₁ x₂ : X0, (∀ y0 : Y0, M0 x₁ y0 = M0 x₂ y0) → x₁ = x₂ := by
    intro x₁ x₂ h
    rw [← Quotient.out_eq x₁, ← Quotient.out_eq x₂]
    apply Quotient.sound
    intro y
    have hy : M0 x₁ (πY y) = M0 x₂ (πY y) := h (πY y)
    have h1 : M (σX x₁) (σY (πY y)) = M (σX x₁) y := (Quotient.mk_out (s := colSetoid) y) (σX x₁)
    have h2 : M (σX x₂) (σY (πY y)) = M (σX x₂) y := (Quotient.mk_out (s := colSetoid) y) (σX x₂)
    dsimp [M0] at hy
    rw [← h1, ← h2, hy]
  have hdistY : ∀ y₁ y₂ : Y0, (∀ x0 : X0, M0 x0 y₁ = M0 x0 y₂) → y₁ = y₂ := by
    intro y₁ y₂ h
    rw [← Quotient.out_eq y₁, ← Quotient.out_eq y₂]
    apply Quotient.sound
    intro x
    have hx : M0 (πX x) y₁ = M0 (πX x) y₂ := h (πX x)
    have h1 : M (σX (πX x)) (σY y₁) = M x (σY y₁) := (Quotient.mk_out (s := rowSetoid) x) (σY y₁)
    have h2 : M (σX (πX x)) (σY y₂) = M x (σY y₂) := (Quotient.mk_out (s := rowSetoid) x) (σY y₂)
    dsimp [M0] at hx
    rw [← h1, ← h2, hx]
  -- rank(M0) ≤ rank(M) (in fact equal, we only need ≤ r)
  have hM0_rank : (boolMatrix M0).rank ≤ r := by
    let P : Matrix X0 X ℝ := fun x0 x => if x = σX x0 then 1 else 0
    let Q : Matrix Y Y0 ℝ := fun y y0 => if y = σY y0 then 1 else 0
    have hEq : boolMatrix M0 = P * boolMatrix M * Q := by
      ext x0 y0
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply]
      simp only [P, Q, boolMatrix, M0]
      rw [Finset.sum_eq_single (σY y0)]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (σX x0)]
        · simp
        · intro x _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hEq]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  -- |X0| ≤ 2^r and |Y0| ≤ 2^r
  have hX0_card : Fintype.card X0 ≤ 2 ^ r :=
    (card_le_two_pow_rank_of_distinct_rows M0 hdistX).trans (Nat.pow_le_pow_right (by norm_num) hM0_rank)
  have hY0_card : Fintype.card Y0 ≤ 2 ^ r := by
    let M0T : Y0 → X0 → Bool := fun y0 x0 => M0 x0 y0
    have hT_rank : (boolMatrix M0T).rank = (boolMatrix M0).rank := by
      change (boolMatrix M0)ᵀ.rank = (boolMatrix M0).rank
      exact Matrix.rank_transpose _
    have h := card_le_two_pow_rank_of_distinct_rows M0T hdistY
    rw [hT_rank] at h
    exact h.trans (Nat.pow_le_pow_right (by norm_num) hM0_rank)
  -- M0 inherits the hereditary γ-dense monochromatic rectangle property
  have hhered0 : HasHereditaryMonoRect M0 γ := by
    intro X' Y' hXne hYne
    let Ximg := X'.image σX
    let Yimg := Y'.image σY
    obtain ⟨Aimg, Bimg, hAX, hBY, hAne, hBne, hmono, harea⟩ :=
      hhered Ximg Yimg (hXne.image σX) (hYne.image σY)
    let A := X'.filter (fun x0 => σX x0 ∈ Aimg)
    let B := Y'.filter (fun y0 => σY y0 ∈ Bimg)
    have hA_card : A.card = Aimg.card := by
      refine Finset.card_bij (fun x0 _ => σX x0) ?_ ?_ ?_
      · intro x0 hx0; exact (Finset.mem_filter.mp hx0).2
      · intro x₁ _ x₂ _ h; exact hσX_inj h
      · intro x hx
        have hxX := hAX hx
        rw [Finset.mem_image] at hxX
        obtain ⟨x0, hx0, rfl⟩ := hxX
        exact ⟨x0, Finset.mem_filter.mpr ⟨hx0, hx⟩, rfl⟩
    have hB_card : B.card = Bimg.card := by
      refine Finset.card_bij (fun y0 _ => σY y0) ?_ ?_ ?_
      · intro y0 hy0; exact (Finset.mem_filter.mp hy0).2
      · intro y₁ _ y₂ _ h; exact hσY_inj h
      · intro y hy
        have hyY := hBY hy
        rw [Finset.mem_image] at hyY
        obtain ⟨y0, hy0, rfl⟩ := hyY
        exact ⟨y0, Finset.mem_filter.mpr ⟨hy0, hy⟩, rfl⟩
    refine ⟨A, B, Finset.filter_subset _ _, Finset.filter_subset _ _,
      Finset.card_pos.mp (hA_card ▸ hAne.card_pos),
      Finset.card_pos.mp (hB_card ▸ hBne.card_pos), ?_, ?_⟩
    · obtain ⟨c, hc⟩ := hmono
      exact ⟨c, fun x0 hx0 y0 hy0 => hc (σX x0) (Finset.mem_filter.mp hx0).2 (σY y0) (Finset.mem_filter.mp hy0).2⟩
    · rw [hA_card, hB_card]
      rw [Finset.card_image_of_injective X' hσX_inj, Finset.card_image_of_injective Y' hσY_inj] at harea
      exact harea
  -- Step 2: Bit-length k for one round
  set k : ℕ := ⌈log2 (2 * (r : ℝ) * Real.log 2 / γ + 2)⌉₊
  have hk_bound : ⌊2 * (r : ℝ) * Real.log 2 / γ⌋₊ + 2 ≤ 2 ^ k := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have harg_pos : 0 < 2 * (r : ℝ) * Real.log 2 / γ + 2 := by positivity
    have hle_k : log2 (2 * (r : ℝ) * Real.log 2 / γ + 2) ≤ (k : ℝ) := Nat.le_ceil _
    have hpow : 2 * (r : ℝ) * Real.log 2 / γ + 2 ≤ (2 : ℝ) ^ k := by
      unfold log2 at hle_k
      have hln : Real.log (2 * (r : ℝ) * Real.log 2 / γ + 2) ≤ (k : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2).mp hle_k
      have hexp := Real.exp_le_exp.mpr hln
      rw [Real.exp_log harg_pos] at hexp
      have h2k : Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      linarith
    have hfl : (⌊2 * (r : ℝ) * Real.log 2 / γ⌋₊ : ℝ) ≤ 2 * (r : ℝ) * Real.log 2 / γ :=
      Nat.floor_le (by positivity)
    have hR : ((⌊2 * (r : ℝ) * Real.log 2 / γ⌋₊ + 2 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hR
  -- Step 3: Induction on the number of rounds `m` for submatrices of rank `≤ 2^m + 1` (or `r' - 1 < 2^m`)
  have hind : ∀ (m : ℕ) (X' : Finset X0) (Y' : Finset Y0),
      (boolMatrix (subMatrix M0 X' Y')).rank ≤ 2 ^ m →
      ∃ p : Protocol X' Y' (m * (2 * k + 1) + 2), Computes p (subMatrix M0 X' Y') := by
    intro m
    induction m with
    | zero =>
      intro X' Y' hr'
      simp only [pow_zero] at hr'
      obtain ⟨p, hp⟩ := protocol_of_rank_le_one (subMatrix M0 X' Y') hr'
      exact ⟨p.castDepth (by simp), fun x y => by rw [Protocol.output_castDepth]; exact hp x y⟩
    | succ m ih =>
      intro X' Y' hr'
      have hhalf : (2 ^ (m + 1) + 1) / 2 = 2 ^ m := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      obtain ⟨p, hp⟩ := one_round_reduction M0 hγ hγ1 hhered0 r hX0_card hY0_card k hk_bound
        X' Y' (2 ^ (m + 1)) (m * (2 * k + 1) + 2) hr' (fun A B _ _ hrAB => ih A B (hhalf ▸ hrAB))
      refine ⟨p.castDepth (by ring), fun x y => ?_⟩
      rw [Protocol.output_castDepth]
      exact hp x y
  -- Apply hind with m = Nat.log 2 (r - 1) + 1, since r ≤ 2 ^ (Nat.log 2 (r - 1) + 1)
  set m : ℕ := Nat.log 2 (r - 1) + 1
  have hr_le_2m : r ≤ 2 ^ m := by
    have hlt : r - 1 < 2 ^ m := Nat.lt_pow_succ_log_self (by norm_num) (r - 1)
    omega
  have hr_univ : (boolMatrix (subMatrix M0 Finset.univ Finset.univ)).rank ≤ 2 ^ m := by
    let P : Matrix (Finset.univ : Finset X0) X0 ℝ := fun a x => if a.1 = x then 1 else 0
    let Q : Matrix Y0 (Finset.univ : Finset Y0) ℝ := fun y b => if y = b.1 then 1 else 0
    have h1 : boolMatrix (subMatrix M0 Finset.univ Finset.univ) = P * boolMatrix M0 * Q := by
      ext a b
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply]
      simp only [P, Q, boolMatrix, subMatrix]
      rw [Finset.sum_eq_single b.1]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single a.1]
        · simp
        · intro x _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hle1 : (boolMatrix (subMatrix M0 Finset.univ Finset.univ)).rank ≤ (boolMatrix M0).rank := by
      rw [h1]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    exact (hle1.trans hM0_rank).trans hr_le_2m
  obtain ⟨p0, hp0⟩ := hind m Finset.univ Finset.univ hr_univ
  let p : Protocol X Y (m * (2 * k + 1) + 2) :=
    p0.pullback (fun x => ⟨πX x, Finset.mem_univ _⟩) (fun y => ⟨πY y, Finset.mem_univ _⟩)
  refine detCommCost_le p fun x y => ?_
  rw [Protocol.output_pullback, hp0]
  exact hM0_eq x y

end InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers
