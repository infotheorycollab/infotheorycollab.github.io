import InfoTheory.PaperProofs.ZeroErrorMacAdderSupport.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coset Cayley Decomposition and Converse for Products of Dimension-≤ 2 Affine Codes

Formalizes:
- **Proposition 2** (`collisionGraph_same_coset`, `coset_cayley_iso`): for a binary linear
  code `A ≤ 𝔽₂^n`, the collision graph `G_A` has no edges between distinct cosets of `A`,
  and on each coset `v + A` the induced subgraph is isomorphic to `Cay(A, S_v)`.
- **Theorem 3** (`affine_product_converse`, `affine_product_converse_nat`,
  `affine_converse_tight_n2`): for any coordinatewise direct product `A = A₁ × ⋯ × Aᵣ` of
  binary affine codes of dimension at most `2`, every uniquely decodable partner `B`
  satisfies `(|A| |B|)² ≤ 6^n` (equivalently `|A| |B| ≤ 6^(n/2)`), with equality at `n = 2`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ZeroErrorMacAdder

open InfoTheory

/-! ### Part 0: `ZMod 2` helpers (before `open scoped Classical` so `decide` works cleanly) -/

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 :=
  (zmod2_eq_zero_or_one x).resolve_left h

private theorem zmod2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 :=
  (zmod2_eq_zero_or_one x).resolve_right h

private theorem zmod2_val_add_eq : ∀ {a b a' b' : ZMod 2},
    a.val + b.val = a'.val + b'.val → b - b' = a' - a := by decide

private theorem zmod2_cayley_fwd : ∀ (v a₁ a₂ c c' : ZMod 2),
    c.val + (v + a₁).val = c'.val + (v + a₂).val → a₁ - a₂ = 1 → c - a₂ = v := by decide

private theorem zmod2_cayley_bwd : ∀ (v a₁ a₂ a : ZMod 2),
    a = v → a₁ - a₂ = 1 → (a + a₂).val + (v + a₁).val = (a + a₁).val + (v + a₂).val := by decide

private theorem zmod2_affine_val_iff : ∀ (v a₁ b₁ a₂ b₂ : ZMod 2),
    (v + a₁).val + (v + b₁).val = (v + a₂).val + (v + b₂).val ↔
    a₁.val + b₁.val = a₂.val + b₂.val := by decide

open scoped Classical

/-! ### Part 1: Collision Graph and Clique Covers -/

/-- The collision graph `G_A` on `𝔽₂^n` (definitionally `{0, 1}^n`): distinct `b, b'` are
    adjacent iff `b - b' ∈ A - A`, equivalently `∃ a, a' ∈ A` with `a + b = a' + b'` in `ℕ^n`. -/
def collisionGraph {n : ℕ} (A : Finset (Fin n → ZMod 2)) : SimpleGraph (Fin n → ZMod 2) where
  Adj b b' := b ≠ b' ∧ ∃ a ∈ A, ∃ a' ∈ A, ∀ i : Fin n, (a i).val + (b i).val = (a' i).val + (b' i).val
  symm := ⟨fun _ _ ⟨hne, a, ha, a', ha', hsum⟩ =>
    ⟨hne.symm, a', ha', a, ha, fun i => (hsum i).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `(A, B)` is uniquely decodable iff `B` is an independent set of `G_A`. -/
theorem isAdderMACCode_iff_isIndepSet {n : ℕ} (A B : Finset (Fin n → ZMod 2)) :
    IsAdderMACCode n A B ↔ IsIndepSet (collisionGraph A) B := by
  constructor
  · intro hUD b₁ hb₁ b₂ hb₂ ⟨hne, a₁, ha₁, a₂, ha₂, hsum⟩
    exact hne (hUD a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ hsum).2
  · intro hInd a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ hsum
    have hb : b₁ = b₂ := by
      by_contra hne
      exact hInd b₁ hb₁ b₂ hb₂ ⟨hne, a₁, ha₁, a₂, ha₂, hsum⟩
    subst hb
    refine ⟨?_, rfl⟩
    funext i
    apply Fin.ext
    have := hsum i
    omega

/-- `G` admits a clique cover of size `k` (a map `V → Fin k` whose fibers are cliques). -/
def HasCliqueCover {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → Fin k, ∀ u v : V, f u = f v → u ≠ v → G.Adj u v

theorem card_le_of_hasCliqueCover {V : Type*} {G : SimpleGraph V} {B : Finset V} {k : ℕ}
    (hInd : IsIndepSet G B) (hCov : HasCliqueCover G k) : B.card ≤ k := by
  obtain ⟨f, hf⟩ := hCov
  have hInj : Set.InjOn f (B : Set V) := by
    intro u hu v hv hfeq
    by_contra hne
    exact hInd u hu v hv (hf u v hfeq hne)
  calc B.card = (B.image f).card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = k := Finset.card_fin k

theorem hasCliqueCover_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : G ≃g H) (hCov : HasCliqueCover G k) : HasCliqueCover H k := by
  obtain ⟨f, hf⟩ := hCov
  refine ⟨fun w => f (e.symm w), fun w₁ w₂ hfeq hne => ?_⟩
  have hne' : e.symm w₁ ≠ e.symm w₂ := fun h => hne (e.symm.injective h)
  have hadj := hf _ _ hfeq hne'
  simpa using (e.map_rel_iff).mpr hadj

theorem hasCliqueCover_strongProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k₁ k₂ : ℕ} (h₁ : HasCliqueCover G k₁) (h₂ : HasCliqueCover H k₂) :
    HasCliqueCover (strongProd G H) (k₁ * k₂) := by
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  refine ⟨fun p => finProdFinEquiv (f₁ p.1, f₂ p.2), fun p q hfeq hne => ?_⟩
  have hpair := finProdFinEquiv.injective hfeq
  have h1 : f₁ p.1 = f₁ q.1 := congrArg Prod.fst hpair
  have h2 : f₂ p.2 = f₂ q.2 := congrArg Prod.snd hpair
  refine ⟨hne, ?_, ?_⟩
  · by_cases hpq1 : p.1 = q.1
    · exact Or.inl hpq1
    · exact Or.inr (hf₁ p.1 q.1 h1 hpq1)
  · by_cases hpq2 : p.2 = q.2
    · exact Or.inl hpq2
    · exact Or.inr (hf₂ p.2 q.2 h2 hpq2)

/-- Trivial clique cover of size `|V|` (each vertex is its own singleton clique). -/
theorem hasCliqueCover_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasCliqueCover G (Fintype.card V) := by
  let e := Fintype.equivFin V
  exact ⟨e, fun u v heq hne => absurd (e.injective heq) hne⟩

/-- Partitioning `V` into disjoint fibers `g : V → I` where each induced fiber has a clique cover
    of size `k i` yields a clique cover of size `∑ i, k i`. -/
theorem hasCliqueCover_of_fiber {V I : Type*} [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} (g : V → I) (k : I → ℕ)
    (hfib : ∀ i : I, HasCliqueCover (G.induce {v : V | g v = i}) (k i)) :
    HasCliqueCover G (∑ i : I, k i) := by
  choose f hf using hfib
  let e : (Σ i : I, Fin (k i)) ≃ Fin (∑ i : I, k i) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  refine ⟨fun v => e ⟨g v, f (g v) ⟨v, rfl⟩⟩, fun u v hfeq hne => ?_⟩
  have hsig := e.injective hfeq
  have hg : g u = g v := congrArg Sigma.fst hsig
  have hcast : ∀ (i j : I) (hij : i = j) (a : Fin (k i)) (b : Fin (k j)),
      (⟨i, a⟩ : Σ t : I, Fin (k t)) = ⟨j, b⟩ →
      ∀ (hu : g u = i) (hv : g v = j),
        f i ⟨u, hu⟩ = a → f j ⟨v, hv⟩ = b → G.Adj u v := by
    rintro i _ rfl a b heq hu hv ha hb
    have hab : a = b := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hfe : f i ⟨u, hu⟩ = f i ⟨v, hv⟩ := ha.trans (hab.trans hb.symm)
    have hne' : (⟨u, hu⟩ : {x : V | g x = i}) ≠ ⟨v, hv⟩ := fun h => hne (congrArg Subtype.val h)
    exact hf i ⟨u, hu⟩ ⟨v, hv⟩ hfe hne'
  exact hcast (g u) (g v) hg _ _ hsig rfl rfl rfl rfl

/-! ### Part 2: Proposition 2 (Coset Cayley Decomposition) -/

/-- The finset of codewords of a binary linear code `L ≤ 𝔽₂^n`. -/
noncomputable def linearCodeFinset {n : ℕ} (L : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Finset (Fin n → ZMod 2) :=
  Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ L)

@[simp]
theorem mem_linearCodeFinset {n : ℕ} {L : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {x : Fin n → ZMod 2} : x ∈ linearCodeFinset L ↔ x ∈ L := by
  simp [linearCodeFinset]

theorem linearCodeFinset_card {n : ℕ} (L : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (linearCodeFinset L).card = Fintype.card L := by
  unfold linearCodeFinset
  rw [Fintype.card_of_subtype (Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ L))]
  intro x; simp

/-- Connection set `S_v = {d ∈ L \ {0} : v|_{supp(d)} ∈ L|_{supp(d)}}` on a coset `v + L`. -/
def cayleyConnSet {n : ℕ} (L : Submodule (ZMod 2) (Fin n → ZMod 2))
    (v : Fin n → ZMod 2) : Set L :=
  { d : L | d.1 ≠ 0 ∧ ∃ a : L, ∀ i : Fin n, d.1 i = 1 → a.1 i = v i }

/-- The Cayley graph `Cay(L, S_v)` on `L`. -/
def cayleyGraph {n : ℕ} (L : Submodule (ZMod 2) (Fin n → ZMod 2))
    (v : Fin n → ZMod 2) : SimpleGraph L where
  Adj a₁ a₂ := (a₁ - a₂) ∈ cayleyConnSet L v
  symm := ⟨by
    intro a₁ a₂ h
    have hneg : a₂ - a₁ = a₁ - a₂ := by
      apply Subtype.ext; funext i
      change a₂.1 i - a₁.1 i = a₁.1 i - a₂.1 i
      rcases zmod2_eq_zero_or_one (a₁.1 i) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (a₂.1 i) with h2 | h2 <;>
      simp [h1, h2]
    rwa [hneg]⟩
  loopless := ⟨fun a h => h.1 (by simp)⟩

/-- Proposition 2 (part 1): `G_L` has no edges between distinct cosets of `L` in `𝔽₂^n`. -/
theorem collisionGraph_same_coset {n : ℕ} (L : Submodule (ZMod 2) (Fin n → ZMod 2))
    {b b' : Fin n → ZMod 2} (hadj : (collisionGraph (linearCodeFinset L)).Adj b b') :
    b - b' ∈ L := by
  obtain ⟨_, a, ha, a', ha', hsum⟩ := hadj
  rw [mem_linearCodeFinset] at ha ha'
  have heq : b - b' = a' - a := funext fun i => zmod2_val_add_eq (hsum i)
  rw [heq]
  exact L.sub_mem ha' ha

/-- Proposition 2 (part 2): On each coset `v + L`, the induced subgraph of `G_L` is isomorphic
    to the Cayley graph `Cay(L, S_v)`. -/
def coset_cayley_iso {n : ℕ} (L : Submodule (ZMod 2) (Fin n → ZMod 2))
    (v : Fin n → ZMod 2) :
    cayleyGraph L v ≃g (collisionGraph (linearCodeFinset L)).induce { b : Fin n → ZMod 2 | b - v ∈ L } where
  toFun a := ⟨v + a.1, by simp [a.2]⟩
  invFun b := ⟨b.1 - v, b.2⟩
  left_inv a := by apply Subtype.ext; simp
  right_inv b := by apply Subtype.ext; simp
  map_rel_iff' := by
    intro a₁ a₂
    change (collisionGraph (linearCodeFinset L)).Adj (v + a₁.1) (v + a₂.1) ↔
      (a₁ - a₂) ∈ cayleyConnSet L v
    simp only [cayleyConnSet, Set.mem_setOf_eq, collisionGraph, mem_linearCodeFinset]
    have hne_iff : v + a₁.1 ≠ v + a₂.1 ↔ (a₁ - a₂).1 ≠ 0 := by
      constructor
      · intro h h0
        apply h
        have : a₁ = a₂ := sub_eq_zero.mp (Subtype.ext h0)
        rw [this]
      · intro h heq
        apply h
        have h1 : a₁.1 = a₂.1 := add_left_cancel heq
        change a₁.1 - a₂.1 = 0
        rw [h1, sub_self]
    rw [hne_iff]
    constructor
    · rintro ⟨hne, c, hc, c', hc', hsum⟩
      refine ⟨hne, ⟨c - a₂.1, L.sub_mem hc a₂.2⟩, fun i hdi =>
        zmod2_cayley_fwd (v i) (a₁.1 i) (a₂.1 i) (c i) (c' i) (hsum i) hdi⟩
    · rintro ⟨hne, a, ha⟩
      refine ⟨hne, a.1 + a₂.1, L.add_mem a.2 a₂.2, a.1 + a₁.1, L.add_mem a.2 a₁.2, fun i => ?_⟩
      change (a.1 i + a₂.1 i).val + (v i + a₁.1 i).val =
        (a.1 i + a₁.1 i).val + (v i + a₂.1 i).val
      by_cases hdi : (a₁ - a₂).1 i = 1
      · exact zmod2_cayley_bwd (v i) (a₁.1 i) (a₂.1 i) (a.1 i) (ha i hdi) hdi
      · have hdi0 : a₁.1 i - a₂.1 i = 0 := zmod2_eq_zero_of_ne_one hdi
        rw [sub_eq_zero.mp hdi0]

/-! ### Part 3: Coordinate Reindexing and Direct Products -/

/-- Reindexing coordinates by an equivalence `e : Fin m ≃ Fin n` gives an isomorphism of
    collision graphs. -/
def collisionGraph_reindex_iso {m n : ℕ} (e : Fin m ≃ Fin n)
    (A : Finset (Fin n → ZMod 2)) :
    collisionGraph (A.image (fun x => x ∘ e)) ≃g collisionGraph A where
  toFun b := b ∘ e.symm
  invFun b := b ∘ e
  left_inv b := by funext i; simp
  right_inv b := by funext i; simp
  map_rel_iff' := by
    intro b₁ b₂
    change (collisionGraph A).Adj (b₁ ∘ e.symm) (b₂ ∘ e.symm) ↔
      (collisionGraph (A.image (fun x => x ∘ e))).Adj b₁ b₂
    simp only [collisionGraph, Finset.mem_image]
    constructor
    · rintro ⟨hne, a₁, ha₁, a₂, ha₂, hsum⟩
      refine ⟨fun h => hne (by funext j; exact congrFun h (e.symm j)),
        a₁ ∘ e, ⟨a₁, ha₁, rfl⟩, a₂ ∘ e, ⟨a₂, ha₂, rfl⟩, fun i => ?_⟩
      simpa using hsum (e i)
    · rintro ⟨hne, _, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, hsum⟩
      refine ⟨fun h => hne (by funext i; have := congrFun h (e i); simpa using this),
        a₁, ha₁, a₂, ha₂, fun j => ?_⟩
      simpa using hsum (e.symm j)

/-- Coordinatewise direct product of two binary codebooks on `Fin n₁` and `Fin n₂`
    living on `Fin (n₁ + n₂)`. -/
def codeProd {n₁ n₂ : ℕ} (A₁ : Finset (Fin n₁ → ZMod 2)) (A₂ : Finset (Fin n₂ → ZMod 2)) :
    Finset (Fin (n₁ + n₂) → ZMod 2) :=
  (A₁ ×ˢ A₂).image (fun p => Fin.append p.1 p.2)

theorem codeProd_card {n₁ n₂ : ℕ} (A₁ : Finset (Fin n₁ → ZMod 2)) (A₂ : Finset (Fin n₂ → ZMod 2)) :
    (codeProd A₁ A₂).card = A₁.card * A₂.card := by
  unfold codeProd
  rw [Finset.card_image_of_injective, Finset.card_product]
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
  have h1 : a₁ = b₁ := by
    funext i
    have := congrFun heq (Fin.castAdd n₂ i)
    simpa [Fin.append_left] using this
  have h2 : a₂ = b₂ := by
    funext j
    have := congrFun heq (Fin.natAdd n₁ j)
    simpa [Fin.append_right] using this
  exact Prod.ext h1 h2

/-- The collision graph of `A₁ × A₂` is isomorphic to the strong product `G_{A₁} ⊠ G_{A₂}`. -/
def collisionGraph_prod_iso {n₁ n₂ : ℕ}
    (A₁ : Finset (Fin n₁ → ZMod 2)) (A₂ : Finset (Fin n₂ → ZMod 2))
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) :
    strongProd (collisionGraph A₁) (collisionGraph A₂) ≃g collisionGraph (codeProd A₁ A₂) where
  toFun p := Fin.append p.1 p.2
  invFun b := (fun i => b (Fin.castAdd n₂ i), fun j => b (Fin.natAdd n₁ j))
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv b := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  map_rel_iff' := by
    rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    change (collisionGraph (codeProd A₁ A₂)).Adj (Fin.append b₁ c₁) (Fin.append b₂ c₂) ↔
      (strongProd (collisionGraph A₁) (collisionGraph A₂)).Adj (b₁, c₁) (b₂, c₂)
    simp only [strongProd, collisionGraph, codeProd, Finset.mem_image, Finset.mem_product]
    have hne_iff : Fin.append b₁ c₁ ≠ Fin.append b₂ c₂ ↔ (b₁, c₁) ≠ (b₂, c₂) := by
      constructor
      · intro h heq; exact h (by cases heq; rfl)
      · intro h heq
        apply h
        apply Prod.ext
        · funext i; have := congrFun heq (Fin.castAdd n₂ i); simpa [Fin.append_left] using this
        · funext j; have := congrFun heq (Fin.natAdd n₁ j); simpa [Fin.append_right] using this
    rw [hne_iff]
    constructor
    · rintro ⟨hne, _, ⟨⟨a₁, d₁⟩, ⟨ha₁, hd₁⟩, rfl⟩, _, ⟨⟨a₂, d₂⟩, ⟨ha₂, hd₂⟩, rfl⟩, hsum⟩
      refine ⟨hne, ?_, ?_⟩
      · by_cases hb : b₁ = b₂
        · exact Or.inl hb
        · exact Or.inr ⟨hb, a₁, ha₁, a₂, ha₂, fun i => by
            have := hsum (Fin.castAdd n₂ i); simpa [Fin.append_left] using this⟩
      · by_cases hc : c₁ = c₂
        · exact Or.inl hc
        · exact Or.inr ⟨hc, d₁, hd₁, d₂, hd₂, fun j => by
            have := hsum (Fin.natAdd n₁ j); simpa [Fin.append_right] using this⟩
    · rintro ⟨hne, hb, hc⟩
      have ha_ex : ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₁, ∀ i, (a₁ i).val + (b₁ i).val = (a₂ i).val + (b₂ i).val := by
        rcases hb with rfl | ⟨_, a₁, ha₁, a₂, ha₂, hs⟩
        · obtain ⟨a0, ha0⟩ := hA₁; exact ⟨a0, ha0, a0, ha0, fun _ => rfl⟩
        · exact ⟨a₁, ha₁, a₂, ha₂, hs⟩
      have hd_ex : ∃ d₁ ∈ A₂, ∃ d₂ ∈ A₂, ∀ j, (d₁ j).val + (c₁ j).val = (d₂ j).val + (c₂ j).val := by
        rcases hc with rfl | ⟨_, d₁, hd₁, d₂, hd₂, hs⟩
        · obtain ⟨d0, hd0⟩ := hA₂; exact ⟨d0, hd0, d0, hd0, fun _ => rfl⟩
        · exact ⟨d₁, hd₁, d₂, hd₂, hs⟩
      obtain ⟨a₁, ha₁, a₂, ha₂, hsb⟩ := ha_ex
      obtain ⟨d₁, hd₁, d₂, hd₂, hsc⟩ := hd_ex
      refine ⟨hne, Fin.append a₁ d₁, ⟨(a₁, d₁), ⟨ha₁, hd₁⟩, rfl⟩,
        Fin.append a₂ d₂, ⟨(a₂, d₂), ⟨ha₂, hd₂⟩, rfl⟩, fun k => ?_⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa [Fin.append_left] using hsb i
      · simpa [Fin.append_right] using hsc j

/-! ### Part 4: Exact Bounds for Linear Blocks of Dimension ≤ 2 -/

private theorem four_mul_two_pow_le_three_pow : ∀ s : ℕ, 4 ≤ s → 4 * 2 ^ s ≤ 3 ^ s
  | 4, _ => by norm_num
  | s + 1, hs => by
    by_cases h4 : 4 ≤ s
    · have ih := four_mul_two_pow_le_three_pow s h4
      have h1 : 4 * 2 ^ (s + 1) = 2 * (4 * 2 ^ s) := by ring
      have h2 : 3 ^ (s + 1) = 3 * 3 ^ s := by ring
      omega
    · have : s = 3 := by omega
      subst this; norm_num

private theorem sixteen_mul_two_pow_le_three_pow : ∀ s : ℕ, 7 ≤ s → 16 * 2 ^ s ≤ 3 ^ s
  | 7, _ => by norm_num
  | s + 1, hs => by
    by_cases h7 : 7 ≤ s
    · have ih := sixteen_mul_two_pow_le_three_pow s h7
      have h1 : 16 * 2 ^ (s + 1) = 2 * (16 * 2 ^ s) := by ring
      have h2 : 3 ^ (s + 1) = 3 * 3 ^ s := by ring
      omega
    · have : s = 6 := by omega
      subst this; norm_num

/-- Case 1 arithmetic: `(2 * (2^s - 1))² ≤ 6^s` for all `s ≥ 1`. -/
private theorem dim1_arith (s : ℕ) (hs : 1 ≤ s) : (2 * (2 ^ s - 1)) ^ 2 ≤ 6 ^ s := by
  by_cases h4 : 4 ≤ s
  · have h1 := four_mul_two_pow_le_three_pow s h4
    have h2 : (2 * (2 ^ s - 1)) ^ 2 ≤ (2 * 2 ^ s) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) 2
    have h3 : (2 * 2 ^ s) ^ 2 = (4 * 2 ^ s) * 2 ^ s := by ring
    have h4' : 6 ^ s = 3 ^ s * 2 ^ s := by rw [← mul_pow]; rfl
    rw [h3] at h2; rw [h4']
    exact le_trans h2 (Nat.mul_le_mul_right (2 ^ s) h1)
  · interval_cases s <;> norm_num

/-- Case 2 arithmetic (all 7 positive partitions for `s ∈ {3, 4, 5, 6}`):
    `(4 * 2^(a+b+c) + 24 - 8 * (2^a + 2^b + 2^c))² ≤ 6^(a+b+c)`. -/
private theorem dim2_small_arith (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hs : a + b + c ≤ 6) :
    (4 * 2 ^ (a + b + c) + 24 - 8 * (2 ^ a + 2 ^ b + 2 ^ c)) ^ 2 ≤ 6 ^ (a + b + c) := by
  have ha' : a ≤ 4 := by omega
  have hb' : b ≤ 4 := by omega
  have hc' : c ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

/-- Helper: splitting `L` along a partition of coordinates `Fin (s₁ + s₂) ≃ Fin s` when `L`
    is a direct product of its restrictions to the two parts. -/
private theorem clique_cover_of_split {s s₁ s₂ : ℕ}
    (L : Submodule (ZMod 2) (Fin s → ZMod 2))
    (e : Fin (s₁ + s₂) ≃ Fin s)
    (L₁ : Submodule (ZMod 2) (Fin s₁ → ZMod 2))
    (L₂ : Submodule (ZMod 2) (Fin s₂ → ZMod 2))
    (hSplit : ∀ x : Fin (s₁ + s₂) → ZMod 2,
      (x ∘ e.symm) ∈ L ↔
      (fun i : Fin s₁ => x (Fin.castAdd s₂ i)) ∈ L₁ ∧
      (fun j : Fin s₂ => x (Fin.natAdd s₁ j)) ∈ L₂)
    {k₁ k₂ : ℕ}
    (hCov₁ : HasCliqueCover (collisionGraph (linearCodeFinset L₁)) k₁)
    (hCov₂ : HasCliqueCover (collisionGraph (linearCodeFinset L₂)) k₂) :
    HasCliqueCover (collisionGraph (linearCodeFinset L)) (k₁ * k₂) ∧
    (linearCodeFinset L).card = (linearCodeFinset L₁).card * (linearCodeFinset L₂).card := by
  have hImg : (linearCodeFinset L).image (fun x => x ∘ e) =
      codeProd (linearCodeFinset L₁) (linearCodeFinset L₂) := by
    ext x
    simp only [Finset.mem_image, codeProd, Finset.mem_product, mem_linearCodeFinset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : ((y ∘ e) ∘ e.symm) ∈ L := by simpa [Function.comp_assoc] using hy
      obtain ⟨h1, h2⟩ := (hSplit (y ∘ e)).mp hy'
      refine ⟨(fun i => (y ∘ e) (Fin.castAdd s₂ i), fun j => (y ∘ e) (Fin.natAdd s₁ j)),
        ⟨h1, h2⟩, ?_⟩
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    · rintro ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, rfl⟩
      refine ⟨(Fin.append a₁ a₂) ∘ e.symm, ?_, ?_⟩
      · rw [hSplit]
        exact ⟨by simpa [Fin.append_left] using ha₁, by simpa [Fin.append_right] using ha₂⟩
      · funext k; simp
  have hL₁_ne : (linearCodeFinset L₁).Nonempty := ⟨0, mem_linearCodeFinset.mpr L₁.zero_mem⟩
  have hL₂_ne : (linearCodeFinset L₂).Nonempty := ⟨0, mem_linearCodeFinset.mpr L₂.zero_mem⟩
  have hProdCov : HasCliqueCover (collisionGraph (codeProd (linearCodeFinset L₁) (linearCodeFinset L₂)))
      (k₁ * k₂) :=
    hasCliqueCover_of_iso (collisionGraph_prod_iso _ _ hL₁_ne hL₂_ne)
      (hasCliqueCover_strongProd hCov₁ hCov₂)
  rw [← hImg] at hProdCov
  have hCovL : HasCliqueCover (collisionGraph (linearCodeFinset L)) (k₁ * k₂) :=
    hasCliqueCover_of_iso (collisionGraph_reindex_iso e (linearCodeFinset L)) hProdCov
  have hCardL : (linearCodeFinset L).card = (linearCodeFinset L₁).card * (linearCodeFinset L₂).card := by
    have hInj : Function.Injective (fun x : Fin s → ZMod 2 => x ∘ e) := fun x y h => by
      funext i; have := congrFun h (e.symm i); simpa using this
    rw [← Finset.card_image_of_injective _ hInj, hImg, codeProd_card]
  exact ⟨hCovL, hCardL⟩

/-- Helper: cardinality of a `k`-dimensional subspace of `𝔽₂^s` is `2^k`. -/
private theorem card_linearCodeFinset_eq_two_pow {s : ℕ}
    (L : Submodule (ZMod 2) (Fin s → ZMod 2)) :
    (linearCodeFinset L).card = 2 ^ Module.finrank (ZMod 2) L := by
  rw [linearCodeFinset_card]
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := L)
  simpa [ZMod.card] using h

set_option maxHeartbeats 800000 in
/-- Exact clique-cover bound for a single binary linear block `L ≤ 𝔽₂^s` of dimension `≤ 2`:
    `∃ k, HasCliqueCover G_L k ∧ (|L| · k)² ≤ 6^s`. -/
theorem linear_block_clique_cover :
    ∀ (s : ℕ) (L : Submodule (ZMod 2) (Fin s → ZMod 2)),
      Module.finrank (ZMod 2) L ≤ 2 →
      ∃ k : ℕ, HasCliqueCover (collisionGraph (linearCodeFinset L)) k ∧
        ((linearCodeFinset L).card * k) ^ 2 ≤ 6 ^ s := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro L hdim
    -- Step 1: check if L has a zero coordinate
    by_cases hzero : ∃ i0 : Fin s, ∀ a ∈ L, a i0 = 0
    · obtain ⟨i0, hi0⟩ := hzero
      have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact i0.elim0)
      set s' := s - 1
      have hcard_compl : Fintype.card {i : Fin s // i ≠ i0} = s' := by
        have h1 : Fintype.card {i : Fin s // i ≠ i0} = (Finset.univ.erase i0).card := by
          rw [Fintype.card_of_subtype (Finset.univ.erase i0)]
          intro x; simp
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
      let eCompl : Fin s' ≃ {i : Fin s // i ≠ i0} := (Fintype.equivFinOfCardEq hcard_compl).symm
      let e0 : Fin 1 ⊕ Fin s' ≃ Fin s :=
        { toFun := fun x => match x with
            | Sum.inl _ => i0
            | Sum.inr j => (eCompl j).1
          invFun := fun i => if h : i = i0 then Sum.inl 0 else Sum.inr (eCompl.symm ⟨i, h⟩)
          left_inv := fun x => by
            cases x with
            | inl u => fin_cases u; simp
            | inr j => simp [(eCompl j).2]
          right_inv := fun i => by
            by_cases h : i = i0 <;> simp [h] }
      let e : Fin (1 + s') ≃ Fin s := finSumFinEquiv.symm.trans e0
      have he0 : e (Fin.castAdd s' 0) = i0 := by
        simp [e, e0]
      let proj : (Fin s → ZMod 2) →ₗ[ZMod 2] (Fin s' → ZMod 2) :=
        { toFun := fun x j => x (e (Fin.natAdd 1 j))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let L₂ : Submodule (ZMod 2) (Fin s' → ZMod 2) := L.map proj
      have hdim₂ : Module.finrank (ZMod 2) L₂ ≤ 2 :=
        le_trans (Submodule.finrank_map_le proj L) hdim
      obtain ⟨k₂, hCov₂, hBd₂⟩ := ih s' (by omega) L₂ hdim₂
      have hCov₁ : HasCliqueCover (collisionGraph (linearCodeFinset (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)))) 2 := by
        have := hasCliqueCover_card (collisionGraph (linearCodeFinset (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))))
        simpa [ZMod.card] using this
      have hSplit : ∀ x : Fin (1 + s') → ZMod 2,
          (x ∘ e.symm) ∈ L ↔
          (fun i : Fin 1 => x (Fin.castAdd s' i)) ∈ (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) ∧
          (fun j : Fin s' => x (Fin.natAdd 1 j)) ∈ L₂ := by
        intro x
        constructor
        · intro hx
          refine ⟨?_, ⟨x ∘ e.symm, hx, by funext j; simp [proj]⟩⟩
          rw [Submodule.mem_bot]
          funext i; fin_cases i
          have h0 := hi0 (x ∘ e.symm) hx
          have hidx : e.symm i0 = Fin.castAdd s' 0 := e.symm_apply_eq.mpr he0.symm
          simpa [Function.comp_apply, hidx] using h0
        · rintro ⟨h1, ⟨a, ha, ha_eq⟩⟩
          rw [Submodule.mem_bot] at h1
          have hxeq : x ∘ e.symm = a := by
            funext k
            have hk : k = e (e.symm k) := (e.apply_symm_apply k).symm
            rw [hk]
            refine Fin.addCases (fun i => ?_) (fun j => ?_) (e.symm k)
            · fin_cases i
              have hxi : x (Fin.castAdd s' 0) = 0 := congrFun h1 0
              have hai : a i0 = 0 := hi0 a ha
              simp only [Function.comp_apply, Equiv.symm_apply_apply]
              show x (Fin.castAdd s' 0) = a (e (Fin.castAdd s' 0))
              rw [he0, hai, hxi]
            · have := congrFun ha_eq j
              simpa [proj] using this.symm
          rwa [hxeq]
      obtain ⟨hCov, hCard⟩ := clique_cover_of_split L e ⊥ L₂ hSplit hCov₁ hCov₂
      refine ⟨2 * k₂, hCov, ?_⟩
      have hC1 : (linearCodeFinset (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))).card = 1 := by
        rw [card_linearCodeFinset_eq_two_pow, finrank_bot, pow_zero]
      rw [hCard, hC1, one_mul]
      calc ((linearCodeFinset L₂).card * (2 * k₂)) ^ 2
          = 4 * ((linearCodeFinset L₂).card * k₂) ^ 2 := by ring
        _ ≤ 4 * 6 ^ s' := Nat.mul_le_mul_left 4 hBd₂
        _ ≤ 6 * 6 ^ s' := Nat.mul_le_mul_right (6 ^ s') (by decide)
        _ = 6 ^ s := by rw [← pow_succ', show s' + 1 = s by omega]
    · -- No zero coordinates
      push Not at hzero
      have hdim_cases : Module.finrank (ZMod 2) L = 0 ∨ Module.finrank (ZMod 2) L = 1 ∨
          Module.finrank (ZMod 2) L = 2 := by omega
      rcases hdim_cases with h0 | h1 | h2
      · -- dim = 0 and no zero coordinates → s = 0
        have hs0 : s = 0 := by
          by_contra hne
          have hpos : 0 < s := Nat.pos_of_ne_zero hne
          obtain ⟨a, ha, hane⟩ := hzero ⟨0, hpos⟩
          have hLbot : L = ⊥ := Submodule.finrank_eq_zero.mp h0
          rw [hLbot, Submodule.mem_bot] at ha
          exact hane (by rw [ha]; rfl)
        subst hs0
        refine ⟨1, ?_, ?_⟩
        · have := hasCliqueCover_card (collisionGraph (linearCodeFinset L))
          simpa using this
        · rw [card_linearCodeFinset_eq_two_pow, h0]; norm_num
      · -- dim = 1 and no zero coordinates → L = {0, 1^s}, s ≥ 1, k = 2^s - 1
        have hs1 : 1 ≤ s := by
          by_contra hlt
          have hs0 : s = 0 := by omega
          subst hs0
          have hle0 : Module.finrank (ZMod 2) L ≤ Module.finrank (ZMod 2) (Fin 0 → ZMod 2) :=
            Submodule.finrank_le L
          rw [Module.finrank_fin_fun] at hle0
          omega
        have hCardL : (linearCodeFinset L).card = 2 := by
          rw [card_linearCodeFinset_eq_two_pow, h1]; norm_num
        have hOnes : (fun _ : Fin s => (1 : ZMod 2)) ∈ L := by
          have hne_bot : L ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at h1; omega
          obtain ⟨w, hwL, hw0⟩ : ∃ w ∈ L, w ≠ 0 := by
            by_contra hall; push Not at hall
            exact hne_bot (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot (R := ZMod 2)).mpr (hall x hx))
          have hL_eq : ∀ a ∈ L, a = 0 ∨ a = w := by
            intro a ha
            have hsub : ({0, w} : Finset (Fin s → ZMod 2)) ⊆ linearCodeFinset L := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [mem_linearCodeFinset]
              rcases hx with rfl | rfl
              · exact L.zero_mem
              · exact hwL
            have h2c : ({0, w} : Finset (Fin s → ZMod 2)).card = 2 :=
              Finset.card_pair (Ne.symm hw0)
            have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hCardL, h2c])
            have ha' : a ∈ ({0, w} : Finset (Fin s → ZMod 2)) := hEq ▸ mem_linearCodeFinset.mpr ha
            simpa using ha'
          have hw_ones : w = fun _ => 1 := by
            funext i
            obtain ⟨a, haL, hai⟩ := hzero i
            rcases hL_eq a haL with rfl | rfl
            · exact absurd rfl hai
            · exact zmod2_eq_one_of_ne_zero hai
          rwa [← hw_ones]
        set ones : Fin s → ZMod 2 := fun _ => 1
        have h0_ne_ones : (0 : Fin s → ZMod 2) ≠ ones := by
          intro h
          have := congrFun h ⟨0, hs1⟩
          simp [ones] at this
        have hAdj01 : (collisionGraph (linearCodeFinset L)).Adj 0 ones := by
          refine ⟨h0_ne_ones, ones, mem_linearCodeFinset.mpr hOnes,
            0, mem_linearCodeFinset.mpr L.zero_mem, fun i => ?_⟩
          simp [ones]
        let S_rest : Finset (Fin s → ZMod 2) := Finset.univ.erase ones
        have hS_card : S_rest.card = 2 ^ s - 1 := by
          simp [S_rest, Finset.card_erase_of_mem, ZMod.card]
        let eS : {x // x ∈ S_rest} ≃ Fin (2 ^ s - 1) :=
          Fintype.equivFinOfCardEq (by simp [hS_card])
        have h0_mem : (0 : Fin s → ZMod 2) ∈ S_rest := by
          simp [S_rest, h0_ne_ones]
        let f : (Fin s → ZMod 2) → Fin (2 ^ s - 1) :=
          fun x => if h : x = ones then eS ⟨0, h0_mem⟩ else eS ⟨x, Finset.mem_erase.mpr ⟨h, Finset.mem_univ x⟩⟩
        refine ⟨2 ^ s - 1, ⟨f, fun u v hfeq hne => ?_⟩, ?_⟩
        · dsimp only [f] at hfeq
          by_cases hu : u = ones <;> by_cases hv : v = ones
          · exact absurd (hu.trans hv.symm) hne
          · rw [dif_pos hu, dif_neg hv] at hfeq
            have h0v : (0 : Fin s → ZMod 2) = v := congrArg Subtype.val (eS.injective hfeq)
            subst hu; subst h0v
            exact ((collisionGraph (linearCodeFinset L)).adj_comm _ _).mp hAdj01
          · rw [dif_neg hu, dif_pos hv] at hfeq
            have hu0 : u = (0 : Fin s → ZMod 2) := congrArg Subtype.val (eS.injective hfeq)
            subst hu0; subst hv
            exact hAdj01
          · rw [dif_neg hu, dif_neg hv] at hfeq
            exact absurd (congrArg Subtype.val (eS.injective hfeq)) hne
        · rw [hCardL]
          exact dim1_arith s hs1
      · -- dim = 2 and no zero coordinates
        have hCardL : (linearCodeFinset L).card = 4 := by
          rw [card_linearCodeFinset_eq_two_pow, h2]; norm_num
        by_cases hs7 : 7 ≤ s
        · refine ⟨2 ^ s, ?_, ?_⟩
          · have := hasCliqueCover_card (collisionGraph (linearCodeFinset L))
            simpa [ZMod.card] using this
          · rw [hCardL]
            have h1 := sixteen_mul_two_pow_le_three_pow s hs7
            have h2' : (4 * 2 ^ s) ^ 2 = (16 * 2 ^ s) * 2 ^ s := by ring
            have h3' : 6 ^ s = 3 ^ s * 2 ^ s := by rw [← mul_pow]; rfl
            rw [h2', h3']
            exact Nat.mul_le_mul_right (2 ^ s) h1
        · -- s ≤ 6: pick a basis (e₁, e₂) of L
          let bL : Module.Basis (Fin 2) (ZMod 2) L :=
            (Module.finBasis (ZMod 2) L).reindex (finCongr h2)
          set e₁ : Fin s → ZMod 2 := (bL 0).1
          set e₂ : Fin s → ZMod 2 := (bL 1).1
          have he₁L : e₁ ∈ L := (bL 0).2
          have he₂L : e₂ ∈ L := (bL 1).2
          have hL_span : ∀ a ∈ L, a = 0 ∨ a = e₁ ∨ a = e₂ ∨ a = e₁ + e₂ := by
            intro a ha
            let r := bL.repr ⟨a, ha⟩
            have hlin : (⟨a, ha⟩ : L) = r 0 • bL 0 + r 1 • bL 1 := by
              have := bL.sum_repr ⟨a, ha⟩
              rw [Fin.sum_univ_two] at this
              exact this.symm
            have hval : a = r 0 • e₁ + r 1 • e₂ := congrArg Subtype.val hlin
            rcases zmod2_eq_zero_or_one (r 0) with hr0 | hr0 <;>
            rcases zmod2_eq_zero_or_one (r 1) with hr1 | hr1
            · left; simpa [hr0, hr1] using hval
            · right; right; left; simpa [hr0, hr1] using hval
            · right; left; simpa [hr0, hr1] using hval
            · right; right; right; simpa [hr0, hr1] using hval
          let I₁ : Finset (Fin s) := Finset.univ.filter (fun i => e₁ i = 1 ∧ e₂ i = 0)
          let I₂ : Finset (Fin s) := Finset.univ.filter (fun i => e₁ i = 0 ∧ e₂ i = 1)
          let I₃ : Finset (Fin s) := Finset.univ.filter (fun i => e₁ i = 1 ∧ e₂ i = 1)
          have hPart : ∀ i : Fin s, i ∈ I₁ ∨ i ∈ I₂ ∨ i ∈ I₃ := by
            intro i
            simp only [I₁, I₂, I₃, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases zmod2_eq_zero_or_one (e₁ i) with h1i | h1i <;>
            rcases zmod2_eq_zero_or_one (e₂ i) with h2i | h2i
            · exfalso
              obtain ⟨a, haL, hai⟩ := hzero i
              rcases hL_span a haL with rfl | rfl | rfl | rfl
              · exact hai rfl
              · exact hai h1i
              · exact hai h2i
              · exact hai (by simp [h1i, h2i])
            · right; left; exact ⟨h1i, h2i⟩
            · left; exact ⟨h1i, h2i⟩
            · right; right; exact ⟨h1i, h2i⟩
          -- Helper when two generators have disjoint supports
          have hSplit_of_disj : ∀ (w₁ w₂ : Fin s → ZMod 2) (hw₁ : w₁ ∈ L) (hw₂ : w₂ ∈ L)
              (hspan : ∀ a ∈ L, a = 0 ∨ a = w₁ ∨ a = w₂ ∨ a = w₁ + w₂)
              (hdisj : ∀ i, ¬ (w₁ i = 1 ∧ w₂ i = 1))
              (hne1 : w₁ ≠ 0) (hne2 : w₂ ≠ 0),
              ∃ k : ℕ, HasCliqueCover (collisionGraph (linearCodeFinset L)) k ∧
                ((linearCodeFinset L).card * k) ^ 2 ≤ 6 ^ s := by
            intro w₁ w₂ hw₁ hw₂ hspan hdisj hne1 hne2
            let S₁ : Finset (Fin s) := Finset.univ.filter (fun i => w₁ i = 1)
            let S₂ : Finset (Fin s) := Finset.univ.filter (fun i => w₂ i = 1)
            have hS1_ne : S₁.Nonempty := by
              by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
              apply hne1; funext i
              have hi : i ∉ S₁ := he ▸ Finset.notMem_empty i
              simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact zmod2_eq_zero_of_ne_one hi
            have hS2_ne : S₂.Nonempty := by
              by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
              apply hne2; funext i
              have hi : i ∉ S₂ := he ▸ Finset.notMem_empty i
              simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact zmod2_eq_zero_of_ne_one hi
            have hDisjS : Disjoint S₁ S₂ := by
              rw [Finset.disjoint_left]
              intro i h1i h2i
              simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1i h2i
              exact hdisj i ⟨h1i, h2i⟩
            have hUnionS : S₁ ∪ S₂ = Finset.univ := by
              ext i; simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ,
                true_and, iff_true]
              by_contra hboth; push Not at hboth
              have hw10 : w₁ i = 0 := zmod2_eq_zero_of_ne_one hboth.1
              have hw20 : w₂ i = 0 := zmod2_eq_zero_of_ne_one hboth.2
              obtain ⟨a, haL, hai⟩ := hzero i
              rcases hspan a haL with rfl | rfl | rfl | rfl
              · exact hai rfl
              · exact hai hw10
              · exact hai hw20
              · exact hai (by simp [hw10, hw20])
            set s₁ := S₁.card
            set s₂ := S₂.card
            have hs_sum : s₁ + s₂ = s := by
              have := Finset.card_union_of_disjoint hDisjS
              rw [hUnionS, Finset.card_univ, Fintype.card_fin] at this
              omega
            have hs1_lt : s₁ < s := by have := hS2_ne.card_pos; omega
            have hs2_lt : s₂ < s := by have := hS1_ne.card_pos; omega
            let e1 : Fin s₁ ≃ {i // i ∈ S₁} := (Fintype.equivFinOfCardEq (by simp [s₁])).symm
            let e2 : Fin s₂ ≃ {i // i ∈ S₂} := (Fintype.equivFinOfCardEq (by simp [s₂])).symm
            let eSum : Fin s₁ ⊕ Fin s₂ ≃ Fin s :=
              { toFun := fun x => match x with
                  | Sum.inl i => (e1 i).1
                  | Sum.inr j => (e2 j).1
                invFun := fun i => if h : i ∈ S₁ then Sum.inl (e1.symm ⟨i, h⟩)
                  else Sum.inr (e2.symm ⟨i, by
                    have : i ∈ S₁ ∪ S₂ := hUnionS ▸ Finset.mem_univ i
                    exact (Finset.mem_union.mp this).resolve_left h⟩)
                left_inv := fun x => by
                  cases x with
                  | inl i => simp [(e1 i).2]
                  | inr j =>
                    have hnot : (e2 j).1 ∉ S₁ := Finset.disjoint_right.mp hDisjS (e2 j).2
                    simp [hnot]
                right_inv := fun i => by
                  by_cases h : i ∈ S₁ <;> simp [h] }
            let e : Fin (s₁ + s₂) ≃ Fin s := finSumFinEquiv.symm.trans eSum
            let L₁ : Submodule (ZMod 2) (Fin s₁ → ZMod 2) :=
              Submodule.span (ZMod 2) {fun _ => (1 : ZMod 2)}
            let L₂ : Submodule (ZMod 2) (Fin s₂ → ZMod 2) :=
              Submodule.span (ZMod 2) {fun _ => (1 : ZMod 2)}
            have hdim1 : Module.finrank (ZMod 2) L₁ ≤ 2 := by
              by_cases h0 : (fun _ : Fin s₁ => (1 : ZMod 2)) = 0
              · rw [show L₁ = ⊥ by simp [L₁, h0], finrank_bot]; omega
              · rw [finrank_span_singleton h0]; omega
            have hdim2 : Module.finrank (ZMod 2) L₂ ≤ 2 := by
              by_cases h0 : (fun _ : Fin s₂ => (1 : ZMod 2)) = 0
              · rw [show L₂ = ⊥ by simp [L₂, h0], finrank_bot]; omega
              · rw [finrank_span_singleton h0]; omega
            obtain ⟨k₁, hCov₁, hBd₁⟩ := ih s₁ hs1_lt L₁ hdim1
            obtain ⟨k₂, hCov₂, hBd₂⟩ := ih s₂ hs2_lt L₂ hdim2
            have hmemL1 : ∀ y : Fin s₁ → ZMod 2, y ∈ L₁ ↔ y = 0 ∨ y = fun _ => 1 := by
              intro y
              rw [Submodule.mem_span_singleton]
              constructor
              · rintro ⟨c, rfl⟩
                rcases zmod2_eq_zero_or_one c with rfl | rfl
                · left; ext; simp
                · right; ext; simp
              · rintro (rfl | rfl)
                · exact ⟨0, by ext; simp⟩
                · exact ⟨1, by ext; simp⟩
            have hmemL2 : ∀ y : Fin s₂ → ZMod 2, y ∈ L₂ ↔ y = 0 ∨ y = fun _ => 1 := by
              intro y
              rw [Submodule.mem_span_singleton]
              constructor
              · rintro ⟨c, rfl⟩
                rcases zmod2_eq_zero_or_one c with rfl | rfl
                · left; ext; simp
                · right; ext; simp
              · rintro (rfl | rfl)
                · exact ⟨0, by ext; simp⟩
                · exact ⟨1, by ext; simp⟩
            have hSplit : ∀ x : Fin (s₁ + s₂) → ZMod 2,
                (x ∘ e.symm) ∈ L ↔
                (fun i : Fin s₁ => x (Fin.castAdd s₂ i)) ∈ L₁ ∧
                (fun j : Fin s₂ => x (Fin.natAdd s₁ j)) ∈ L₂ := by
              intro x
              rw [hmemL1, hmemL2]
              have hw1_on : ∀ i : Fin s₁, w₁ (e (Fin.castAdd s₂ i)) = 1 := fun i => by
                have hmem := (e1 i).2
                simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                simpa [e, eSum] using hmem
              have hw1_off : ∀ j : Fin s₂, w₁ (e (Fin.natAdd s₁ j)) = 0 := fun j => by
                have hmem := (e2 j).2
                have hnot : (e2 j).1 ∉ S₁ := Finset.disjoint_right.mp hDisjS hmem
                simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
                simpa [e, eSum] using zmod2_eq_zero_of_ne_one hnot
              have hw2_on : ∀ j : Fin s₂, w₂ (e (Fin.natAdd s₁ j)) = 1 := fun j => by
                have hmem := (e2 j).2
                simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                simpa [e, eSum] using hmem
              have hw2_off : ∀ i : Fin s₁, w₂ (e (Fin.castAdd s₂ i)) = 0 := fun i => by
                have hmem := (e1 i).2
                have hnot : (e1 i).1 ∉ S₂ := Finset.disjoint_left.mp hDisjS hmem
                simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
                simpa [e, eSum] using zmod2_eq_zero_of_ne_one hnot
              constructor
              · intro hx
                rcases hspan (x ∘ e.symm) hx with heq | heq | heq | heq
                · exact ⟨Or.inl (funext fun i => by
                    have := congrFun heq (e (Fin.castAdd s₂ i)); simpa using this),
                    Or.inl (funext fun j => by
                    have := congrFun heq (e (Fin.natAdd s₁ j)); simpa using this)⟩
                · exact ⟨Or.inr (funext fun i => by
                    have := congrFun heq (e (Fin.castAdd s₂ i)); simp [hw1_on] at this; exact this),
                    Or.inl (funext fun j => by
                    have := congrFun heq (e (Fin.natAdd s₁ j)); simp [hw1_off] at this; exact this)⟩
                · exact ⟨Or.inl (funext fun i => by
                    have := congrFun heq (e (Fin.castAdd s₂ i)); simp [hw2_off] at this; exact this),
                    Or.inr (funext fun j => by
                    have := congrFun heq (e (Fin.natAdd s₁ j)); simp [hw2_on] at this; exact this)⟩
                · exact ⟨Or.inr (funext fun i => by
                    have := congrFun heq (e (Fin.castAdd s₂ i)); simp [hw1_on, hw2_off] at this; exact this),
                    Or.inr (funext fun j => by
                    have := congrFun heq (e (Fin.natAdd s₁ j)); simp [hw1_off, hw2_on] at this; exact this)⟩
              · rintro ⟨h1x, h2x⟩
                have heq_of : ∀ y : Fin s → ZMod 2,
                    (∀ i : Fin s₁, x (Fin.castAdd s₂ i) = y (e (Fin.castAdd s₂ i))) →
                    (∀ j : Fin s₂, x (Fin.natAdd s₁ j) = y (e (Fin.natAdd s₁ j))) →
                    x ∘ e.symm = y := by
                  intro y hy1 hy2
                  funext k
                  have hk : k = e (e.symm k) := (e.apply_symm_apply k).symm
                  rw [hk]; simp only [Function.comp_apply, Equiv.symm_apply_apply]
                  exact Fin.addCases hy1 hy2 (e.symm k)
                rcases h1x with h1x | h1x <;> rcases h2x with h2x | h2x
                · rw [heq_of 0 (fun i => congrFun h1x i) (fun j => congrFun h2x j)]; exact L.zero_mem
                · rw [heq_of w₂ (fun i => by rw [hw2_off]; exact congrFun h1x i)
                    (fun j => by rw [hw2_on]; exact congrFun h2x j)]; exact hw₂
                · rw [heq_of w₁ (fun i => by rw [hw1_on]; exact congrFun h1x i)
                    (fun j => by rw [hw1_off]; exact congrFun h2x j)]; exact hw₁
                · rw [heq_of (w₁ + w₂) (fun i => by simp [hw1_on, hw2_off]; exact congrFun h1x i)
                    (fun j => by simp [hw1_off, hw2_on]; exact congrFun h2x j)]
                  exact L.add_mem hw₁ hw₂
            obtain ⟨hCov, hCard⟩ := clique_cover_of_split L e L₁ L₂ hSplit hCov₁ hCov₂
            refine ⟨k₁ * k₂, hCov, ?_⟩
            rw [hCard]
            calc ((linearCodeFinset L₁).card * (linearCodeFinset L₂).card * (k₁ * k₂)) ^ 2
                = ((linearCodeFinset L₁).card * k₁) ^ 2 * ((linearCodeFinset L₂).card * k₂) ^ 2 := by ring
              _ ≤ 6 ^ s₁ * 6 ^ s₂ := Nat.mul_le_mul hBd₁ hBd₂
              _ = 6 ^ s := by rw [← pow_add, hs_sum]
          have he₁_ne0 : e₁ ≠ 0 := fun h => bL.ne_zero 0 (Subtype.ext h)
          have he₂_ne0 : e₂ ≠ 0 := fun h => bL.ne_zero 1 (Subtype.ext h)
          have he₁₂_ne0 : e₁ + e₂ ≠ 0 := by
            intro h
            have h01 : bL 0 = bL 1 := by
              apply Subtype.ext; funext i
              have hi := congrFun h i
              change e₁ i + e₂ i = 0 at hi
              rcases zmod2_eq_zero_or_one (e₁ i) with h1i | h1i <;>
              rcases zmod2_eq_zero_or_one (e₂ i) with h2i | h2i
              · change e₁ i = e₂ i; rw [h1i, h2i]
              · rw [h1i, h2i] at hi; exact absurd hi (by decide)
              · rw [h1i, h2i] at hi; exact absurd hi (by decide)
              · change e₁ i = e₂ i; rw [h1i, h2i]
            exact absurd (bL.injective h01) (by decide)
          by_cases hI3 : I₃ = ∅
          · exact hSplit_of_disj e₁ e₂ he₁L he₂L hL_span (fun i ⟨h1, h2⟩ => by
              have : i ∈ I₃ := by simp [I₃, h1, h2]
              rw [hI3] at this; exact Finset.notMem_empty i this) he₁_ne0 he₂_ne0
          · by_cases hI1 : I₁ = ∅
            · exact hSplit_of_disj e₁ (e₁ + e₂) he₁L (L.add_mem he₁L he₂L) (fun a ha => by
                rcases hL_span a ha with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · right; right; right
                  funext i; change e₂ i = e₁ i + (e₁ i + e₂ i)
                  rw [← add_assoc, zmod2_add_self, zero_add]
                · exact Or.inr (Or.inr (Or.inl rfl)))
                (fun i ⟨h1, h12⟩ => by
                  have h20 : e₂ i = 0 := by
                    change e₁ i + e₂ i = 1 at h12
                    rcases zmod2_eq_zero_or_one (e₂ i) with h2i | h2i
                    · exact h2i
                    · rw [h1, h2i] at h12; exact absurd h12 (by decide)
                  have : i ∈ I₁ := by simp [I₁, h1, h20]
                  rw [hI1] at this; exact Finset.notMem_empty i this) he₁_ne0 he₁₂_ne0
            · by_cases hI2 : I₂ = ∅
              · exact hSplit_of_disj (e₁ + e₂) e₂ (L.add_mem he₁L he₂L) he₂L (fun a ha => by
                  rcases hL_span a ha with rfl | rfl | rfl | rfl
                  · exact Or.inl rfl
                  · right; right; right
                    funext i; change e₁ i = (e₁ i + e₂ i) + e₂ i
                    rw [add_assoc, zmod2_add_self, add_zero]
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inl rfl))
                  (fun i ⟨h12, h2⟩ => by
                    have h10 : e₁ i = 0 := by
                      change e₁ i + e₂ i = 1 at h12
                      rcases zmod2_eq_zero_or_one (e₁ i) with h1i | h1i
                      · exact h1i
                      · rw [h1i, h2] at h12; exact absurd h12 (by decide)
                    have : i ∈ I₂ := by simp [I₂, h10, h2]
                    rw [hI2] at this; exact Finset.notMem_empty i this) he₁₂_ne0 he₂_ne0
              · -- All three parts I₁, I₂, I₃ are nonempty, and s ≤ 6
                have hI1_ne : I₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI1
                have hI2_ne : I₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI2
                have hI3_ne : I₃.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI3
                have hI1_pos : 1 ≤ I₁.card := Finset.card_pos.mpr hI1_ne
                have hI2_pos : 1 ≤ I₂.card := Finset.card_pos.mpr hI2_ne
                have hI3_pos : 1 ≤ I₃.card := Finset.card_pos.mpr hI3_ne
                have hDisj12 : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun i h1 h2 => by
                  simp only [I₁, I₂, Finset.mem_filter] at h1 h2; rw [h1.2.1] at h2; exact absurd h2.2.1 (by decide)
                have hDisj13 : Disjoint I₁ I₃ := Finset.disjoint_left.mpr fun i h1 h3 => by
                  simp only [I₁, I₃, Finset.mem_filter] at h1 h3; rw [h1.2.2] at h3; exact absurd h3.2.2 (by decide)
                have hDisj23 : Disjoint I₂ I₃ := Finset.disjoint_left.mpr fun i h2 h3 => by
                  simp only [I₂, I₃, Finset.mem_filter] at h2 h3; rw [h2.2.1] at h3; exact absurd h3.2.1 (by decide)
                have hUnion123 : I₁ ∪ I₂ ∪ I₃ = Finset.univ := by
                  ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
                  rcases hPart i with h | h | h
                  · exact Or.inl (Or.inl h)
                  · exact Or.inl (Or.inr h)
                  · exact Or.inr h
                have hs_abc : I₁.card + I₂.card + I₃.card = s := by
                  have h12 := Finset.card_union_of_disjoint hDisj12
                  have h123 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDisj13, hDisj23⟩)
                  rw [hUnion123, Finset.card_univ, Fintype.card_fin] at h123
                  omega
                let isConstOn (S : Finset (Fin s)) (v : Fin s → ZMod 2) : Prop :=
                  ∀ i ∈ S, ∀ j ∈ S, v i = v j
                have hConst_inv : ∀ (S : Finset (Fin s)),
                    (S = I₁ ∨ S = I₂ ∨ S = I₃) →
                    ∀ (v a : Fin s → ZMod 2), a ∈ L →
                    (isConstOn S (v + a) ↔ isConstOn S v) := by
                  intro S hS v a ha
                  have ha_const : ∀ i ∈ S, ∀ j ∈ S, a i = a j := by
                    intro i hi j hj
                    rcases hL_span a ha with rfl | rfl | rfl | rfl
                    · rfl
                    · rcases hS with rfl | rfl | rfl
                      · simp only [I₁, Finset.mem_filter] at hi hj; rw [hi.2.1, hj.2.1]
                      · simp only [I₂, Finset.mem_filter] at hi hj; rw [hi.2.1, hj.2.1]
                      · simp only [I₃, Finset.mem_filter] at hi hj; rw [hi.2.1, hj.2.1]
                    · rcases hS with rfl | rfl | rfl
                      · simp only [I₁, Finset.mem_filter] at hi hj; rw [hi.2.2, hj.2.2]
                      · simp only [I₂, Finset.mem_filter] at hi hj; rw [hi.2.2, hj.2.2]
                      · simp only [I₃, Finset.mem_filter] at hi hj; rw [hi.2.2, hj.2.2]
                    · rcases hS with rfl | rfl | rfl
                      · simp only [I₁, Finset.mem_filter] at hi hj
                        change e₁ i + e₂ i = e₁ j + e₂ j; rw [hi.2.1, hi.2.2, hj.2.1, hj.2.2]
                      · simp only [I₂, Finset.mem_filter] at hi hj
                        change e₁ i + e₂ i = e₁ j + e₂ j; rw [hi.2.1, hi.2.2, hj.2.1, hj.2.2]
                      · simp only [I₃, Finset.mem_filter] at hi hj
                        change e₁ i + e₂ i = e₁ j + e₂ j; rw [hi.2.1, hi.2.2, hj.2.1, hj.2.2]
                  constructor <;> intro hv i hi j hj
                  · have h1 := hv i hi j hj
                    change v i + a i = v j + a j at h1
                    rw [ha_const i hi j hj] at h1
                    exact add_right_cancel h1
                  · change v i + a i = v j + a j
                    rw [hv i hi j hj, ha_const i hi j hj]
                let kOf (v : Fin s → ZMod 2) : ℕ :=
                  if isConstOn I₁ v ∧ isConstOn I₂ v ∧ isConstOn I₃ v then 1
                  else if (isConstOn I₁ v ∧ isConstOn I₂ v) ∨ (isConstOn I₁ v ∧ isConstOn I₃ v) ∨
                      (isConstOn I₂ v ∧ isConstOn I₃ v) then 2
                  else 4
                have hkOf_inv : ∀ v a, a ∈ L → kOf (v + a) = kOf v := by
                  intro v a ha
                  simp only [kOf, hConst_inv I₁ (Or.inl rfl) v a ha,
                    hConst_inv I₂ (Or.inr (Or.inl rfl)) v a ha,
                    hConst_inv I₃ (Or.inr (Or.inr rfl)) v a ha]
                have hConn_e1 : ∀ v, isConstOn I₁ v → isConstOn I₃ v →
                    (⟨e₁, he₁L⟩ : L) ∈ cayleyConnSet L v := by
                  intro v h1 h3
                  refine ⟨he₁_ne0, ?_⟩
                  obtain ⟨i1, hi1⟩ := hI1_ne
                  obtain ⟨i3, hi3⟩ := hI3_ne
                  let a : Fin s → ZMod 2 := v i1 • e₁ + (v i1 + v i3) • e₂
                  refine ⟨⟨a, L.add_mem (L.smul_mem _ he₁L) (L.smul_mem _ he₂L)⟩, fun i hi => ?_⟩
                  have hi' : e₁ i = 1 := hi
                  rcases hPart i with h | h | h
                  · have h1i := (Finset.mem_filter.mp h).2
                    have hvi := h1 i h i1 hi1
                    change v i1 * e₁ i + (v i1 + v i3) * e₂ i = v i
                    rw [h1i.1, h1i.2, mul_one, mul_zero, add_zero, hvi]
                  · exfalso
                    have h2i := (Finset.mem_filter.mp h).2
                    rw [h2i.1] at hi'; exact absurd hi' (by decide)
                  · have h3i := (Finset.mem_filter.mp h).2
                    have hvi := h3 i h i3 hi3
                    change v i1 * e₁ i + (v i1 + v i3) * e₂ i = v i
                    rw [h3i.1, h3i.2, mul_one, mul_one, ← add_assoc, zmod2_add_self, zero_add, hvi]
                have hConn_e2 : ∀ v, isConstOn I₂ v → isConstOn I₃ v →
                    (⟨e₂, he₂L⟩ : L) ∈ cayleyConnSet L v := by
                  intro v h2 h3
                  refine ⟨he₂_ne0, ?_⟩
                  obtain ⟨i2, hi2⟩ := hI2_ne
                  obtain ⟨i3, hi3⟩ := hI3_ne
                  let a : Fin s → ZMod 2 := (v i2 + v i3) • e₁ + v i2 • e₂
                  refine ⟨⟨a, L.add_mem (L.smul_mem _ he₁L) (L.smul_mem _ he₂L)⟩, fun i hi => ?_⟩
                  have hi' : e₂ i = 1 := hi
                  rcases hPart i with h | h | h
                  · exfalso
                    have h1i := (Finset.mem_filter.mp h).2
                    rw [h1i.2] at hi'; exact absurd hi' (by decide)
                  · have h2i := (Finset.mem_filter.mp h).2
                    have hvi := h2 i h i2 hi2
                    change (v i2 + v i3) * e₁ i + v i2 * e₂ i = v i
                    rw [h2i.1, h2i.2, mul_zero, mul_one, zero_add, hvi]
                  · have h3i := (Finset.mem_filter.mp h).2
                    have hvi := h3 i h i3 hi3
                    change (v i2 + v i3) * e₁ i + v i2 * e₂ i = v i
                    rw [h3i.1, h3i.2, mul_one, mul_one]
                    rw [add_comm (v i2) (v i3), add_assoc, zmod2_add_self, add_zero, hvi]
                have hConn_e12 : ∀ v, isConstOn I₁ v → isConstOn I₂ v →
                    (⟨e₁ + e₂, L.add_mem he₁L he₂L⟩ : L) ∈ cayleyConnSet L v := by
                  intro v h1 h2
                  refine ⟨he₁₂_ne0, ?_⟩
                  obtain ⟨i1, hi1⟩ := hI1_ne
                  obtain ⟨i2, hi2⟩ := hI2_ne
                  let a : Fin s → ZMod 2 := v i1 • e₁ + v i2 • e₂
                  refine ⟨⟨a, L.add_mem (L.smul_mem _ he₁L) (L.smul_mem _ he₂L)⟩, fun i hi => ?_⟩
                  have hi' : e₁ i + e₂ i = 1 := hi
                  rcases hPart i with h | h | h
                  · have h1i := (Finset.mem_filter.mp h).2
                    have hvi := h1 i h i1 hi1
                    change v i1 * e₁ i + v i2 * e₂ i = v i
                    rw [h1i.1, h1i.2, mul_one, mul_zero, add_zero, hvi]
                  · have h2i := (Finset.mem_filter.mp h).2
                    have hvi := h2 i h i2 hi2
                    change v i1 * e₁ i + v i2 * e₂ i = v i
                    rw [h2i.1, h2i.2, mul_zero, mul_one, zero_add, hvi]
                  · exfalso
                    have h3i := (Finset.mem_filter.mp h).2
                    rw [h3i.1, h3i.2] at hi'; exact absurd hi' (by decide)
                have hCosetCov : ∀ v : Fin s → ZMod 2, HasCliqueCover (cayleyGraph L v) (kOf v) := by
                  intro v
                  dsimp only [kOf]
                  split_ifs with h123 h2of3
                  · refine ⟨fun _ => 0, fun a₁ a₂ _ hne => ?_⟩
                    show (a₁ - a₂) ∈ cayleyConnSet L v
                    have hdiff : (a₁ - a₂).1 ∈ L := (a₁ - a₂).2
                    rcases hL_span (a₁ - a₂).1 hdiff with h0 | h1' | h2' | h12'
                    · exact absurd (sub_eq_zero.mp (Subtype.ext h0)) hne
                    · have : a₁ - a₂ = ⟨e₁, he₁L⟩ := Subtype.ext h1'
                      rw [this]; exact hConn_e1 v h123.1 h123.2.2
                    · have : a₁ - a₂ = ⟨e₂, he₂L⟩ := Subtype.ext h2'
                      rw [this]; exact hConn_e2 v h123.2.1 h123.2.2
                    · have : a₁ - a₂ = ⟨e₁ + e₂, L.add_mem he₁L he₂L⟩ := Subtype.ext h12'
                      rw [this]; exact hConn_e12 v h123.1 h123.2.1
                  · have hPairCov : ∀ (d : L), d ∈ cayleyConnSet L v →
                        HasCliqueCover (cayleyGraph L v) 2 := by
                      intro d hd
                      refine ⟨fun a => if a = 0 ∨ a = d then 0 else 1, fun a₁ a₂ hfeq hne => ?_⟩
                      show (a₁ - a₂) ∈ cayleyConnSet L v
                      have hsub_d : ∀ x y : L, x ≠ y →
                          ((x = 0 ∨ x = d) ↔ (y = 0 ∨ y = d)) → x - y = d := by
                        intro x y hxy hiff
                        by_cases hx : x = 0 ∨ x = d
                        · have hy := hiff.mp hx
                          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                          · exact absurd rfl hxy
                          · apply Subtype.ext; funext i; change 0 - y.1 i = y.1 i
                            rcases zmod2_eq_zero_or_one (y.1 i) with h | h <;> simp [h]
                          · simp
                          · exact absurd rfl hxy
                        · have hy : ¬ (y = 0 ∨ y = d) := fun h => hx (hiff.mpr h)
                          have hcard4 : Fintype.card L = 4 := by
                            rw [← linearCodeFinset_card, hCardL]
                          have hdiff_ne0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
                          have hdiff_nex : x - y ≠ x := by
                            intro h; apply hy; left; exact sub_eq_self.mp h
                          have hdiff_ney : x - y ≠ y := by
                            intro h; apply hx; left
                            have : x = y + y := eq_add_of_sub_eq h
                            rw [this]; apply Subtype.ext; funext i; exact zmod2_add_self (y.1 i)
                          have h4set : ({0, d, x, y} : Finset L) = Finset.univ := by
                            apply Finset.eq_univ_of_card
                            rw [hcard4]
                            have h0d : (0 : L) ≠ d := fun h => hd.1 (congrArg Subtype.val h.symm)
                            have h0x : (0 : L) ≠ x := fun h => hx (Or.inl h.symm)
                            have h0y : (0 : L) ≠ y := fun h => hy (Or.inl h.symm)
                            have hdx : d ≠ x := fun h => hx (Or.inr h.symm)
                            have hdy : d ≠ y := fun h => hy (Or.inr h.symm)
                            rw [Finset.card_insert_of_notMem (by simp [h0d, h0x, h0y]),
                              Finset.card_insert_of_notMem (by simp [hdx, hdy]),
                              Finset.card_pair hxy]
                          have hmem : x - y ∈ ({0, d, x, y} : Finset L) := h4set ▸ Finset.mem_univ _
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                          rcases hmem with h | h | h | h
                          · exact absurd h hdiff_ne0
                          · exact h
                          · exact absurd h hdiff_nex
                          · exact absurd h hdiff_ney
                      have hiff : (a₁ = 0 ∨ a₁ = d) ↔ (a₂ = 0 ∨ a₂ = d) := by
                        by_cases h1 : a₁ = 0 ∨ a₁ = d <;> by_cases h2 : a₂ = 0 ∨ a₂ = d
                        · exact ⟨fun _ => h2, fun _ => h1⟩
                        · simp only [h1, h2, ite_true, ite_false] at hfeq; exact absurd hfeq (by decide)
                        · simp only [h1, h2, ite_true, ite_false] at hfeq; exact absurd hfeq (by decide)
                        · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
                      rw [hsub_d a₁ a₂ hne hiff]
                      exact hd
                    rcases h2of3 with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
                    · exact hPairCov ⟨e₁ + e₂, L.add_mem he₁L he₂L⟩ (hConn_e12 v h1 h2)
                    · exact hPairCov ⟨e₁, he₁L⟩ (hConn_e1 v h1 h3)
                    · exact hPairCov ⟨e₂, he₂L⟩ (hConn_e2 v h2 h3)
                  · have := hasCliqueCover_card (cayleyGraph L v)
                    rw [← linearCodeFinset_card, hCardL] at this
                    exact this
                let Q := (Fin s → ZMod 2) ⧸ L
                let kQ : Q → ℕ := Quotient.lift kOf (fun u v huv => by
                  have hmk : Submodule.Quotient.mk (p := L) u = Submodule.Quotient.mk (p := L) v :=
                    Quotient.sound huv
                  have hsub : u - v ∈ L := (Submodule.Quotient.eq L).mp hmk
                  have hu : u = v + (u - v) := by abel
                  rw [hu, hkOf_inv v (u - v) hsub])
                have hCov_total : HasCliqueCover (collisionGraph (linearCodeFinset L)) (∑ q : Q, kQ q) := by
                  apply hasCliqueCover_of_fiber (Submodule.Quotient.mk (p := L)) kQ
                  intro q
                  induction q using Submodule.Quotient.induction_on with
                  | H v =>
                    have hEqSet : {b : Fin s → ZMod 2 | Submodule.Quotient.mk (p := L) b =
                        Submodule.Quotient.mk (p := L) v} = {b : Fin s → ZMod 2 | b - v ∈ L} := by
                      ext b
                      simp [Submodule.Quotient.eq]
                    have hCovV : HasCliqueCover ((collisionGraph (linearCodeFinset L)).induce
                        {b : Fin s → ZMod 2 | b - v ∈ L}) (kOf v) :=
                      hasCliqueCover_of_iso (coset_cayley_iso L v) (hCosetCov v)
                    rw [hEqSet]
                    exact hCovV
                refine ⟨∑ q : Q, kQ q, hCov_total, ?_⟩
                have hDouble : 4 * ∑ q : Q, kQ q = ∑ v : Fin s → ZMod 2, kOf v := by
                  symm
                  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                    (g := Submodule.Quotient.mk (p := L)) (fun _ _ => Finset.mem_univ _)]
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro q _
                  induction q using Submodule.Quotient.induction_on with
                  | H v =>
                    have hcongr : ∑ x ∈ Finset.univ.filter (fun b : Fin s → ZMod 2 =>
                        Submodule.Quotient.mk (p := L) b = Submodule.Quotient.mk (p := L) v), kOf x =
                        ∑ _x ∈ Finset.univ.filter (fun b : Fin s → ZMod 2 =>
                        Submodule.Quotient.mk (p := L) b = Submodule.Quotient.mk (p := L) v), kOf v := by
                      apply Finset.sum_congr rfl
                      intro b hb
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.Quotient.eq] at hb
                      have hb_eq : b = v + (b - v) := by abel
                      rw [hb_eq, hkOf_inv v (b - v) hb]
                    rw [hcongr, Finset.sum_const, smul_eq_mul]
                    have hcard_coset : (Finset.univ.filter (fun b : Fin s → ZMod 2 =>
                        Submodule.Quotient.mk (p := L) b = Submodule.Quotient.mk (p := L) v)).card = 4 := by
                      rw [← hCardL]
                      apply Finset.card_bij (fun b _ => b - v)
                      · intro b hb
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.Quotient.eq] at hb
                        exact mem_linearCodeFinset.mpr hb
                      · intro b₁ _ b₂ _ heq; exact sub_left_inj.mp heq
                      · intro a ha
                        rw [mem_linearCodeFinset] at ha
                        exact ⟨v + a, by simp [Submodule.Quotient.eq, ha], by simp⟩
                    rw [hcard_coset]; rfl
                have hEval : ∑ v : Fin s → ZMod 2, kOf v =
                    4 * 2 ^ s + 24 - 8 * (2 ^ I₁.card + 2 ^ I₂.card + 2 ^ I₃.card) := by
                  have hCard_const_inter : ∀ (T : Finset (Fin s)),
                      (Finset.univ.filter (fun v : Fin s → ZMod 2 =>
                        (I₁ ⊆ T → isConstOn I₁ v) ∧ (I₂ ⊆ T → isConstOn I₂ v) ∧ (I₃ ⊆ T → isConstOn I₃ v))).card =
                      (if I₁ ⊆ T then 2 else 2 ^ I₁.card) *
                      (if I₂ ⊆ T then 2 else 2 ^ I₂.card) *
                      (if I₃ ⊆ T then 2 else 2 ^ I₃.card) := by
                    intro T
                    let eP : (Fin s → ZMod 2) ≃
                        (({i // i ∈ I₁} → ZMod 2) × ({i // i ∈ I₂} → ZMod 2) × ({i // i ∈ I₃} → ZMod 2)) :=
                      { toFun := fun v => (fun i => v i.1, fun i => v i.1, fun i => v i.1)
                        invFun := fun p i =>
                          if h1 : i ∈ I₁ then p.1 ⟨i, h1⟩
                          else if h2 : i ∈ I₂ then p.2.1 ⟨i, h2⟩
                          else p.2.2 ⟨i, (hPart i).resolve_left h1 |>.resolve_left h2⟩
                        left_inv := fun v => by
                          funext i
                          by_cases h1 : i ∈ I₁
                          · simp [h1]
                          · by_cases h2 : i ∈ I₂
                            · simp [h1, h2]
                            · simp [h1, h2]
                        right_inv := fun ⟨p1, p2, p3⟩ => by
                          ext i
                          · simp [i.2]
                          · have hni1 : i.1 ∉ I₁ := Finset.disjoint_right.mp hDisj12 i.2
                            simp [hni1, i.2]
                          · have hni1 : i.1 ∉ I₁ := Finset.disjoint_right.mp hDisj13 i.2
                            have hni2 : i.1 ∉ I₂ := Finset.disjoint_right.mp hDisj23 i.2
                            simp [hni1, hni2] }
                    let S_sub (A : Finset (Fin s)) (cond : Prop) :
                        Finset ({i // i ∈ A} → ZMod 2) :=
                      Finset.univ.filter (fun f => cond → ∀ i j, f i = f j)
                    have hS_sub_card : ∀ (A : Finset (Fin s)) (hAne : A.Nonempty) (cond : Prop),
                        (S_sub A cond).card = if cond then 2 else 2 ^ A.card := by
                      intro A hAne cond
                      by_cases hc : cond
                      · rw [if_pos hc]
                        have hEq : S_sub A cond = {fun _ => 0, fun _ => 1} := by
                          ext f
                          simp only [S_sub, Finset.mem_filter, Finset.mem_univ, true_and,
                            Finset.mem_insert, Finset.mem_singleton]
                          constructor
                          · intro hf
                            obtain ⟨i0, hi0⟩ := hAne
                            have hconst := hf hc
                            rcases zmod2_eq_zero_or_one (f ⟨i0, hi0⟩) with h0 | h1
                            · left; funext j; exact (hconst j ⟨i0, hi0⟩).trans h0
                            · right; funext j; exact (hconst j ⟨i0, hi0⟩).trans h1
                          · rintro (rfl | rfl) _ _ _ <;> rfl
                        rw [hEq, Finset.card_pair]
                        intro heq
                        obtain ⟨i0, hi0⟩ := hAne
                        have := congrFun heq ⟨i0, hi0⟩
                        exact absurd this (by decide)
                      · rw [if_neg hc]
                        have hEq : S_sub A cond = Finset.univ := by
                          ext f; simp [S_sub, hc]
                        rw [hEq, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe]
                    have hBij : (Finset.univ.filter (fun v : Fin s → ZMod 2 =>
                        (I₁ ⊆ T → isConstOn I₁ v) ∧ (I₂ ⊆ T → isConstOn I₂ v) ∧ (I₃ ⊆ T → isConstOn I₃ v))).card =
                        (S_sub I₁ (I₁ ⊆ T) ×ˢ (S_sub I₂ (I₂ ⊆ T) ×ˢ S_sub I₃ (I₃ ⊆ T))).card := by
                      apply Finset.card_bij (fun v _ => eP v)
                      · intro v hv
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                        simp only [Finset.mem_product, S_sub, Finset.mem_filter, Finset.mem_univ, true_and, eP]
                        exact ⟨fun h i j => hv.1 h i.1 i.2 j.1 j.2,
                          fun h i j => hv.2.1 h i.1 i.2 j.1 j.2,
                          fun h i j => hv.2.2 h i.1 i.2 j.1 j.2⟩
                      · intro v₁ _ v₂ _ heq; exact eP.injective heq
                      · rintro ⟨p1, p2, p3⟩ hp
                        simp only [Finset.mem_product, S_sub, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                        refine ⟨eP.symm (p1, p2, p3), ?_, eP.apply_symm_apply _⟩
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                        have h1 : ∀ i : {x // x ∈ I₁}, eP.symm (p1, p2, p3) i.1 = p1 i := fun i => by
                          have := congrArg Prod.fst (eP.apply_symm_apply (p1, p2, p3))
                          exact congrFun this i
                        have h2 : ∀ i : {x // x ∈ I₂}, eP.symm (p1, p2, p3) i.1 = p2 i := fun i => by
                          have := congrArg (Prod.fst ∘ Prod.snd) (eP.apply_symm_apply (p1, p2, p3))
                          exact congrFun this i
                        have h3 : ∀ i : {x // x ∈ I₃}, eP.symm (p1, p2, p3) i.1 = p3 i := fun i => by
                          have := congrArg (Prod.snd ∘ Prod.snd) (eP.apply_symm_apply (p1, p2, p3))
                          exact congrFun this i
                        refine ⟨fun hc i hi j hj => ?_, fun hc i hi j hj => ?_, fun hc i hi j hj => ?_⟩
                        · rw [h1 ⟨i, hi⟩, h1 ⟨j, hj⟩]; exact hp.1 hc _ _
                        · rw [h2 ⟨i, hi⟩, h2 ⟨j, hj⟩]; exact hp.2.1 hc _ _
                        · rw [h3 ⟨i, hi⟩, h3 ⟨j, hj⟩]; exact hp.2.2 hc _ _
                    rw [hBij, Finset.card_product, Finset.card_product,
                      hS_sub_card I₁ hI1_ne, hS_sub_card I₂ hI2_ne, hS_sub_card I₃ hI3_ne, mul_assoc]
                    by_cases h1 : I₁ ⊆ T <;> by_cases h2 : I₂ ⊆ T <;> by_cases h3 : I₃ ⊆ T <;>
                      simp [h1, h2, h3]
                  have hk_int : ∀ v : Fin s → ZMod 2, (kOf v : ℤ) =
                      4 - 2 * ((if isConstOn I₁ v ∧ isConstOn I₂ v then (1 : ℤ) else 0) +
                               (if isConstOn I₁ v ∧ isConstOn I₃ v then (1 : ℤ) else 0) +
                               (if isConstOn I₂ v ∧ isConstOn I₃ v then (1 : ℤ) else 0)) +
                      3 * (if isConstOn I₁ v ∧ isConstOn I₂ v ∧ isConstOn I₃ v then (1 : ℤ) else 0) := by
                    intro v
                    dsimp only [kOf]
                    by_cases h1 : isConstOn I₁ v <;> by_cases h2 : isConstOn I₂ v <;>
                      by_cases h3 : isConstOn I₃ v <;> simp [h1, h2, h3]
                  have hSum_int : (∑ v : Fin s → ZMod 2, (kOf v : ℤ)) =
                      4 * (2 : ℤ) ^ s + 24 -
                      8 * ((2 : ℤ) ^ I₁.card + (2 : ℤ) ^ I₂.card + (2 : ℤ) ^ I₃.card) := by
                    have hsum4 : (∑ _v : Fin s → ZMod 2, (4 : ℤ)) = 4 * (2 : ℤ) ^ s := by
                      simp [ZMod.card, mul_comm]
                    have h12 : (∑ v : Fin s → ZMod 2,
                        if isConstOn I₁ v ∧ isConstOn I₂ v then (1 : ℤ) else 0) =
                        4 * (2 : ℤ) ^ I₃.card := by
                      rw [Finset.sum_boole]
                      have h := hCard_const_inter (I₁ ∪ I₂)
                      have hsub1 : I₁ ⊆ I₁ ∪ I₂ := Finset.subset_union_left
                      have hsub2 : I₂ ⊆ I₁ ∪ I₂ := Finset.subset_union_right
                      have hnsub3 : ¬ (I₃ ⊆ I₁ ∪ I₂) := by
                        intro hsub
                        obtain ⟨i3, hi3⟩ := hI3_ne
                        rcases Finset.mem_union.mp (hsub hi3) with h1 | h2
                        · exact Finset.disjoint_left.mp hDisj13 h1 hi3
                        · exact Finset.disjoint_left.mp hDisj23 h2 hi3
                      rw [if_pos hsub1, if_pos hsub2, if_neg hnsub3] at h
                      have hEqF : (Finset.univ.filter (fun v : Fin s → ZMod 2 => isConstOn I₁ v ∧ isConstOn I₂ v)).card =
                          2 * 2 * 2 ^ I₃.card := by
                        rw [← h]; congr 1; ext v; simp [hsub1, hsub2, hnsub3]
                      have hZ : ((Finset.univ.filter (fun v : Fin s → ZMod 2 => isConstOn I₁ v ∧ isConstOn I₂ v)).card : ℤ) =
                          ((2 * 2 * 2 ^ I₃.card : ℕ) : ℤ) := congrArg Nat.cast hEqF
                      convert hZ using 1; push_cast; ring
                    have h13 : (∑ v : Fin s → ZMod 2,
                        if isConstOn I₁ v ∧ isConstOn I₃ v then (1 : ℤ) else 0) =
                        4 * (2 : ℤ) ^ I₂.card := by
                      rw [Finset.sum_boole]
                      have h := hCard_const_inter (I₁ ∪ I₃)
                      have hsub1 : I₁ ⊆ I₁ ∪ I₃ := Finset.subset_union_left
                      have hsub3 : I₃ ⊆ I₁ ∪ I₃ := Finset.subset_union_right
                      have hnsub2 : ¬ (I₂ ⊆ I₁ ∪ I₃) := by
                        intro hsub
                        obtain ⟨i2, hi2⟩ := hI2_ne
                        rcases Finset.mem_union.mp (hsub hi2) with h1 | h3
                        · exact Finset.disjoint_left.mp hDisj12 h1 hi2
                        · exact Finset.disjoint_left.mp hDisj23 hi2 h3
                      rw [if_pos hsub1, if_neg hnsub2, if_pos hsub3] at h
                      have hEqF : (Finset.univ.filter (fun v : Fin s → ZMod 2 => isConstOn I₁ v ∧ isConstOn I₃ v)).card =
                          2 * 2 ^ I₂.card * 2 := by
                        rw [← h]; congr 1; ext v; simp [hsub1, hnsub2, hsub3]
                      have hZ : ((Finset.univ.filter (fun v : Fin s → ZMod 2 => isConstOn I₁ v ∧ isConstOn I₃ v)).card : ℤ) =
                          ((2 * 2 ^ I₂.card * 2 : ℕ) : ℤ) := congrArg Nat.cast hEqF
                      convert hZ using 1; push_cast; ring
                    have h23 : (∑ v : Fin s → ZMod 2,
                        if isConstOn I₂ v ∧ isConstOn I₃ v then (1 : ℤ) else 0) =
                        4 * (2 : ℤ) ^ I₁.card := by
                      rw [Finset.sum_boole]
                      have h := hCard_const_inter (I₂ ∪ I₃)
                      have hsub2 : I₂ ⊆ I₂ ∪ I₃ := Finset.subset_union_left
                      have hsub3 : I₃ ⊆ I₂ ∪ I₃ := Finset.subset_union_right
                      have hnsub1 : ¬ (I₁ ⊆ I₂ ∪ I₃) := by
                        intro hsub
                        obtain ⟨i1, hi1⟩ := hI1_ne
                        rcases Finset.mem_union.mp (hsub hi1) with h2 | h3
                        · exact Finset.disjoint_left.mp hDisj12 hi1 h2
                        · exact Finset.disjoint_left.mp hDisj13 hi1 h3
                      rw [if_neg hnsub1, if_pos hsub2, if_pos hsub3] at h
                      have hEqF : (Finset.univ.filter (fun v : Fin s → ZMod 2 => isConstOn I₂ v ∧ isConstOn I₃ v)).card =
                          2 ^ I₁.card * 2 * 2 := by
                        rw [← h]; congr 1; ext v; simp [hnsub1, hsub2, hsub3]
                      have hZ : ((Finset.univ.filter (fun v : Fin s → ZMod 2 => isConstOn I₂ v ∧ isConstOn I₃ v)).card : ℤ) =
                          ((2 ^ I₁.card * 2 * 2 : ℕ) : ℤ) := congrArg Nat.cast hEqF
                      convert hZ using 1; push_cast; ring
                    have h123 : (∑ v : Fin s → ZMod 2,
                        if isConstOn I₁ v ∧ isConstOn I₂ v ∧ isConstOn I₃ v then (1 : ℤ) else 0) = 8 := by
                      rw [Finset.sum_boole]
                      have h := hCard_const_inter Finset.univ
                      rw [if_pos (Finset.subset_univ _), if_pos (Finset.subset_univ _),
                        if_pos (Finset.subset_univ _)] at h
                      have hEqF : (Finset.univ.filter (fun v : Fin s → ZMod 2 =>
                          isConstOn I₁ v ∧ isConstOn I₂ v ∧ isConstOn I₃ v)).card = 8 := by
                        calc (Finset.univ.filter (fun v : Fin s → ZMod 2 =>
                              isConstOn I₁ v ∧ isConstOn I₂ v ∧ isConstOn I₃ v)).card
                            = 2 * 2 * 2 := by rw [← h]; congr 1; ext v; simp
                          _ = 8 := by norm_num
                      have hZ : ((Finset.univ.filter (fun v : Fin s → ZMod 2 =>
                          isConstOn I₁ v ∧ isConstOn I₂ v ∧ isConstOn I₃ v)).card : ℤ) = 8 := by
                        exact_mod_cast hEqF
                      exact hZ
                    simp_rw [hk_int]
                    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                      hsum4, h12, h13, h23, h123]
                    ring
                  have hge : 8 * (2 ^ I₁.card + 2 ^ I₂.card + 2 ^ I₃.card) ≤ 4 * 2 ^ s + 24 := by
                    have hnn : (0 : ℤ) ≤ ∑ v : Fin s → ZMod 2, (kOf v : ℤ) :=
                      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
                    rw [hSum_int] at hnn
                    exact_mod_cast (show (8 * ((2 : ℤ) ^ I₁.card + (2 : ℤ) ^ I₂.card + (2 : ℤ) ^ I₃.card)) ≤
                      4 * (2 : ℤ) ^ s + 24 by linarith)
                  zify [hge]
                  exact hSum_int
                rw [hCardL, hDouble, hEval]
                have hpow_eq : s = I₁.card + I₂.card + I₃.card := hs_abc.symm
                have hbd := dim2_small_arith I₁.card I₂.card I₃.card hI1_pos hI2_pos hI3_pos (by omega)
                rwa [← hpow_eq] at hbd

/-! ### Part 5: Theorem 3 (Converse for Direct Products of Dimension-≤ 2 Affine Codes) -/

/-- A binary affine code `v₀ + L` in `𝔽₂^n` of dimension `dim L`. -/
noncomputable def affineCodeFinset {n : ℕ} (v0 : Fin n → ZMod 2)
    (L : Submodule (ZMod 2) (Fin n → ZMod 2)) : Finset (Fin n → ZMod 2) :=
  (linearCodeFinset L).image (fun a : Fin n → ZMod 2 => v0 + a)

/-- Structurally recursive sum of block lengths (definitionally reduces on `[]` and `n :: ns`). -/
def listSum : List ℕ → ℕ
  | [] => 0
  | n :: ns => n + listSum ns

theorem listSum_eq_sum : ∀ ns : List ℕ, listSum ns = ns.sum
  | [] => rfl
  | n :: ns => by simp [listSum, listSum_eq_sum ns]

/-- Coordinatewise direct product of a list of binary codebooks of lengths `ns`. -/
def codeListProd : (ns : List ℕ) → ((i : Fin ns.length) → Finset (Fin (ns.get i) → ZMod 2)) →
    Finset (Fin (listSum ns) → ZMod 2)
  | [], _ => {fun i => i.elim0}
  | _ :: ns, As =>
    codeProd (As ⟨0, Nat.succ_pos _⟩)
      (codeListProd ns (fun i => As ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

theorem codeListProd_card :
    ∀ (ns : List ℕ) (As : (i : Fin ns.length) → Finset (Fin (ns.get i) → ZMod 2)),
      (codeListProd ns As).card = ∏ i : Fin ns.length, (As i).card
  | [], _ => by
    dsimp only [codeListProd]
    rw [Finset.card_singleton]
    simp
  | _ :: ns, As => by
    dsimp only [codeListProd, listSum, List.length_cons]
    rw [codeProd_card, Fin.prod_univ_succ]
    congr 1
    exact codeListProd_card ns (fun i => As ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

/-- Shifting an affine code `v₀ + L` to the linear code `L` gives an isomorphic collision graph. -/
def collisionGraph_affine_iso {n : ℕ} (v0 : Fin n → ZMod 2)
    (L : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    collisionGraph (linearCodeFinset L) ≃g collisionGraph (affineCodeFinset v0 L) where
  toFun b := v0 + b
  invFun b := v0 + b
  left_inv b := by funext i; change v0 i + (v0 i + b i) = b i; rw [← add_assoc, zmod2_add_self, zero_add]
  right_inv b := by funext i; change v0 i + (v0 i + b i) = b i; rw [← add_assoc, zmod2_add_self, zero_add]
  map_rel_iff' := by
    intro b₁ b₂
    change (collisionGraph (affineCodeFinset v0 L)).Adj (v0 + b₁) (v0 + b₂) ↔
      (collisionGraph (linearCodeFinset L)).Adj b₁ b₂
    simp only [collisionGraph, affineCodeFinset, Finset.mem_image]
    have hne_iff : v0 + b₁ ≠ v0 + b₂ ↔ b₁ ≠ b₂ := by
      constructor
      · intro h heq; exact h (by rw [heq])
      · intro h heq; exact h (add_left_cancel heq)
    rw [hne_iff]
    constructor
    · rintro ⟨hne, _, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, hsum⟩
      refine ⟨hne, a₁, ha₁, a₂, ha₂, fun i =>
        (zmod2_affine_val_iff (v0 i) (a₁ i) (b₁ i) (a₂ i) (b₂ i)).mp (hsum i)⟩
    · rintro ⟨hne, a₁, ha₁, a₂, ha₂, hsum⟩
      refine ⟨hne, v0 + a₁, ⟨a₁, ha₁, rfl⟩, v0 + a₂, ⟨a₂, ha₂, rfl⟩, fun i =>
        (zmod2_affine_val_iff (v0 i) (a₁ i) (b₁ i) (a₂ i) (b₂ i)).mpr (hsum i)⟩

/-- Clique cover bound for a direct product of affine codes of dimension `≤ 2`. -/
theorem affine_product_clique_cover :
    ∀ (ns : List ℕ)
      (vs : (i : Fin ns.length) → Fin (ns.get i) → ZMod 2)
      (Ls : (i : Fin ns.length) → Submodule (ZMod 2) (Fin (ns.get i) → ZMod 2)),
      (∀ i, Module.finrank (ZMod 2) (Ls i) ≤ 2) →
      let A := codeListProd ns (fun i => affineCodeFinset (vs i) (Ls i))
      ∃ k : ℕ, HasCliqueCover (collisionGraph A) k ∧ (A.card * k) ^ 2 ≤ 6 ^ listSum ns
  | [], vs, Ls, _ => by
    refine ⟨1, ?_, ?_⟩
    · exact ⟨fun _ => 0, fun u v _ hne => absurd (funext fun i => i.elim0) hne⟩
    · change (({fun i : Fin 0 => i.elim0} : Finset (Fin 0 → ZMod 2)).card * 1) ^ 2 ≤ 6 ^ 0
      rw [Finset.card_singleton]
      norm_num
  | n :: ns, vs, Ls, hdim => by
    obtain ⟨k₁, hCov₁, hBd₁⟩ := linear_block_clique_cover n (Ls ⟨0, Nat.succ_pos _⟩) (hdim ⟨0, Nat.succ_pos _⟩)
    have hCov₁' : HasCliqueCover (collisionGraph (affineCodeFinset (vs ⟨0, Nat.succ_pos _⟩) (Ls ⟨0, Nat.succ_pos _⟩))) k₁ :=
      hasCliqueCover_of_iso (collisionGraph_affine_iso _ _) hCov₁
    have hCard₁ : (affineCodeFinset (vs ⟨0, Nat.succ_pos _⟩) (Ls ⟨0, Nat.succ_pos _⟩)).card =
        (linearCodeFinset (Ls ⟨0, Nat.succ_pos _⟩)).card := by
      unfold affineCodeFinset
      exact Finset.card_image_of_injective _ (fun a b h => add_left_cancel h)
    obtain ⟨k₂, hCov₂, hBd₂⟩ := affine_product_clique_cover ns
      (fun i => vs ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      (fun i => Ls ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      (fun i => hdim ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    have hA₁_ne : (affineCodeFinset (vs ⟨0, Nat.succ_pos _⟩) (Ls ⟨0, Nat.succ_pos _⟩)).Nonempty :=
      ⟨vs ⟨0, Nat.succ_pos _⟩ + 0, Finset.mem_image_of_mem _ (mem_linearCodeFinset.mpr (Ls _).zero_mem)⟩
    have hA₂_ne : (codeListProd ns (fun i => affineCodeFinset (vs ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
        (Ls ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))).Nonempty := by
      apply Finset.card_pos.mp
      rw [codeListProd_card]
      apply Finset.prod_pos
      intro i _
      exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (mem_linearCodeFinset.mpr (Ls _).zero_mem)⟩
    refine ⟨k₁ * k₂,
      hasCliqueCover_of_iso (collisionGraph_prod_iso _ _ hA₁_ne hA₂_ne)
        (hasCliqueCover_strongProd hCov₁' hCov₂), ?_⟩
    dsimp only [codeListProd, listSum]
    rw [codeProd_card, pow_add, hCard₁]
    calc ((linearCodeFinset (Ls ⟨0, Nat.succ_pos _⟩)).card *
          (codeListProd ns fun i => affineCodeFinset (vs ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
            (Ls ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).card * (k₁ * k₂)) ^ 2
        = ((linearCodeFinset (Ls ⟨0, Nat.succ_pos _⟩)).card * k₁) ^ 2 *
          ((codeListProd ns fun i => affineCodeFinset (vs ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
            (Ls ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)).card * k₂) ^ 2 := by ring
      _ ≤ 6 ^ n * 6 ^ listSum ns := Nat.mul_le_mul hBd₁ hBd₂

/-- Theorem 3 (integer form): if `A = A₁ × ⋯ × Aᵣ` is a direct product of binary affine codes
    of dimension `≤ 2`, then every UD partner `B` satisfies `(|A| · |B|)² ≤ 6^n`. -/
theorem affine_product_converse_nat
    (ns : List ℕ)
    (vs : (i : Fin ns.length) → Fin (ns.get i) → ZMod 2)
    (Ls : (i : Fin ns.length) → Submodule (ZMod 2) (Fin (ns.get i) → ZMod 2))
    (hdim : ∀ i, Module.finrank (ZMod 2) (Ls i) ≤ 2)
    (B : Finset (Fin (listSum ns) → ZMod 2))
    (hUD : IsAdderMACCode (listSum ns) (codeListProd ns (fun i => affineCodeFinset (vs i) (Ls i))) B) :
    ((codeListProd ns (fun i => affineCodeFinset (vs i) (Ls i))).card * B.card) ^ 2 ≤ 6 ^ listSum ns := by
  obtain ⟨k, hCov, hBd⟩ := affine_product_clique_cover ns vs Ls hdim
  have hBk : B.card ≤ k :=
    card_le_of_hasCliqueCover ((isAdderMACCode_iff_isIndepSet _ _).mp hUD) hCov
  exact le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hBk) 2) hBd

/-- Theorem 3 (real-power form, eq. `affine-bound`): `|A| · |B| ≤ 6^(n/2)`. -/
theorem affine_product_converse
    (ns : List ℕ)
    (vs : (i : Fin ns.length) → Fin (ns.get i) → ZMod 2)
    (Ls : (i : Fin ns.length) → Submodule (ZMod 2) (Fin (ns.get i) → ZMod 2))
    (hdim : ∀ i, Module.finrank (ZMod 2) (Ls i) ≤ 2)
    (B : Finset (Fin (listSum ns) → ZMod 2))
    (hUD : IsAdderMACCode (listSum ns) (codeListProd ns (fun i => affineCodeFinset (vs i) (Ls i))) B) :
    ((codeListProd ns (fun i => affineCodeFinset (vs i) (Ls i))).card * B.card : ℝ) ≤
      (6 : ℝ) ^ ((listSum ns : ℝ) / 2) := by
  have hNat := affine_product_converse_nat ns vs Ls hdim B hUD
  have hReal : (((codeListProd ns (fun i => affineCodeFinset (vs i) (Ls i))).card * B.card : ℝ)) ^ 2 ≤
      (6 : ℝ) ^ listSum ns := by exact_mod_cast hNat
  have hRhs : ((6 : ℝ) ^ ((listSum ns : ℝ) / 2)) ^ 2 = (6 : ℝ) ^ listSum ns := by
    rw [← Real.rpow_natCast ((6 : ℝ) ^ ((listSum ns : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
    have hmul : (listSum ns : ℝ) / 2 * (2 : ℕ) = (listSum ns : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_natCast]
  rw [← hRhs] at hReal
  have hnn : 0 ≤ (6 : ℝ) ^ ((listSum ns : ℝ) / 2) := by positivity
  nlinarith [sq_nonneg (((codeListProd ns (fun i => affineCodeFinset (vs i) (Ls i))).card * B.card : ℝ) -
    (6 : ℝ) ^ ((listSum ns : ℝ) / 2))]

/-- Tightness witness for Theorem 3 at `n = 2`: `A = {00, 11}`, `B = {00, 01, 10}`, `|A|·|B| = 6`. -/
theorem affine_converse_tight_n2 :
    ∃ (A B : Finset (Fin 2 → Fin 2)),
      IsAdderMACCode 2 A B ∧ A.card * B.card = 6 := by
  refine ⟨{![0, 0], ![1, 1]}, {![0, 0], ![0, 1], ![1, 0]}, ?_, by decide⟩
  unfold IsAdderMACCode
  decide +kernel

end InfoTheory.PaperProofs.ZeroErrorMacAdder
