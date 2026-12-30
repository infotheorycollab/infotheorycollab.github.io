import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Theorem 3: Three-Copy `S_3^n` Symmetry Group Action and Exact Orbit Contraction

Formalizes Theorem 3 (`thm:3copy-contraction`) of
`paper/ame-states-invariant-barriers/main.tex`:
1. Faithful `G_36 = S_3 × S_3` action on `S_3` (`(g, h) • x = g * x * h⁻¹`), index-2 subgroup
   `H_18` of order 18, simple transitivity of `A_3 × A_3` on `A_3 × O_3`, inversion involution `ι`,
   generated group `G_72` of order 72, and exact orbit split criterion (`a_0 < a_1 < a_2` and
   `b_0 < b_1 < b_2`).
2. Exact 3-copy contraction formula Eq. (15) for any pure `AME(n, d)` state when
   `a_2 + b_2 ≥ ⌈n / 2⌉`.
3. Split-orbit lower bound `a_2 + b_2 ≥ ⌈(n + 6) / 3⌉` (so zero split unconstrained orbits for
   `n ≤ 14`, first split unconstrained orbit at `n = 15`), and exact `(G_36, G_72, unconstrained)`
   orbit counts for `n ∈ {2, 4, 6, 7, 8}`.
-/

namespace InfoTheory.PaperProofs.AmeStatesInvariantBarriers

open scoped BigOperators

abbrev S3 := Equiv.Perm (Fin 3)

/-- Explicit 6 elements of `S_3` in the paper's order: `e, (012), (021), (01), (02), (12)`. -/
def s3_e : S3 := 1
def s3_c : S3 := Equiv.swap 0 1 * Equiv.swap 1 2
def s3_c2 : S3 := Equiv.swap 1 2 * Equiv.swap 0 1
def s3_t01 : S3 := Equiv.swap 0 1
def s3_t02 : S3 := Equiv.swap 0 2
def s3_t12 : S3 := Equiv.swap 1 2

/-- Verify the left-composition coset identities from Theorem 3 proof. -/
lemma s3_coset_identities :
    s3_c * s3_t12 = s3_t01 ∧
    s3_c2 * s3_t12 = s3_t02 ∧
    s3_t12 * s3_c * s3_t12 = s3_c2 ∧
    s3_c⁻¹ = s3_c2 := by
  decide

/-- Even and odd subsets `A_3` and `O_3` of `S_3`. -/
def A3Finset : Finset S3 := {s3_e, s3_c, s3_c2}
def O3Finset : Finset S3 := {s3_t01, s3_t02, s3_t12}

lemma mem_A3_iff_sign (x : S3) : x ∈ A3Finset ↔ Equiv.Perm.sign x = 1 := by
  revert x; decide

lemma mem_O3_iff_sign (x : S3) : x ∈ O3Finset ↔ Equiv.Perm.sign x = -1 := by
  revert x; decide

/-- Left action of `G_36 = S_3 × S_3` on `S_3` by `(g, h) • x = g * x * h⁻¹`. -/
def g36Perm (gh : S3 × S3) : Equiv.Perm S3 where
  toFun x := gh.1 * x * gh.2⁻¹
  invFun x := gh.1⁻¹ * x * gh.2
  left_inv x := by group
  right_inv x := by group

/-- `g36Perm` is a group homomorphism `S_3 × S_3 →* Equiv.Perm S3`. -/
def g36Hom : S3 × S3 →* Equiv.Perm S3 where
  toFun := g36Perm
  map_one' := by ext x; simp [g36Perm]
  map_mul' gh₁ gh₂ := by
    ext x
    simp only [g36Perm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk,
      Prod.fst_mul, Prod.snd_mul, mul_inv_rev, mul_assoc]

/-- Inversion involution `ι(x) = x⁻¹` as a permutation of `S_3`. -/
def invPerm : Equiv.Perm S3 where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv

/-- `G_36`, `H_18`, and `G_72` as explicit `Finset (Equiv.Perm S3)`. -/
def G36Set : Finset (Equiv.Perm S3) :=
  Finset.univ.image g36Perm

def H18Set : Finset (Equiv.Perm S3) :=
  (Finset.univ.filter (fun gh : S3 × S3 => Equiv.Perm.sign gh.1 = Equiv.Perm.sign gh.2)).image g36Perm

def G72Set : Finset (Equiv.Perm S3) :=
  G36Set ∪ G36Set.image (fun σ => σ * invPerm)

lemma g36Perm_injective : Function.Injective g36Perm := by
  intro gh₁ gh₂ h
  have h1 : ∀ x : S3, gh₁.1 * x * gh₁.2⁻¹ = gh₂.1 * x * gh₂.2⁻¹ := fun x =>
    congrFun (congrArg DFunLike.coe h) x
  have : ∀ gh₁ gh₂ : S3 × S3, (∀ x : S3, gh₁.1 * x * gh₁.2⁻¹ = gh₂.1 * x * gh₂.2⁻¹) → gh₁ = gh₂ := by
    decide
  exact this gh₁ gh₂ h1

/-- **Theorem 3, Part 1 (Group Structure)**:
- `G_36` acts faithfully on `S_3` with order 36;
- `H_18` has order 18 and preserves `A_3` and `O_3`;
- `A_3 × A_3` acts simply transitively on `A_3 × O_3`;
- `ι ∉ G_36`, `ι` normalizes `G_36` by swapping factors, and `|G_72| = 72`. -/
theorem g36_h18_g72_structure :
    Function.Injective g36Perm ∧
    G36Set.card = 36 ∧
    H18Set.card = 18 ∧
    invPerm ∉ G36Set ∧
    (∀ gh : S3 × S3, invPerm * g36Perm gh * invPerm = g36Perm (gh.2, gh.1)) ∧
    G72Set.card = 72 ∧
    (∀ a ∈ A3Finset, ∀ b ∈ O3Finset,
      ∃! gh : S3 × S3, gh.1 ∈ A3Finset ∧ gh.2 ∈ A3Finset ∧
        g36Perm gh a = s3_e ∧ g36Perm gh b = s3_t12) := by
  have hG36 : G36Set.card = 36 := by
    unfold G36Set
    rw [Finset.card_image_of_injective _ g36Perm_injective]
    decide
  have hH18 : H18Set.card = 18 := by
    unfold H18Set
    rw [Finset.card_image_of_injective _ g36Perm_injective]
    decide
  have hnot : invPerm ∉ G36Set := by
    intro hmem
    unfold G36Set at hmem
    rcases Finset.mem_image.mp hmem with ⟨gh, _, hgh⟩
    have h1 : ∀ x : S3, gh.1 * x * gh.2⁻¹ = x⁻¹ := fun x =>
      congrFun (congrArg DFunLike.coe hgh) x
    have hno : ∀ gh : S3 × S3, ¬ (∀ x : S3, gh.1 * x * gh.2⁻¹ = x⁻¹) := by decide
    exact hno gh h1
  have hdisj : Disjoint G36Set (G36Set.image (fun σ => σ * invPerm)) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    rcases Finset.mem_image.mp h2 with ⟨τ, hτ, rfl⟩
    unfold G36Set at h1 hτ
    rcases Finset.mem_image.mp h1 with ⟨gh1, _, hgh1⟩
    rcases Finset.mem_image.mp hτ with ⟨gh2, _, hgh2⟩
    have hinv : invPerm = g36Perm (gh2.1⁻¹ * gh1.1, gh2.2⁻¹ * gh1.2) := by
      have hmul : g36Perm gh2 * invPerm = g36Perm gh1 := by rw [hgh2, hgh1]
      have hmul2 : invPerm = (g36Perm gh2)⁻¹ * g36Perm gh1 := by
        rw [← hmul, inv_mul_cancel_left]
      have : (g36Perm gh2)⁻¹ * g36Perm gh1 = g36Perm (gh2.1⁻¹ * gh1.1, gh2.2⁻¹ * gh1.2) := by
        ext y; simp [g36Perm, mul_assoc]
      rw [← this, ← hmul2]
    apply hnot
    rw [hinv]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hG72 : G72Set.card = 72 := by
    unfold G72Set
    rw [Finset.card_union_of_disjoint hdisj]
    have hinj : Function.Injective (fun σ : Equiv.Perm S3 => σ * invPerm) :=
      fun _ _ h => mul_right_cancel h
    rw [Finset.card_image_of_injective _ hinj, hG36]
  have htrans : ∀ a ∈ A3Finset, ∀ b ∈ O3Finset,
      ∃! gh : S3 × S3, gh.1 ∈ A3Finset ∧ gh.2 ∈ A3Finset ∧
        g36Perm gh a = s3_e ∧ g36Perm gh b = s3_t12 := by
    have hdec : ∀ a ∈ A3Finset, ∀ b ∈ O3Finset,
        (Finset.univ.filter (fun gh : S3 × S3 =>
          gh.1 ∈ A3Finset ∧ gh.2 ∈ A3Finset ∧ g36Perm gh a = s3_e ∧ g36Perm gh b = s3_t12)).card = 1 := by
      decide
    intro a ha b hb
    rcases Finset.card_eq_one.mp (hdec a ha b hb) with ⟨gh, hgh⟩
    refine ⟨gh, ?_, ?_⟩
    · have : gh ∈ Finset.univ.filter (fun gh : S3 × S3 =>
          gh.1 ∈ A3Finset ∧ gh.2 ∈ A3Finset ∧ g36Perm gh a = s3_e ∧ g36Perm gh b = s3_t12) := by
        rw [hgh]; simp
      exact (Finset.mem_filter.mp this).2
    · intro gh' hgh'
      have : gh' ∈ ({gh} : Finset (S3 × S3)) := by
        rw [← hgh]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgh'⟩
      exact Finset.mem_singleton.mp this
  refine ⟨g36Perm_injective, hG36, hH18, hnot, ?_, hG72, htrans⟩
  intro gh; ext x; simp [invPerm, g36Perm, mul_assoc]

/-! ### Multiplicity vectors, sorted triples, and exact `G_72` / `G_36` orbit classification -/

/-- Sort three natural numbers in non-decreasing order. -/
def sort3 (x y z : ℕ) : ℕ × ℕ × ℕ :=
  let a := min x (min y z)
  let c := max x (max y z)
  let b := x + y + z - a - c
  (a, b, c)

/-- Total lexicographic order on `ℕ × ℕ × ℕ` (used to canonicalize unordered pairs `{a, b}`). -/
def lexLe3 (a b : ℕ × ℕ × ℕ) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2))))

lemma lexLe3_total_antisym (a b : ℕ × ℕ × ℕ) :
    (lexLe3 a b = true ∧ lexLe3 b a = true → a = b) ∧
    (lexLe3 a b = false → lexLe3 b a = true) := by
  unfold lexLe3
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2⟩; ext <;> dsimp only <;> omega
  · intro h; omega

/-- Multiplicity vector `c(π) : S_3 → ℕ` of `π : Fin n → S_3`. -/
def multVec {n : ℕ} (π : Fin n → S3) (p : S3) : ℕ :=
  (Finset.univ.filter (fun j => π j = p)).card

/-- Sorted even triple `a = (a_0 ≤ a_1 ≤ a_2)` of a multiplicity function `c : S_3 → ℕ`. -/
def evenTriple (c : S3 → ℕ) : ℕ × ℕ × ℕ :=
  sort3 (c s3_e) (c s3_c) (c s3_c2)

/-- Sorted odd triple `b = (b_0 ≤ b_1 ≤ b_2)` of a multiplicity function `c : S_3 → ℕ`. -/
def oddTriple (c : S3 → ℕ) : ℕ × ℕ × ℕ :=
  sort3 (c s3_t01) (c s3_t02) (c s3_t12)

/-- Canonical `G_72` invariant: unordered pair `{a, b}` ordered lexicographically. -/
def canonG72 (c : S3 → ℕ) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  let a := evenTriple c
  let b := oddTriple c
  if lexLe3 a b then (a, b) else (b, a)

lemma sort3_spec (x y z : ℕ) :
    (sort3 x y z).1 ≤ (sort3 x y z).2.1 ∧
    (sort3 x y z).2.1 ≤ (sort3 x y z).2.2 ∧
    (sort3 x y z).1 + (sort3 x y z).2.1 + (sort3 x y z).2.2 = x + y + z ∧
    (sort3 x y z).2.2 = max x (max y z) := by
  unfold sort3
  dsimp only
  omega

/-- The sorted triple of three numbers is invariant under any permutation of the three inputs. -/
lemma sort3_perm_inv (x y z : ℕ) :
    sort3 x z y = sort3 x y z ∧
    sort3 y x z = sort3 x y z ∧
    sort3 y z x = sort3 x y z ∧
    sort3 z x y = sort3 x y z ∧
    sort3 z y x = sort3 x y z := by
  unfold sort3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> dsimp only <;> omega

/-- `G_72`-invariance of `canonG72`: for every `σ ∈ G72Set`, `canonG72 (c ∘ σ) = canonG72 c`. -/
lemma canonG72_invariant (c : S3 → ℕ) (σ : Equiv.Perm S3) (hσ : σ ∈ G72Set) :
    canonG72 (c ∘ σ) = canonG72 c := by
  -- Every σ ∈ G72Set is either `g36Perm gh` or `g36Perm gh * invPerm`
  have hcase :
      (σ s3_e ∈ A3Finset ∧ σ s3_c ∈ A3Finset ∧ σ s3_c2 ∈ A3Finset ∧
       σ s3_t01 ∈ O3Finset ∧ σ s3_t02 ∈ O3Finset ∧ σ s3_t12 ∈ O3Finset) ∨
      (σ s3_e ∈ O3Finset ∧ σ s3_c ∈ O3Finset ∧ σ s3_c2 ∈ O3Finset ∧
       σ s3_t01 ∈ A3Finset ∧ σ s3_t02 ∈ A3Finset ∧ σ s3_t12 ∈ A3Finset) := by
    have h36 : ∀ gh : S3 × S3,
        (g36Perm gh s3_e ∈ A3Finset ∧ g36Perm gh s3_c ∈ A3Finset ∧ g36Perm gh s3_c2 ∈ A3Finset ∧
         g36Perm gh s3_t01 ∈ O3Finset ∧ g36Perm gh s3_t02 ∈ O3Finset ∧ g36Perm gh s3_t12 ∈ O3Finset) ∨
        (g36Perm gh s3_e ∈ O3Finset ∧ g36Perm gh s3_c ∈ O3Finset ∧ g36Perm gh s3_c2 ∈ O3Finset ∧
         g36Perm gh s3_t01 ∈ A3Finset ∧ g36Perm gh s3_t02 ∈ A3Finset ∧ g36Perm gh s3_t12 ∈ A3Finset) := by
      decide
    have h72 : ∀ gh : S3 × S3,
        ((g36Perm gh * invPerm) s3_e ∈ A3Finset ∧ (g36Perm gh * invPerm) s3_c ∈ A3Finset ∧
         (g36Perm gh * invPerm) s3_c2 ∈ A3Finset ∧ (g36Perm gh * invPerm) s3_t01 ∈ O3Finset ∧
         (g36Perm gh * invPerm) s3_t02 ∈ O3Finset ∧ (g36Perm gh * invPerm) s3_t12 ∈ O3Finset) ∨
        ((g36Perm gh * invPerm) s3_e ∈ O3Finset ∧ (g36Perm gh * invPerm) s3_c ∈ O3Finset ∧
         (g36Perm gh * invPerm) s3_c2 ∈ O3Finset ∧ (g36Perm gh * invPerm) s3_t01 ∈ A3Finset ∧
         (g36Perm gh * invPerm) s3_t02 ∈ A3Finset ∧ (g36Perm gh * invPerm) s3_t12 ∈ A3Finset) := by
      decide
    unfold G72Set G36Set at hσ
    rcases Finset.mem_union.mp hσ with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨gh, _, rfl⟩; exact h36 gh
    · rcases Finset.mem_image.mp h2 with ⟨τ, hτ, rfl⟩
      rcases Finset.mem_image.mp hτ with ⟨gh, _, rfl⟩; exact h72 gh
  have hA3_eq : ∀ f : S3 → ℕ, ∀ p1 p2 p3 : S3,
      p1 ∈ A3Finset → p2 ∈ A3Finset → p3 ∈ A3Finset →
      p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      sort3 (f p1) (f p2) (f p3) = evenTriple f := by
    intro f p1 p2 p3 h1 h2 h3 h12 h13 h23
    simp only [A3Finset, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;>
      first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
            | rfl
            | exact (sort3_perm_inv _ _ _).1
            | exact (sort3_perm_inv _ _ _).2.1
            | exact (sort3_perm_inv _ _ _).2.2.1
            | exact (sort3_perm_inv _ _ _).2.2.2.1
            | exact (sort3_perm_inv _ _ _).2.2.2.2
  have hO3_eq : ∀ f : S3 → ℕ, ∀ p1 p2 p3 : S3,
      p1 ∈ O3Finset → p2 ∈ O3Finset → p3 ∈ O3Finset →
      p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      sort3 (f p1) (f p2) (f p3) = oddTriple f := by
    intro f p1 p2 p3 h1 h2 h3 h12 h13 h23
    simp only [O3Finset, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;>
      first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
            | rfl
            | exact (sort3_perm_inv _ _ _).1
            | exact (sort3_perm_inv _ _ _).2.1
            | exact (sort3_perm_inv _ _ _).2.2.1
            | exact (sort3_perm_inv _ _ _).2.2.2.1
            | exact (sort3_perm_inv _ _ _).2.2.2.2
  have hd_e1 : s3_e ≠ s3_c := by decide
  have hd_e2 : s3_e ≠ s3_c2 := by decide
  have hd_12 : s3_c ≠ s3_c2 := by decide
  have hd_o1 : s3_t01 ≠ s3_t02 := by decide
  have hd_o2 : s3_t01 ≠ s3_t12 := by decide
  have hd_o3 : s3_t02 ≠ s3_t12 := by decide
  rcases hcase with ⟨he1, he2, he3, ho1, ho2, ho3⟩ | ⟨he1, he2, he3, ho1, ho2, ho3⟩
  · have hE : evenTriple (c ∘ σ) = evenTriple c :=
      hA3_eq c (σ s3_e) (σ s3_c) (σ s3_c2) he1 he2 he3
        (σ.injective.ne hd_e1) (σ.injective.ne hd_e2) (σ.injective.ne hd_12)
    have hO : oddTriple (c ∘ σ) = oddTriple c :=
      hO3_eq c (σ s3_t01) (σ s3_t02) (σ s3_t12) ho1 ho2 ho3
        (σ.injective.ne hd_o1) (σ.injective.ne hd_o2) (σ.injective.ne hd_o3)
    unfold canonG72
    rw [hE, hO]
  · have hE : evenTriple (c ∘ σ) = oddTriple c :=
      hO3_eq c (σ s3_e) (σ s3_c) (σ s3_c2) he1 he2 he3
        (σ.injective.ne hd_e1) (σ.injective.ne hd_e2) (σ.injective.ne hd_12)
    have hO : oddTriple (c ∘ σ) = evenTriple c :=
      hA3_eq c (σ s3_t01) (σ s3_t02) (σ s3_t12) ho1 ho2 ho3
        (σ.injective.ne hd_o1) (σ.injective.ne hd_o2) (σ.injective.ne hd_o3)
    unfold canonG72
    rw [hE, hO]
    dsimp only
    cases h1 : lexLe3 (oddTriple c) (evenTriple c) <;>
    cases h2 : lexLe3 (evenTriple c) (oddTriple c)
    · exfalso; exact Bool.false_ne_true (h2.symm.trans ((lexLe3_total_antisym _ _).2 h1))
    · rfl
    · rfl
    · have heq := (lexLe3_total_antisym _ _).1 ⟨h1, h2⟩
      simp [heq]

/-- **Theorem 3, Part 1 (Split Criterion)**:
A `G_72`-orbit splits into two distinct `G_36`-orbits (equivalently, `c ∘ invPerm` is not in the
`G_36`-orbit of `c`) if and only if both `evenTriple c` and `oddTriple c` have strictly distinct
entries (`a_0 < a_1 < a_2` and `b_0 < b_1 < b_2`). -/
theorem g72_split_iff_strict (c : S3 → ℕ) :
    (∀ σ ∈ G36Set, c ∘ σ ≠ c ∘ invPerm) ↔
      (evenTriple c).1 < (evenTriple c).2.1 ∧ (evenTriple c).2.1 < (evenTriple c).2.2 ∧
      (oddTriple c).1 < (oddTriple c).2.1 ∧ (oddTriple c).2.1 < (oddTriple c).2.2 := by
  have hstrict : ∀ x y z : ℕ,
      ((sort3 x y z).1 < (sort3 x y z).2.1 ∧ (sort3 x y z).2.1 < (sort3 x y z).2.2) ↔
        (x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
    intro x y z; unfold sort3; dsimp only; omega
  unfold evenTriple oddTriple
  have hiff : ((sort3 (c s3_e) (c s3_c) (c s3_c2)).1 < (sort3 (c s3_e) (c s3_c) (c s3_c2)).2.1 ∧
      (sort3 (c s3_e) (c s3_c) (c s3_c2)).2.1 < (sort3 (c s3_e) (c s3_c) (c s3_c2)).2.2 ∧
      (sort3 (c s3_t01) (c s3_t02) (c s3_t12)).1 < (sort3 (c s3_t01) (c s3_t02) (c s3_t12)).2.1 ∧
      (sort3 (c s3_t01) (c s3_t02) (c s3_t12)).2.1 < (sort3 (c s3_t01) (c s3_t02) (c s3_t12)).2.2) ↔
      ((c s3_e ≠ c s3_c ∧ c s3_e ≠ c s3_c2 ∧ c s3_c ≠ c s3_c2) ∧
       (c s3_t01 ≠ c s3_t02 ∧ c s3_t01 ≠ c s3_t12 ∧ c s3_t02 ≠ c s3_t12)) := by
    rw [← hstrict, ← hstrict]; tauto
  rw [hiff]
  constructor
  · intro hnoswap
    have hmem_of : ∀ (a b : S3) (gh : S3 × S3),
        (∀ x : S3, (Equiv.swap a b * invPerm) x = g36Perm gh x) →
        Equiv.swap a b * invPerm ∈ G36Set := by
      intro a b gh heq
      have hpeq : Equiv.swap a b * invPerm = g36Perm gh := Equiv.ext heq
      rw [hpeq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ gh)
    have hstep : ∀ a b : S3, Equiv.swap a b * invPerm ∈ G36Set → c a ≠ c b := by
      intro a b hm h
      apply hnoswap (Equiv.swap a b * invPerm) hm
      ext x; simp only [Function.comp_apply, Equiv.Perm.coe_mul]
      by_cases hx1 : invPerm x = a
      · rw [hx1, Equiv.swap_apply_left]; exact h.symm
      · by_cases hx2 : invPerm x = b
        · rw [hx2, Equiv.swap_apply_right]; exact h
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    exact ⟨⟨hstep _ _ (hmem_of s3_e s3_c (s3_c2, s3_c) (by decide)),
            hstep _ _ (hmem_of s3_e s3_c2 (s3_c, s3_c2) (by decide)),
            hstep _ _ (hmem_of s3_c s3_c2 (s3_e, s3_e) (by decide))⟩,
           ⟨hstep _ _ (hmem_of s3_t01 s3_t02 (s3_t12, s3_t12) (by decide)),
            hstep _ _ (hmem_of s3_t01 s3_t12 (s3_t02, s3_t02) (by decide)),
            hstep _ _ (hmem_of s3_t02 s3_t12 (s3_t01, s3_t01) (by decide))⟩⟩
  · rintro ⟨⟨he12, he13, he23⟩, ⟨ho12, ho13, ho23⟩⟩ σ hσ heq
    have hτ : ∀ x : S3, c ((σ * invPerm) x) = c x := by
      intro x
      have hx := congrFun heq (invPerm x)
      simp only [Function.comp_apply, Equiv.Perm.coe_mul] at hx ⊢
      have hinv2 : invPerm (invPerm x) = x := inv_inv x
      rw [hinv2] at hx
      exact hx
    have hwitness : ∀ gh ∈ (Finset.univ : Finset (S3 × S3)),
        ∃ x ∈ (Finset.univ : Finset S3), ∃ y ∈ (Finset.univ : Finset S3),
          ((x ∈ A3Finset ∧ y ∈ A3Finset) ∨ (x ∈ O3Finset ∧ y ∈ O3Finset)) ∧
          x ≠ y ∧
          ((g36Perm gh * invPerm) x = y ∨ (g36Perm gh * invPerm) ((g36Perm gh * invPerm) x) = y) := by
      decide
    unfold G36Set at hσ
    rcases Finset.mem_image.mp hσ with ⟨gh, _, rfl⟩
    obtain ⟨x, _, y, _, hsame, hne, hstep⟩ := hwitness gh (Finset.mem_univ gh)
    have hceq : c x = c y := by
      rcases hstep with h1 | h2
      · rw [← h1, hτ]
      · rw [← h2, hτ, hτ]
    rcases hsame with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simp only [A3Finset, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | exact he12 hceq | exact he12 hceq.symm
              | exact he13 hceq | exact he13 hceq.symm | exact he23 hceq | exact he23 hceq.symm
    · simp only [O3Finset, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | exact ho12 hceq | exact ho12 hceq.symm
              | exact ho13 hceq | exact ho13 hceq.symm | exact ho23 hceq | exact ho23 hceq.symm

/-! ### Part 2: Pure `AME(n, d)` states and exact 3-copy contraction formula Eq. (15) -/

/-- Splice two configurations `u` on `S` and `w` on `Sᶜ` into a configuration on `Fin n`. -/
def splice {n d : ℕ} (S : Finset (Fin n)) (u : Fin n → Fin d) (w : Fin n → Fin d) : Fin n → Fin d :=
  fun j => if j ∈ S then u j else w j

/-- Reduced density matrix entry `⟨u_S | ρ_S | v_S⟩` of a pure state `|ψ⟩`. -/
def reducedDensity {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) (S : Finset (Fin n))
    (u v : {j : Fin n // j ∈ S} → Fin d) : ℂ :=
  ∑ w : {j : Fin n // j ∉ S} → Fin d,
    ψ (fun j => if h : j ∈ S then u ⟨j, h⟩ else w ⟨j, h⟩) *
    star (ψ (fun j => if h : j ∈ S then v ⟨j, h⟩ else w ⟨j, h⟩))

/-- A pure state `ψ : (Fin n → Fin d) → ℂ` is `AME(n, d)` if it is normalized and every reduced
density matrix on `|S| ≤ ⌊n / 2⌋` parties is maximally mixed `d^{-|S|} I_{d^{|S|}}`. -/
def IsAME (n d : ℕ) (ψ : (Fin n → Fin d) → ℂ) : Prop :=
  (∑ x : Fin n → Fin d, ψ x * star (ψ x) = 1) ∧
  ∀ S : Finset (Fin n), S.card ≤ n / 2 →
    ∀ u v : {j : Fin n // j ∈ S} → Fin d,
      reducedDensity ψ S u v = if u = v then ((d : ℂ) ^ S.card)⁻¹ else 0

/-- Two-copy swap trace `Tr(F_S (ρ ⊗ ρ)) = Tr(ρ_S^2)` for a pure state `|ψ⟩`. -/
def twoCopySwapTrace {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) (S : Finset (Fin n)) : ℂ :=
  ∑ x : Fin n → Fin d, ∑ y : Fin n → Fin d,
    ψ (splice S y x) * star (ψ x) * (ψ (splice S x y) * star (ψ y))

/-- Equivalence between `Fin n → Fin d` and the product of restrictions to `S` and `Sᶜ`. -/
def splitConfigEquiv (n d : ℕ) (S : Finset (Fin n)) :
    (Fin n → Fin d) ≃ ({j : Fin n // j ∈ S} → Fin d) × ({j : Fin n // j ∉ S} → Fin d) where
  toFun x := (fun j => x j.1, fun j => x j.1)
  invFun p j := if h : j ∈ S then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩
  left_inv x := by ext j; by_cases h : j ∈ S <;> simp [h]
  right_inv p := by ext ⟨j, hj⟩ <;> simp [hj]

/-- `twoCopySwapTrace ψ S = ∑ u v, reducedDensity ψ S u v * reducedDensity ψ S v u`. -/
lemma twoCopySwapTrace_eq_purity {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) (S : Finset (Fin n)) :
    twoCopySwapTrace ψ S =
      ∑ u : {j : Fin n // j ∈ S} → Fin d, ∑ v : {j : Fin n // j ∈ S} → Fin d,
        reducedDensity ψ S u v * reducedDensity ψ S v u := by
  unfold twoCopySwapTrace reducedDensity
  rw [← Equiv.sum_comp (splitConfigEquiv n d S).symm]
  simp_rw [← Equiv.sum_comp (splitConfigEquiv n d S).symm]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hs1 : ∀ (u v : {j : Fin n // j ∈ S} → Fin d) (w1 w2 : {j : Fin n // j ∉ S} → Fin d),
      splice S ((splitConfigEquiv n d S).symm (v, w2)) ((splitConfigEquiv n d S).symm (u, w1)) =
      fun j => if h : j ∈ S then v ⟨j, h⟩ else w1 ⟨j, h⟩ := by
    intro u v w1 w2; ext j; unfold splice splitConfigEquiv; by_cases h : j ∈ S <;> simp [h]
  have hs2 : ∀ (u v : {j : Fin n // j ∈ S} → Fin d) (w1 w2 : {j : Fin n // j ∉ S} → Fin d),
      splice S ((splitConfigEquiv n d S).symm (u, w1)) ((splitConfigEquiv n d S).symm (v, w2)) =
      fun j => if h : j ∈ S then u ⟨j, h⟩ else w2 ⟨j, h⟩ := by
    intro u v w1 w2; ext j; unfold splice splitConfigEquiv; by_cases h : j ∈ S <;> simp [h]
  calc ∑ u : {j : Fin n // j ∈ S} → Fin d, ∑ w1 : {j : Fin n // j ∉ S} → Fin d,
        ∑ v : {j : Fin n // j ∈ S} → Fin d, ∑ w2 : {j : Fin n // j ∉ S} → Fin d,
        ψ (splice S ((splitConfigEquiv n d S).symm (v, w2)) ((splitConfigEquiv n d S).symm (u, w1))) *
        star (ψ ((splitConfigEquiv n d S).symm (u, w1))) *
        (ψ (splice S ((splitConfigEquiv n d S).symm (u, w1)) ((splitConfigEquiv n d S).symm (v, w2))) *
        star (ψ ((splitConfigEquiv n d S).symm (v, w2))))
      = ∑ u : {j : Fin n // j ∈ S} → Fin d, ∑ v : {j : Fin n // j ∈ S} → Fin d,
        ∑ w1 : {j : Fin n // j ∉ S} → Fin d, ∑ w2 : {j : Fin n // j ∉ S} → Fin d,
        (ψ (fun j => if h : j ∈ S then v ⟨j, h⟩ else w1 ⟨j, h⟩) *
          star (ψ (fun j => if h : j ∈ S then u ⟨j, h⟩ else w1 ⟨j, h⟩))) *
        (ψ (fun j => if h : j ∈ S then u ⟨j, h⟩ else w2 ⟨j, h⟩) *
          star (ψ (fun j => if h : j ∈ S then v ⟨j, h⟩ else w2 ⟨j, h⟩))) := by
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        apply Finset.sum_congr rfl; intro w1 _
        apply Finset.sum_congr rfl; intro w2 _
        rw [hs1 u v w1 w2, hs2 u v w1 w2]
        rfl
    _ = ∑ u : {j : Fin n // j ∈ S} → Fin d, ∑ v : {j : Fin n // j ∈ S} → Fin d,
        (∑ w1 : {j : Fin n // j ∉ S} → Fin d,
          ψ (fun j => if h : j ∈ S then v ⟨j, h⟩ else w1 ⟨j, h⟩) *
          star (ψ (fun j => if h : j ∈ S then u ⟨j, h⟩ else w1 ⟨j, h⟩))) *
        (∑ w2 : {j : Fin n // j ∉ S} → Fin d,
          ψ (fun j => if h : j ∈ S then u ⟨j, h⟩ else w2 ⟨j, h⟩) *
          star (ψ (fun j => if h : j ∈ S then v ⟨j, h⟩ else w2 ⟨j, h⟩))) := by
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _
        rw [Finset.sum_mul_sum]
    _ = _ := by
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _
        ring

/-- Schmidt symmetry of two-copy swap trace: `twoCopySwapTrace ψ S = twoCopySwapTrace ψ Sᶜ`. -/
lemma twoCopySwapTrace_compl {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) (S : Finset (Fin n)) :
    twoCopySwapTrace ψ S = twoCopySwapTrace ψ Sᶜ := by
  unfold twoCopySwapTrace
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  have h1 : splice S y x = splice Sᶜ x y := by
    ext j; unfold splice; by_cases h : j ∈ S <;> simp [h]
  have h2 : splice S x y = splice Sᶜ y x := by
    ext j; unfold splice; by_cases h : j ∈ S <;> simp [h]
  rw [h1, h2]
  ring

/-- Eq. (1): Marginal purity of an `AME(n, d)` state:
`twoCopySwapTrace ψ S = d^{-min(|S|, n - |S|)}`. -/
lemma isAME_twoCopySwapTrace {n d : ℕ} (hd : 1 ≤ d) {ψ : (Fin n → Fin d) → ℂ}
    (hAME : IsAME n d ψ) (S : Finset (Fin n)) :
    twoCopySwapTrace ψ S = ((d : ℂ) ^ min S.card (n - S.card))⁻¹ := by
  have hle : ∀ T : Finset (Fin n), T.card ≤ n / 2 →
      twoCopySwapTrace ψ T = ((d : ℂ) ^ T.card)⁻¹ := by
    intro T hT
    rw [twoCopySwapTrace_eq_purity]
    have hred := hAME.2 T hT
    simp_rw [hred]
    have hsum : ∑ u : {j : Fin n // j ∈ T} → Fin d, ∑ v : {j : Fin n // j ∈ T} → Fin d,
        (if u = v then ((d : ℂ) ^ T.card)⁻¹ else 0) * (if v = u then ((d : ℂ) ^ T.card)⁻¹ else 0) =
        ∑ _u : {j : Fin n // j ∈ T} → Fin d, (((d : ℂ) ^ T.card)⁻¹) ^ 2 := by
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_eq_single u]
      · simp [sq]
      · intro v _ hvu; simp [hvu]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card ({j : Fin n // j ∈ T} → Fin d) = d ^ T.card := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [hcard, Nat.cast_pow]
    have hne : (d : ℂ) ^ T.card ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : d ≠ 0))
    field_simp [hne]
  rcases le_or_gt S.card (n / 2) with h | h
  · have hmin : min S.card (n - S.card) = S.card := Nat.min_eq_left (by omega)
    rw [hmin]
    exact hle S h
  · rw [twoCopySwapTrace_compl]
    have hc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hmin : min S.card (n - S.card) = n - S.card := Nat.min_eq_right (by omega)
    rw [hmin, ← hc]
    exact hle Sᶜ (by omega)

/-- Eq. (16): Three-copy trace `Tr(P_π ρ^{⊗ 3})` for a pure state `ψ` and `π : Fin n → S_3`. -/
def threeCopyTrace {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) (π : Fin n → S3) : ℂ :=
  ∑ i : Fin 3 → Fin n → Fin d,
    ∏ c : Fin 3, ψ (fun j => i (π j c) j) * star (ψ (i c))

/-- Eq. (13): `G_36`-invariance of `threeCopyTrace` for any pure state `ψ`. -/
theorem threeCopyTrace_g36_inv {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) (π : Fin n → S3) (g h : S3) :
    threeCopyTrace ψ (fun j => g * π j * h⁻¹) = threeCopyTrace ψ π := by
  unfold threeCopyTrace
  let eI : (Fin 3 → Fin n → Fin d) ≃ (Fin 3 → Fin n → Fin d) :=
    Equiv.arrowCongr g (Equiv.refl _)
  rw [← Equiv.sum_comp eI]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [Finset.prod_mul_distrib]
  congr 1
  · rw [← Equiv.prod_comp h]
    apply Finset.prod_congr rfl
    intro c _
    congr 1
    funext j
    simp [eI, Equiv.arrowCongr]
  · rw [← Equiv.prod_comp g]
    apply Finset.prod_congr rfl
    intro c _
    congr 1; congr 1
    simp [eI, Equiv.arrowCongr]

/-- Party-permutation invariance of `threeCopyTrace`. -/
lemma threeCopyTrace_party_perm {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) (π : Fin n → S3)
    (σ : Equiv.Perm (Fin n)) :
    threeCopyTrace (fun x => ψ (x ∘ σ)) (π ∘ σ.symm) = threeCopyTrace ψ π := by
  unfold threeCopyTrace
  let eI : (Fin 3 → Fin n → Fin d) ≃ (Fin 3 → Fin n → Fin d) :=
    { toFun := fun i c j => i c (σ.symm j)
      invFun := fun i c j => i c (σ j)
      left_inv := fun i => by ext c j; simp
      right_inv := fun i => by ext c j; simp }
  rw [← Equiv.sum_comp eI]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro c _
  congr 1
  · dsimp only [eI]; congr 1; funext j; simp
  · congr 1; dsimp only [eI]; congr 1; funext j; simp

/-- Complex conjugation / inversion identity:
`threeCopyTrace (fun x => star (ψ x)) π = threeCopyTrace ψ (fun j => (π j)⁻¹)`. -/
lemma threeCopyTrace_conj {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) (π : Fin n → S3) :
    threeCopyTrace (fun x => star (ψ x)) π = threeCopyTrace ψ (fun j => (π j)⁻¹) := by
  unfold threeCopyTrace
  let eI : (Fin 3 → Fin n → Fin d) ≃ (Fin 3 → Fin n → Fin d) :=
    { toFun := fun i c j => i (π j c) j
      invFun := fun i c j => i ((π j)⁻¹ c) j
      left_inv := fun i => by ext c j; simp
      right_inv := fun i => by ext c j; simp }
  rw [← Equiv.sum_comp eI.symm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro c _
  simp only [star_star, eI, Equiv.coe_fn_symm_mk]
  rw [mul_comm]
  congr 1
  congr 1
  congr 1
  funext j
  simp

/-- Contraction lemma when `F := {j | π j 0 = 0}` has `|F| ≥ ⌈n / 2⌉` (so `|Fᶜ| ≤ ⌊n / 2⌋`). -/
lemma threeCopyTrace_contract_aligned {n d : ℕ} (hd : 1 ≤ d) {ψ : (Fin n → Fin d) → ℂ}
    (hAME : IsAME n d ψ) (π : Fin n → S3)
    (hF : (Finset.univ.filter (fun j => π j 0 ≠ 0)).card ≤ n / 2) :
    let Fc := Finset.univ.filter (fun j => π j 0 ≠ 0)
    let Sswap := Finset.univ.filter (fun j => π j = s3_t12 ∨ π j = s3_c ∨ π j = s3_c2)
    threeCopyTrace ψ π =
      ((d : ℂ) ^ (Fc.card + min Sswap.card (n - Sswap.card)))⁻¹ := by
  intro Fc Sswap
  let d0 : Fin d := ⟨0, hd⟩
  unfold threeCopyTrace
  let e3 : (Fin 3 → Fin n → Fin d) ≃ (Fin n → Fin d) × ((Fin n → Fin d) × (Fin n → Fin d)) :=
    { toFun := fun i => (i 0, (i 1, i 2))
      invFun := fun p c => match c with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun i => by ext c; fin_cases c <;> rfl
      right_inv := fun p => by rfl }
  rw [← Equiv.sum_comp e3.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x1; rw [Finset.sum_comm]
  have hinner : ∀ x1 x2 : Fin n → Fin d,
      ∑ x0 : Fin n → Fin d,
        ∏ c : Fin 3, ψ (fun j => e3.symm (x0, (x1, x2)) (π j c) j) *
          star (ψ (e3.symm (x0, (x1, x2)) c)) =
      ((d : ℂ) ^ Fc.card)⁻¹ *
        (ψ (splice Sswap x2 x1) * star (ψ x1) * (ψ (splice Sswap x1 x2) * star (ψ x2))) := by
    intro x1 x2
    rw [← Equiv.sum_comp (splitConfigEquiv n d Fc).symm, Fintype.sum_prod_type]
    have hprod3 : ∀ f : Fin 3 → ℂ, ∏ c : Fin 3, f c = f 0 * (f 1 * f 2) := by
      intro f; rw [Fin.prod_univ_three]; ring
    simp_rw [hprod3]
    have hpull : ∀ u : {j : Fin n // j ∈ Fc} → Fin d,
        ∑ w : {j : Fin n // j ∉ Fc} → Fin d,
          (ψ (fun j => e3.symm ((splitConfigEquiv n d Fc).symm (u, w), (x1, x2)) (π j 0) j) *
            star (ψ ((splitConfigEquiv n d Fc).symm (u, w)))) *
          ((ψ (fun j => e3.symm ((splitConfigEquiv n d Fc).symm (u, w), (x1, x2)) (π j 1) j) *
            star (ψ x1)) *
           (ψ (fun j => e3.symm ((splitConfigEquiv n d Fc).symm (u, w), (x1, x2)) (π j 2) j) *
            star (ψ x2))) =
        reducedDensity ψ Fc
          (fun j => e3.symm ((splitConfigEquiv n d Fc).symm (u, fun _ => d0), (x1, x2)) (π j.1 0) j.1)
          u *
        ((ψ (fun j => e3.symm ((splitConfigEquiv n d Fc).symm (u, fun _ => d0), (x1, x2)) (π j 1) j) *
          star (ψ x1)) *
         (ψ (fun j => e3.symm ((splitConfigEquiv n d Fc).symm (u, fun _ => d0), (x1, x2)) (π j 2) j) *
          star (ψ x2))) := by
      intro u
      unfold reducedDensity
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      congr 1
      · congr 1
        congr 1
        ext j
        by_cases hj : j ∈ Fc
        · simp only [hj, ↓reduceDIte]
          have hne0 : π j 0 ≠ 0 := (Finset.mem_filter.mp hj).2
          cases hval : π j 0 using Fin.cases with
          | zero => exact absurd hval hne0
          | succ r => fin_cases r <;> rfl
        · simp only [hj, ↓reduceDIte]
          have heq0 : π j 0 = 0 := by
            by_contra hne
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          rw [heq0]
          simp [e3, splitConfigEquiv, hj]
      · congr 1
        · congr 1; congr 1; ext j
          by_cases h1 : π j 1 = 0
          · have hj : j ∈ Fc := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ j, ?_⟩
              intro h0
              have := (π j).injective (h0.trans h1.symm)
              exact absurd this (by decide)
            rw [h1]; simp [e3, splitConfigEquiv, hj]
          · cases hval : π j 1 using Fin.cases with
            | zero => exact absurd hval h1
            | succ r => fin_cases r <;> rfl
        · congr 1; congr 1; ext j
          by_cases h2 : π j 2 = 0
          · have hj : j ∈ Fc := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ j, ?_⟩
              intro h0
              have := (π j).injective (h0.trans h2.symm)
              exact absurd this (by decide)
            rw [h2]; simp [e3, splitConfigEquiv, hj]
          · cases hval : π j 2 using Fin.cases with
            | zero => exact absurd hval h2
            | succ r => fin_cases r <;> rfl
    have hsum_pull : ∑ u : {j : Fin n // j ∈ Fc} → Fin d, ∑ w : {j : Fin n // j ∉ Fc} → Fin d,
        (ψ (fun j => e3.symm ((splitConfigEquiv n d Fc).symm (u, w), (x1, x2)) (π j 0) j) *
          star (ψ (e3.symm ((splitConfigEquiv n d Fc).symm (u, w), (x1, x2)) 0))) *
        ((ψ (fun j => e3.symm ((splitConfigEquiv n d Fc).symm (u, w), (x1, x2)) (π j 1) j) *
          star (ψ (e3.symm ((splitConfigEquiv n d Fc).symm (u, w), (x1, x2)) 1))) *
         (ψ (fun j => e3.symm ((splitConfigEquiv n d Fc).symm (u, w), (x1, x2)) (π j 2) j) *
          star (ψ (e3.symm ((splitConfigEquiv n d Fc).symm (u, w), (x1, x2)) 2)))) =
        ∑ u : {j : Fin n // j ∈ Fc} → Fin d,
          reducedDensity ψ Fc
            (fun j => e3.symm ((splitConfigEquiv n d Fc).symm (u, fun _ => d0), (x1, x2)) (π j.1 0) j.1)
            u *
          ((ψ (fun j => e3.symm ((splitConfigEquiv n d Fc).symm (u, fun _ => d0), (x1, x2)) (π j 1) j) *
            star (ψ x1)) *
           (ψ (fun j => e3.symm ((splitConfigEquiv n d Fc).symm (u, fun _ => d0), (x1, x2)) (π j 2) j) *
            star (ψ x2))) :=
      Finset.sum_congr rfl (fun u _ => hpull u)
    rw [hsum_pull]
    let u0 : {j : Fin n // j ∈ Fc} → Fin d := fun j =>
      e3.symm ((fun _ => d0), (x1, x2)) (π j.1 0) j.1
    have hu_eq : ∀ u : {j : Fin n // j ∈ Fc} → Fin d,
        (fun j : {j : Fin n // j ∈ Fc} =>
          e3.symm ((splitConfigEquiv n d Fc).symm (u, fun _ => d0), (x1, x2)) (π j.1 0) j.1) = u0 := by
      intro u; ext j
      have hne0 : π j.1 0 ≠ 0 := (Finset.mem_filter.mp j.2).2
      dsimp only [u0]
      cases hval : π j.1 0 using Fin.cases with
      | zero => exact absurd hval hne0
      | succ r => fin_cases r <;> rfl
    simp_rw [hu_eq, hAME.2 Fc hF]
    rw [Finset.sum_eq_single u0]
    · simp only [↓reduceIte]
      congr 1
      have hsub1 : (fun j => e3.symm ((splitConfigEquiv n d Fc).symm (u0, fun _ => d0), (x1, x2)) (π j 1) j) =
          splice Sswap x2 x1 := by
        ext j
        have hbool : ∀ p : S3,
            (if p 1 = 0 then decide (p 0 = 1) else decide (p 1 = 1)) =
            !decide (p = s3_t12 ∨ p = s3_c ∨ p = s3_c2) := by decide
        have hif_eq : ∀ (b1 b2 : Bool) (y1 y2 : Fin d),
            b1 = !b2 → (if b1 = true then y1 else y2) = (if b2 = true then y2 else y1) := by
          intro b1 b2 y1 y2 h; cases b1 <;> cases b2 <;> simp_all
        have hcase : (if π j 1 = 0 then (if π j 0 = 1 then x1 j else x2 j)
            else if π j 1 = 1 then x1 j else x2 j) =
            (if π j = s3_t12 ∨ π j = s3_c ∨ π j = s3_c2 then x2 j else x1 j) := by
          have h1 := hif_eq _ _ (x1 j) (x2 j) (hbool (π j))
          by_cases hp1 : π j 1 = 0
          · simpa [hp1] using h1
          · simpa [hp1] using h1
        have hlhs : e3.symm ((splitConfigEquiv n d Fc).symm (u0, fun _ => d0), (x1, x2)) (π j 1) j =
            if π j 1 = 0 then (if π j 0 = 1 then x1 j else x2 j)
            else if π j 1 = 1 then x1 j else x2 j := by
          by_cases h1 : π j 1 = 0
          · have hj : j ∈ Fc := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ j, fun h0 => ?_⟩
              exact absurd ((π j).injective (h0.trans h1.symm)) (by decide)
            have h0ne : π j 0 ≠ 0 := (Finset.mem_filter.mp hj).2
            rw [h1]; simp only [↓reduceIte]
            change (if h : j ∈ Fc then u0 ⟨j, h⟩ else d0) = _
            simp only [hj, ↓reduceDIte]
            dsimp only [u0]
            generalize hc0 : π j 0 = c0
            fin_cases c0
            · exact absurd hc0 h0ne
            · rfl
            · rfl
          · simp only [h1, ↓reduceIte]
            generalize hc1 : π j 1 = c1
            fin_cases c1
            · exact absurd hc1 h1
            · rfl
            · rfl
        rw [hlhs, hcase]
        simp [splice, Sswap]
      have hsub2 : (fun j => e3.symm ((splitConfigEquiv n d Fc).symm (u0, fun _ => d0), (x1, x2)) (π j 2) j) =
          splice Sswap x1 x2 := by
        ext j
        have hbool : ∀ p : S3,
            (if p 2 = 0 then decide (p 0 = 1) else decide (p 2 = 1)) =
            decide (p = s3_t12 ∨ p = s3_c ∨ p = s3_c2) := by decide
        have hif_eq : ∀ (b1 b2 : Bool) (y1 y2 : Fin d),
            b1 = b2 → (if b1 = true then y1 else y2) = (if b2 = true then y1 else y2) := by
          intro b1 b2 y1 y2 h; rw [h]
        have hcase : (if π j 2 = 0 then (if π j 0 = 1 then x1 j else x2 j)
            else if π j 2 = 1 then x1 j else x2 j) =
            (if π j = s3_t12 ∨ π j = s3_c ∨ π j = s3_c2 then x1 j else x2 j) := by
          have h1 := hif_eq _ _ (x1 j) (x2 j) (hbool (π j))
          by_cases hp2 : π j 2 = 0
          · simpa [hp2] using h1
          · simpa [hp2] using h1
        have hlhs : e3.symm ((splitConfigEquiv n d Fc).symm (u0, fun _ => d0), (x1, x2)) (π j 2) j =
            if π j 2 = 0 then (if π j 0 = 1 then x1 j else x2 j)
            else if π j 2 = 1 then x1 j else x2 j := by
          by_cases h2 : π j 2 = 0
          · have hj : j ∈ Fc := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ j, fun h0 => ?_⟩
              exact absurd ((π j).injective (h0.trans h2.symm)) (by decide)
            have h0ne : π j 0 ≠ 0 := (Finset.mem_filter.mp hj).2
            rw [h2]; simp only [↓reduceIte]
            change (if h : j ∈ Fc then u0 ⟨j, h⟩ else d0) = _
            simp only [hj, ↓reduceDIte]
            dsimp only [u0]
            generalize hc0 : π j 0 = c0
            fin_cases c0
            · exact absurd hc0 h0ne
            · rfl
            · rfl
          · simp only [h2, ↓reduceIte]
            generalize hc2 : π j 2 = c2
            fin_cases c2
            · exact absurd hc2 h2
            · rfl
            · rfl
        rw [hlhs, hcase]
        simp [splice, Sswap]
      rw [hsub1, hsub2]
    · intro u _ hu; simp [hu.symm]
    · intro hu; exact absurd (Finset.mem_univ u0) hu
  simp_rw [hinner]
  simp_rw [← Finset.mul_sum]
  change ((d : ℂ) ^ Fc.card)⁻¹ * twoCopySwapTrace ψ Sswap = _
  rw [isAME_twoCopySwapTrace hd hAME Sswap, pow_add, mul_inv]

/-- **Theorem 3, Part 2 (Exact Contraction Formula Eq. (15))**:
For any pure `AME(n, d)` state `ψ` and any `π : Fin n → S_3` whose sorted triples
`a = evenTriple (multVec π)` and `b = oddTriple (multVec π)` satisfy `a.2.2 + b.2.2 ≥ (n + 1) / 2`,
`threeCopyTrace ψ π = d^{-(n - a_2 - b_2) - min(s, n - s)}` where `s = a_0 + a_1 + b_2`. -/
theorem threeCopyTrace_contraction {n d : ℕ} (hd : 1 ≤ d) {ψ : (Fin n → Fin d) → ℂ}
    (hAME : IsAME n d ψ) (π : Fin n → S3)
    (hbound : (n + 1) / 2 ≤ (evenTriple (multVec π)).2.2 + (oddTriple (multVec π)).2.2) :
    let a := evenTriple (multVec π)
    let b := oddTriple (multVec π)
    let s := a.1 + a.2.1 + b.2.2
    threeCopyTrace ψ π = ((d : ℂ) ^ ((n - a.2.2 - b.2.2) + min s (n - s)))⁻¹ := by
  intro a b s
  have hmaxA : ∃ pA ∈ A3Finset, multVec π pA = a.2.2 := by
    have ha := (sort3_spec (multVec π s3_e) (multVec π s3_c) (multVec π s3_c2)).2.2.2
    change a.2.2 = max (multVec π s3_e) (max (multVec π s3_c) (multVec π s3_c2)) at ha
    rcases max_choice (multVec π s3_e) (max (multVec π s3_c) (multVec π s3_c2)) with h1 | h1
    · exact ⟨s3_e, by decide, (ha.trans h1).symm⟩
    · rcases max_choice (multVec π s3_c) (multVec π s3_c2) with h2 | h2
      · exact ⟨s3_c, by decide, (ha.trans (h1.trans h2)).symm⟩
      · exact ⟨s3_c2, by decide, (ha.trans (h1.trans h2)).symm⟩
  have hmaxO : ∃ pO ∈ O3Finset, multVec π pO = b.2.2 := by
    have hb := (sort3_spec (multVec π s3_t01) (multVec π s3_t02) (multVec π s3_t12)).2.2.2
    change b.2.2 = max (multVec π s3_t01) (max (multVec π s3_t02) (multVec π s3_t12)) at hb
    rcases max_choice (multVec π s3_t01) (max (multVec π s3_t02) (multVec π s3_t12)) with h1 | h1
    · exact ⟨s3_t01, by decide, (hb.trans h1).symm⟩
    · rcases max_choice (multVec π s3_t02) (multVec π s3_t12) with h2 | h2
      · exact ⟨s3_t02, by decide, (hb.trans (h1.trans h2)).symm⟩
      · exact ⟨s3_t12, by decide, (hb.trans (h1.trans h2)).symm⟩
  obtain ⟨pA, hpA, hmultA⟩ := hmaxA
  obtain ⟨pO, hpO, hmultO⟩ := hmaxO
  obtain ⟨⟨g, h⟩, ⟨hgA, hhA, hge, hgo⟩, _⟩ := g36_h18_g72_structure.2.2.2.2.2.2 pA hpA pO hpO
  let π' : Fin n → S3 := fun j => g * π j * h⁻¹
  have htr : threeCopyTrace ψ π = threeCopyTrace ψ π' :=
    (threeCopyTrace_g36_inv ψ π g h).symm
  rw [htr]
  have hmult_eq : ∀ q : S3, multVec π' (g36Perm (g, h) q) = multVec π q := by
    intro q
    unfold multVec
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, π']
    exact (g36Perm (g, h)).injective.eq_iff
  have hpe : multVec π' s3_e = a.2.2 := by rw [← hge, hmult_eq, hmultA]
  have hpt12 : multVec π' s3_t12 = b.2.2 := by rw [← hgo, hmult_eq, hmultO]
  have hA3_mem : ∀ g h : S3, g ∈ A3Finset → h ∈ A3Finset →
      ∀ x : S3, g36Perm (g, h) x ∈ A3Finset ↔ x ∈ A3Finset := by
    decide
  have hA3_sum : multVec π' s3_e + multVec π' s3_c + multVec π' s3_c2 = a.1 + a.2.1 + a.2.2 := by
    have himg : A3Finset.image (g36Perm (g, h)) = A3Finset := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (hA3_mem g h hgA hhA x).mpr hx
      · intro hy
        refine ⟨(g36Perm (g, h)).symm y, ?_, (g36Perm (g, h)).apply_symm_apply y⟩
        rw [← hA3_mem g h hgA hhA, Equiv.apply_symm_apply]; exact hy
    have hsumA : ∑ p ∈ A3Finset, multVec π' p = ∑ p ∈ A3Finset, multVec π p := by
      conv_lhs => rw [← himg]
      rw [Finset.sum_image (fun x _ y _ hxy => (g36Perm (g, h)).injective hxy)]
      apply Finset.sum_congr rfl; intro q _; exact hmult_eq q
    have h1 : ∑ p ∈ A3Finset, multVec π' p = multVec π' s3_e + multVec π' s3_c + multVec π' s3_c2 := by
      unfold A3Finset
      have hd1 : s3_e ∉ ({s3_c, s3_c2} : Finset S3) := by decide
      have hd2 : s3_c ∉ ({s3_c2} : Finset S3) := by decide
      rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_singleton]; omega
    have h2 : ∑ p ∈ A3Finset, multVec π p = multVec π s3_e + multVec π s3_c + multVec π s3_c2 := by
      unfold A3Finset
      have hd1 : s3_e ∉ ({s3_c, s3_c2} : Finset S3) := by decide
      have hd2 : s3_c ∉ ({s3_c2} : Finset S3) := by decide
      rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_singleton]; omega
    have h3 := (sort3_spec (multVec π s3_e) (multVec π s3_c) (multVec π s3_c2)).2.2.1
    change a.1 + a.2.1 + a.2.2 = multVec π s3_e + multVec π s3_c + multVec π s3_c2 at h3
    omega
  have hFc_card : (Finset.univ.filter (fun j => π' j 0 ≠ 0)).card = n - a.2.2 - b.2.2 := by
    have hF_set : Finset.univ.filter (fun j => π' j 0 = 0) =
        Finset.univ.filter (fun j => π' j = s3_e) ∪ Finset.univ.filter (fun j => π' j = s3_t12) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have : ∀ p : S3, p 0 = 0 ↔ p = s3_e ∨ p = s3_t12 := by decide
      exact this (π' j)
    have hdisj : Disjoint (Finset.univ.filter (fun j => π' j = s3_e))
        (Finset.univ.filter (fun j => π' j = s3_t12)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact absurd (h1.2.symm.trans h2.2) (by decide)
    have hF_card : (Finset.univ.filter (fun j => π' j 0 = 0)).card = a.2.2 + b.2.2 := by
      rw [hF_set, Finset.card_union_of_disjoint hdisj]
      change multVec π' s3_e + multVec π' s3_t12 = a.2.2 + b.2.2
      rw [hpe, hpt12]
    have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j : Fin n => π' j 0 = 0)
    rw [Finset.card_univ, Fintype.card_fin, hF_card] at hcomp
    have hneq : (Finset.univ.filter (fun j : Fin n => π' j 0 ≠ 0)).card =
        (Finset.univ.filter (fun j : Fin n => ¬ π' j 0 = 0)).card := rfl
    rw [hneq]; omega
  have hSswap_card : (Finset.univ.filter (fun j => π' j = s3_t12 ∨ π' j = s3_c ∨ π' j = s3_c2)).card = s := by
    have hS_set : Finset.univ.filter (fun j => π' j = s3_t12 ∨ π' j = s3_c ∨ π' j = s3_c2) =
        Finset.univ.filter (fun j => π' j = s3_t12) ∪
        (Finset.univ.filter (fun j => π' j = s3_c) ∪ Finset.univ.filter (fun j => π' j = s3_c2)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [hS_set, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · change multVec π' s3_t12 + (multVec π' s3_c + multVec π' s3_c2) = a.1 + a.2.1 + b.2.2
      omega
    · rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_filter] at h1 h2
      exact absurd (h1.2.symm.trans h2.2) (by decide)
    · rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_filter] at h1
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h2
      rcases h2 with h2 | h2
      · exact absurd (h1.2.symm.trans h2.2) (by decide)
      · exact absurd (h1.2.symm.trans h2.2) (by decide)
  have hF_le : (Finset.univ.filter (fun j => π' j 0 ≠ 0)).card ≤ n / 2 := by
    rw [hFc_card]
    have hbound' : (n + 1) / 2 ≤ a.2.2 + b.2.2 := hbound
    omega
  rw [threeCopyTrace_contract_aligned hd hAME π' hF_le, hFc_card, hSswap_card]

/-! ### Part 3: Split-orbit bound and exact orbit counts -/

/-- **Theorem 3, Part 3 (Split-Orbit Bound)**:
Every split `G_72`-orbit (`a_0 < a_1 < a_2`, `b_0 < b_1 < b_2`) summing to `n` satisfies
`3 * (a_2 + b_2) ≥ n + 6`, hence `a_2 + b_2 ≥ (n + 1) / 2` for all `n ≤ 14`.
At `n = 15`, `{(1, 2, 3), (2, 3, 4)}` is split and unconstrained (`a_2 + b_2 = 7 < 8`). -/
theorem split_orbit_bound (n a0 a1 a2 b0 b1 b2 : ℕ)
    (hsum : a0 + a1 + a2 + b0 + b1 + b2 = n)
    (ha : a0 < a1 ∧ a1 < a2) (hb : b0 < b1 ∧ b1 < b2) :
    n + 6 ≤ 3 * (a2 + b2) ∧ (n ≤ 14 → (n + 1) / 2 ≤ a2 + b2) := by
  constructor <;> omega

theorem split_unconstrained_at_15 :
    let a := (1, 2, 3)
    let b := (2, 3, 4)
    a.1 < a.2.1 ∧ a.2.1 < a.2.2 ∧
    b.1 < b.2.1 ∧ b.2.1 < b.2.2 ∧
    a.1 + a.2.1 + a.2.2 + b.1 + b.2.1 + b.2.2 = 15 ∧
    a.2.2 + b.2.2 < (15 + 1) / 2 := by
  decide

/-- Executable enumeration of all 6-part compositions of `n` (as 6-tuples) for exact
orbit count verification at `n ∈ {2, 4, 6, 7, 8}`. -/
def comp6 (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range (n + 1)).flatMap fun c0 =>
  (List.range (n - c0 + 1)).flatMap fun c1 =>
  (List.range (n - c0 - c1 + 1)).flatMap fun c2 =>
  (List.range (n - c0 - c1 - c2 + 1)).flatMap fun c3 =>
  (List.range (n - c0 - c1 - c2 - c3 + 1)).map fun c4 =>
    (c0, c1, c2, c3, c4, n - c0 - c1 - c2 - c3 - c4)

/-- Canonical `G_72` orbit of a 6-tuple `(c0, c1, c2, c3, c4, c5)` using total lex order `lexLe3`. -/
def canonG72Tuple (c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  let a := sort3 c.1 c.2.1 c.2.2.1
  let b := sort3 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2
  if lexLe3 a b then (a, b) else (b, a)

/-- Whether a canonical `G_72` orbit splits into 2 `G_36` orbits. -/
def isSplitOrbit (o : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Bool :=
  decide (o.1.1 < o.1.2.1 ∧ o.1.2.1 < o.1.2.2 ∧ o.2.1 < o.2.2.1 ∧ o.2.2.1 < o.2.2.2)

/-- Whether a canonical `G_72` orbit is unconstrained by Eq. (15) at party count `n`. -/
def isUnconstrainedOrbit (n : ℕ) (o : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Bool :=
  decide (o.1.2.2 + o.2.2.2 < (n + 1) / 2)

/-- Direct canonical enumeration of all `G_72` orbits (unordered pairs `{a, b}` of sorted
triples summing to `n`, with `lexLe3 a b = true`), without quadratic deduplication. -/
def canonOrbs72 (n : ℕ) : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  (List.range (n + 1)).flatMap fun a0 =>
  (List.range (n + 1)).flatMap fun a1 =>
    if a0 ≤ a1 then
      (List.range (n + 1)).flatMap fun a2 =>
        if a1 ≤ a2 ∧ a0 + a1 + a2 ≤ n then
          let rem := n - a0 - a1 - a2
          (List.range (rem + 1)).flatMap fun b0 =>
          (List.range (rem + 1)).filterMap fun b1 =>
            if b0 ≤ b1 ∧ b0 + b1 ≤ rem then
              let b2 := rem - b0 - b1
              if b1 ≤ b2 && lexLe3 (a0, a1, a2) (b0, b1, b2) then
                some ((a0, a1, a2), (b0, b1, b2))
              else none
            else none
        else []
    else []

/-- Exact `(G_36_count, G_72_count, unconstrained_count)` from `canonOrbs72 n`. -/
def orbitCounts (n : ℕ) : ℕ × ℕ × ℕ :=
  let orbs72 := canonOrbs72 n
  let n72 := orbs72.length
  let nSplit := (orbs72.filter isSplitOrbit).length
  let nUncon := (orbs72.filter (isUnconstrainedOrbit n)).length
  (n72 + nSplit, n72, nUncon)

/-- **Theorem 3, Part 3 (Exact Orbit Counts)**:
The `(G_36, G_72, unconstrained)` orbit counts for `n ∈ {2, 4, 6, 7, 8}` are
`(3, 3, 0)`, `(10, 10, 0)`, `(27, 26, 2)`, `(38, 37, 6)`, and `(60, 57, 3)`. -/
theorem exact_orbit_counts :
    orbitCounts 2 = (3, 3, 0) ∧
    orbitCounts 4 = (10, 10, 0) ∧
    orbitCounts 6 = (27, 26, 2) ∧
    orbitCounts 7 = (38, 37, 6) ∧
    orbitCounts 8 = (60, 57, 3) := by
  decide

end InfoTheory.PaperProofs.AmeStatesInvariantBarriers
