import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedLambda
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedBudget

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


variable {a k n m J : ℕ}

def extend (a k : ℕ) : BitVector k →ₗ[ZMod 2] BitVector a where
  toFun x i := if h : i.val < k then x ⟨i.val,h⟩ else 0
  map_add' x y := by ext i; by_cases h : i.val < k <;> simp [h]
  map_smul' z x := by ext i; by_cases h : i.val < k <;> simp [h]

def initial (a k : ℕ) : BitSubspace a := LinearMap.range (extend a k)

lemma prefix_rank (h : k ≤ a) : rank (initial a k) = k := by
  have hi : Function.Injective (extend a k) := by
    intro x y hxy
    funext i
    have e := congrFun hxy ⟨i.val,by omega⟩
    simpa [extend] using e
  rw [initial,rank,LinearMap.finrank_range_of_inj hi]
  simp

lemma prefix_mono (h : n ≤ k) : initial a n ≤ initial a k := by
  rintro _ ⟨x,rfl⟩
  refine ⟨extend k n x,?_⟩
  funext i
  by_cases hi : i.val < k
  · simp [extend,hi]
  simp [extend,hi,show ¬i.val < n by omega]

def truncated (a m k : ℕ) (t δ : ℝ) : Pass a m :=
  ⟨initial a (cut m k t δ),t⟩

variable {K : Type} [Fintype K]

def buildInner (a m J : ℕ) (k : K → ℕ) (t : K → ℝ) (δ : ℝ) (rows : List (BitVector a)) :=
  construct (fun i => truncated a m (k i) (t i) δ) J rows

theorem nested (k : K → ℕ) (t : K → ℝ) (δ : ℝ)
    (rows : List (BitVector a)) (hl : ∀ v, v ∈ rows) (ha : a < m)
    (hf : 2*Fintype.card K < 2^m) (hk : ∀ i, k i ≤ a)
    (ht : ∀ i, t i ∈ Icc (0:ℝ) (1/2))
    (hd : 0 ≤ δ) (hc : ∀ i, δ ≤ c (t i)) (hJ : 2 ≤ J*δ) :
    let G := buildInner a m J k t δ rows
    Function.Injective G ∧ ∀ i (Y : Type) [DecidableEq Y] (proj : BitVector a → Y) y,
      ((localSet G (initial a (k i)) (t i) y).image proj).card ≤
        2^listExponent m (k i) J (t i) δ := by
  let P := fun i => truncated a m (k i) (t i) δ
  have hcut (i : K) : cut m (k i) (t i) δ ≤ k i := min_le_left _ _
  have he (i : K) : (rank (P i).V:ℝ) ≤ (c (P i).t-δ)*m := by
    simp only [P,truncated,prefix_rank ((hcut i).trans (hk i))]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (mul_nonneg (sub_nonneg.mpr (hc i)) (Nat.cast_nonneg _)))
  have hh := deterministic P rows hl ha hf ht he hJ
  refine ⟨hh.1,?_⟩
  intro i Y inst proj y
  have h := projected proj (construct P J rows) (prefix_mono (hcut i)) (hh.2 i) y
  rw [prefix_rank (hk i),prefix_rank ((hcut i).trans (hk i))] at h
  exact h


open Lean in
run_cmd do
  for n in #[``prefix_rank, ``prefix_mono, ``nested] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
end
