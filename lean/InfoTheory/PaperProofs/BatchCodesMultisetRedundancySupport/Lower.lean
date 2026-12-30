import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.ByContra
open Finset Module Lean
open scoped Classical
noncomputable section
namespace InfoTheory.PaperProofs.BatchLower
variable {F : Type*} [Field F] {I H : Type*} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H] {k : ℕ}

abbrev Enc (F I H : Type*) [Field F] := (I → F) →ₗ[F] (H → F)

/-- Arbitrary decoding from a coordinate set, expressed by constancy on fibers. -/
def Reads (E : Enc F I H) (R : Finset H) (i : I) : Prop :=
  ∀ x y, (∀ h ∈ R, E x h = E y h) → x i = y i

def Batch (E : Enc F I H) (k : ℕ) : Prop :=
  ∀ q : Fin k → I, ∃ R : Fin k → Finset H,
    (∀ s t, s ≠ t → Disjoint (R s) (R t)) ∧ ∀ t, Reads E (R t) (q t)

variable {E : Enc F I H}

def generator (E : Enc F I H) : (H → F) →ₗ[F] (I → F) :=
  LinearMap.pi fun i => ∑ h, (E (Pi.single i 1) h) • LinearMap.proj h

lemma generator_apply (a : H → F) (i : I) :
    generator E a i = ∑ h, E (Pi.single i 1) h * a h := by
  simp [generator, LinearMap.sum_apply]

theorem linearize {R : Finset H} {i : I} (h : Reads E R i) :
    ∃ a : H → F, (∀ j ∉ R, a j = 0) ∧ generator E a = Pi.single i 1 := by
  let P : Enc F I H := LinearMap.pi fun j =>
    if j ∈ R then (LinearMap.proj j).comp E else 0
  have hp : LinearMap.proj i ∈ LinearMap.range P.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    change x i = 0
    apply h x 0
    intro j hj
    simpa [P, hj] using congrFun (LinearMap.mem_ker.mp hx) j
  obtain ⟨g,hg⟩ := hp
  refine ⟨fun j => if j ∈ R then g (Pi.single j 1) else 0,
    fun j hj => by simp [hj], ?_⟩
  funext l
  rw [generator_apply]
  have hd : g (P (Pi.single l 1)) = (Pi.single i 1 : I → F) l := by
    change (P.dualMap g) (Pi.single l 1) = _
    rw [hg]
    simp [Pi.single_apply, eq_comm]
  rw [← hd]
  have hexp (v : H → F) : g v = ∑ j, v j * g (Pi.single j 1) := by
    conv => lhs; rw [← Finset.univ_sum_single v, map_sum]
    exact sum_congr rfl fun j _ => by
      rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hexp]
  exact sum_congr rfl fun j _ => by
    by_cases hj : j ∈ R <;> simp [P, hj]

theorem full_rank (b : Batch E k) (hk : 0 < k) :
    Function.Surjective (generator E) := by
  intro v
  have he (i : I) : ∃ a, generator E a = Pi.single i 1 := by
    obtain ⟨_,_,h⟩ := b (fun _ => i)
    obtain ⟨a,_,ha⟩ := linearize (h ⟨0,hk⟩)
    exact ⟨a,ha⟩
  choose a ha using he
  refine ⟨∑ i, v i • a i, ?_⟩
  simp only [map_sum, map_smul, ha]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem dimensions (b : Batch E k) (hk : 0 < k) :
    Fintype.card I ≤ Fintype.card H ∧
    finrank F (LinearMap.ker (generator E)) = Fintype.card H - Fintype.card I := by
  have h := (generator E).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (full_rank b hk), finrank_top, finrank_pi, finrank_pi] at h
  omega

theorem distance (b : Batch E k) {x : I → F} (hx : x ≠ 0) :
    k ≤ (univ.filter fun j => E x j ≠ 0).card := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨R,hR,hr⟩ := b (fun _ => i)
  have h (t : Fin k) : ∃ j ∈ R t, E x j ≠ 0 := by
    by_contra! h0
    exact hi (hr t x 0 fun j hj => by simp [h0 j hj])
  choose f hf hne using h
  have hin : Function.Injective f := by
    intro s t hst
    by_contra h
    exact disjoint_left.mp (hR s t h) (hf s) (hst.symm ▸ hf t)
  simpa [card_image_of_injective _ hin] using
    (card_le_card (show univ.image f ⊆ (univ.filter fun j => E x j ≠ 0) from by
      intro j hj
      obtain ⟨t,_,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,hne t⟩))

theorem singleton [Nonempty I] (b : Batch E k) (hk : 0 < k) :
    k - 1 ≤ Fintype.card H - Fintype.card I := by
  classical
  let i := Classical.arbitrary I
  have hkH : k ≤ (univ : Finset H).card :=
    (distance b (x := Pi.single i 1) (by
      intro h
      simpa using congrFun h i)).trans (card_filter_le _ _)
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (show k - 1 ≤ (univ : Finset H).card by omega)
  let P : Enc F I {j // j ∉ S} := LinearMap.pi fun j => (LinearMap.proj j.val).comp E
  have hin : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    have hs : (univ.filter fun j => E x j ≠ 0) ⊆ S := by
      intro j hj
      by_contra h
      exact (mem_filter.mp hj).2 (congrFun hx ⟨j,h⟩)
    have := (distance b hn).trans (card_le_card hs)
    omega
  have h := LinearMap.finrank_le_finrank_of_injective hin
  rw [finrank_pi, finrank_pi, Fintype.card_subtype_compl, Fintype.card_coe] at h
  rw [card_univ] at hkH
  omega

/-- Split the message coordinates into retained I and deleted J.
The parity coordinates P are unchanged. -/
theorem shorten {J : Type*} {P : Type*} [Fintype P] [DecidableEq P]
    (A : Enc F (I ⊕ J) ((I ⊕ J) ⊕ P)) (b : Batch A k)
    (sys : ∀ x i, A x (.inl i) = x i) :
    ∃ B : Enc F I (I ⊕ P), Batch B k ∧ (∀ x i, B x (.inl i) = x i) ∧
      ∀ x p, B x (.inr p) = A (Sum.elim x (fun _ => 0)) (.inr p) := by
  classical
  let pad : Enc F I (I ⊕ J) := LinearMap.pi (Sum.elim LinearMap.proj (fun _ => 0))
  let f : I ⊕ P → (I ⊕ J) ⊕ P := Sum.map Sum.inl id
  let B : Enc F I (I ⊕ P) := LinearMap.pi fun j =>
    (LinearMap.proj (f j)).comp (A.comp pad)
  refine ⟨B, ?_, fun x i => sys (pad x) (.inl i), ?_⟩
  · intro q
    obtain ⟨R,hR,hr⟩ := b (fun t => .inl (q t))
    refine ⟨fun t => univ.filter fun j => f j ∈ R t, ?_, ?_⟩
    · intro s t h
      exact disjoint_left.mpr fun _ hs ht =>
        disjoint_left.mp (hR s t h) (mem_filter.mp hs).2 (mem_filter.mp ht).2
    · intro t x y h
      apply hr t (pad x) (pad y)
      rintro ((i|j)|p) hj
      · exact h (.inl i) (mem_filter.mpr ⟨mem_univ _,hj⟩)
      · rw [sys, sys]; rfl
      · exact h (.inr p) (mem_filter.mpr ⟨mem_univ _,hj⟩)
  · intro x p
    have he : pad x = Sum.elim x (fun _ => 0) := by
      funext j
      cases j <;> rfl
    rw [← he]
    rfl

run_cmd do
  for result in [``generator_apply, ``linearize, ``full_rank, ``dimensions,
      ``distance, ``singleton, ``shorten] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BatchLower
