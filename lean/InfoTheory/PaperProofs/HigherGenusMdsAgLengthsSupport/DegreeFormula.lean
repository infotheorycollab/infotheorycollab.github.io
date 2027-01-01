module
public import Mathlib.RingTheory.RamificationInertia.Basic

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
open scoped Classical
open Finset

section

variable {W R S T U : Type*}
  [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Flat R S]
  [CommRing T] [IsDomain T] [CommRing U] [Algebra T U] [Module.Finite T U] [Module.Flat T U]
  (p : Ideal R) [p.IsPrime] (q : Ideal T) [q.IsPrime]
  [Fintype (p.primesOver S)] [Fintype (q.primesOver U)]

/-- The two finite flat fibers of equal rank give the weighted product formula,
once their primes are identified with the zeros and poles of the function. -/
theorem weightedOrderSum_of_finiteFlatFibers
    (a : W → ℤ) (degree : W → ℕ)
    (zeros : p.primesOver S ↪ W) (poles : q.primesOver U ↪ W)
    (disj : Disjoint (univ.map zeros) (univ.map poles))
    (hz : ∀ z, a (zeros z) = z.1.ramificationIdx R ∧ degree (zeros z) = z.1.inertiaDeg R)
    (hp : ∀ z, a (poles z) = -(z.1.ramificationIdx T : ℤ) ∧ degree (poles z) = z.1.inertiaDeg T)
    (houtside : ∀ w, w ∉ Set.range zeros → w ∉ Set.range poles → a w = 0)
    (hrank : Module.finrank R S = Module.finrank T U)
    (s : Finset W) : ∃ t : Finset W, s ⊆ t ∧ ∑ w ∈ t, a w * degree w = 0 := by
  classical
  let boundary := univ.map zeros ∪ univ.map poles
  have hboundary : (∑ w ∈ boundary, a w * degree w) = 0 := by
    change (∑ w ∈ univ.map zeros ∪ univ.map poles, a w * degree w) = 0
    rw [sum_union disj, sum_map, sum_map]
    simp_rw [ fun z => (hz z).1, fun z => (hz z).2,
      fun z => (hp z).1, fun z => (hp z).2, neg_mul, sum_neg_distrib]
    have hnat : (∑ z : p.primesOver S, z.1.ramificationIdx R * z.1.inertiaDeg R) =
        ∑ z : q.primesOver U, z.1.ramificationIdx T * z.1.inertiaDeg T := by
      rw [Ideal.sum_ramification_inertia_eq_finrank, Ideal.sum_ramification_inertia_eq_finrank,
        hrank]
    exact add_neg_eq_zero.mpr (by exact_mod_cast hnat)
  refine ⟨s ∪ boundary, subset_union_left, ?_⟩
  rw [← sum_subset (subset_union_right : boundary ⊆ s ∪ boundary), hboundary]
  intro w _ hw
  have hZ : w ∉ Set.range zeros := by
    rintro ⟨z, rfl⟩
    exact hw (mem_union_left _ (mem_map.mpr ⟨z, mem_univ _, rfl⟩))
  have hP : w ∉ Set.range poles := by
    rintro ⟨z, rfl⟩
    exact hw (mem_union_right _ (mem_map.mpr ⟨z, mem_univ _, rfl⟩))
  rw [houtside w hZ hP, zero_mul]

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
