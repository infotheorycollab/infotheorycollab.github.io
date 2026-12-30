import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.IndependentBlocks
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RepeatStrategy

open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

theorem map_product {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (P : ProbDist A) (Q : ProbDist B) (f : A → C) (g : B → D) :
    (P.prod Q).map (fun z => (f z.1, g z.2)) = (P.map f).prod (Q.map g) := by
  classical
  apply equal_laws
  intro z
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by
    rcases z with ⟨c,d⟩
    simp only [Prod.mk.injEq]
    by_cases hx : f x = c <;> by_cases hy : g y = d <;> simp [hx, hy]

private theorem map_first (P : ProbDist Bool) : (P.prod P).map Prod.fst = P := by
  apply equal_laws
  intro b
  classical
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · have h := P.sum_one
    rw [Fintype.sum_bool] at h
    simp only [Fintype.sum_bool, ite_true]
    rw [← mul_add, h, mul_one]
  · intro a _ h
    simp [h]
  · simp

private theorem map_second (P : ProbDist Bool) : (P.prod P).map Prod.snd = P := by
  apply equal_laws
  intro b
  classical
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b]
  · have h := P.sum_one
    rw [Fintype.sum_bool] at h
    simp only [Fintype.sum_bool, ite_true]
    rw [← add_mul, h, one_mul]
  · intro a _ h
    simp [h]
  · simp

theorem listener_coins_iid (Q : ProbDist Bool) {N : ℕ} (s : Fin N → Bool) :
    ((Bridge.iidDist Q N).prod (Bridge.iidDist Q N)).map
        (fun z => listenerCoin s z.1 z.2) = Bridge.iidDist Q N := by
  apply equal_laws
  intro y
  let select (i : Fin N) (z : Bool × Bool) := if s i then z.1 else z.2
  let P := (Bridge.iidDist Q N).prod (Bridge.iidDist Q N)
  let e := coordinatePairs Bool Bool N
  have hf : (fun z => listenerCoin s z.1 z.2) =
      (fun z i => select i (z i)) ∘ e := rfl
  change (P.map (fun z => listenerCoin s z.1 z.2)).pmf y = _
  rw [hf, ← Bridge.map_comp_eq, show P.map e = _ from coordinate_product_law Q Q N]
  rw [independent_map_pmf]
  exact Finset.prod_congr rfl fun i _ => by cases h : s i <;>
    simp [select, h, map_first Q, map_second Q]

/-- Collapsing independent physical erasures and private thinning tapes yields
the prescribed independent virtual erasures. -/
theorem effective_mask_law {N k : ℕ} (s : Fin N → Bool)
    {ε a : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) (ha : a ≤ 1) (hk : 0 < k)
    (hle : ε ^ k ≤ a) :
    let hd := discardRate_valid hε hε' ha hk hle
    let erasure := Bridge.iidDist (ProbDist.bernoulli ε hε hε'.le) (N * k)
    let coins := Bridge.iidDist (ProbDist.bernoulli (discardRate ε a k) hd.1 hd.2) N
    (erasure.prod (coins.prod coins)).map (fun z => effectiveMask s z.2.1 z.2.2 z.1) =
      Bridge.iidDist (ProbDist.bernoulli a ((pow_nonneg hε k).trans hle) ha) N := by
  dsimp only
  let hd := discardRate_valid hε hε' ha hk hle
  let P := Bridge.iidDist (ProbDist.bernoulli ε hε hε'.le) (N * k)
  let Q := Bridge.iidDist (ProbDist.bernoulli (discardRate ε a k) hd.1 hd.2) N
  let pair := coordinatePairs (Fin k → Bool) Bool N
  let f := fun z : (Fin (N * k) → Bool) × ((Fin N → Bool) × (Fin N → Bool)) =>
    (gridEquiv Bool N k z.1, listenerCoin s z.2.1 z.2.2)
  let g := fun z : Fin N → (Fin k → Bool) × Bool => fun i => allErased (z i).1 || (z i).2
  have hf : (fun z => effectiveMask s z.2.1 z.2.2 z.1) = g ∘ pair ∘ f := rfl
  change ((P.prod (Q.prod Q)).map (fun z => effectiveMask s z.2.1 z.2.2 z.1)) = _
  rw [hf, ← Bridge.map_comp_eq, ← Bridge.map_comp_eq]
  rw [show (P.prod (Q.prod Q)).map f =
    (P.map (gridEquiv Bool N k)).prod ((Q.prod Q).map (fun z => listenerCoin s z.1 z.2)) from
      map_product P (Q.prod Q) (gridEquiv Bool N k) (fun z => listenerCoin s z.1 z.2)]
  rw [show P.map (gridEquiv Bool N k) = _ from physical_blocks _ N k]
  rw [show (Q.prod Q).map (fun z => listenerCoin s z.1 z.2) = Q from listener_coins_iid _ s]
  rw [show pair = coordinatePairs (Fin k → Bool) Bool N from rfl, coordinate_product_law]
  exact virtual_erasures_iid hε hε' ha hk hle N

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
