import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Partitions
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.TriangleSimple

open Finset
namespace InfoTheory.PaperProofs.BatchCodesMultisetRedundancy
noncomputable section
variable {X D B : Type*} [DecidableEq X] [DecidableEq D] [DecidableEq B]
    (f : D → X → B)

def simpleRead (u : X × Option D) : Read X D B :=
  (u.1,(Triangle.label f u).toFinset,0)

lemma simpleSupport (u : X × Option D) :
    support f (simpleRead f u).2.1 u.1 = Triangle.data f u := by
  rcases u with ⟨x,_|d⟩ <;>
    simp [simpleRead,Triangle.data,Triangle.label,singleSupport,lineSupport]

lemma simpleServed {m : Multiset X} (h : Triangle.Simple f m) : Served f m := by
  obtain ⟨l,rfl,hl⟩ := h
  refine ⟨l.map (simpleRead f), by rw [List.map_map]; rfl, List.pairwise_map.mpr ?_⟩
  apply hl.imp
  intro u v huv
  refine ⟨?_,.inl rfl,?_⟩
  · change Disjoint (Triangle.label f u).toFinset (Triangle.label f v).toFinset
    apply disjoint_left.mpr
    intro l hu hv
    simp at hu hv
    have e := huv.2 (hu.trans hv.symm)
    simp [hu] at e
  · have h := huv.1
    rw [←simpleSupport,←simpleSupport f v] at h
    exact fun _ hx hy ↦ Set.disjoint_left.mp h hx hy

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [Fintype D]

theorem non33 (card : Fintype.card D = 5) {s : D → Option K} (hs : Function.Injective s)
    (odd : (2 : K) ≠ 0) (m : Multiset (K × K)) (size : m.card = 6) (hn : ¬ ThreeThree m) :
    Served (fun d ↦ Triangle.intercept (s d)) m := by
  let g := fun d ↦ Triangle.intercept (s d)
  have plane := Triangle.affinePlane hs
  apply classify (Served g) _ _ _ _ _ m size hn
  · exact fun p n l h hp nd ↦ simpleServed g (Triangle.singles plane card p n l h hp nd)
  · exact fun _ _ _ _ a b c d e z ↦ simpleServed g (Triangle.double plane card a b c d e z)
  · exact fun _ _ _ a b c ↦ simpleServed g (Triangle.triple plane card a b c)
  · intro p q r pq pr qr
    by_cases col : ∀ i, g i p = g i q → g i p = g i r
    · obtain ⟨a,b,c,safe⟩ := Triangle.avoidTriangle card hs odd pq pr qr col
      exact safeServes g plane pr qr safe
    push Not at col
    obtain ⟨j,eq,ne⟩ := col
    convert simpleServed g (Triangle.caseA plane card pq pr qr j eq ne) using 1
    simp only [←Multiset.cons_coe,Multiset.coe_nil,copies,Multiset.replicate_succ,
      Multiset.replicate_zero,←Multiset.singleton_add,add_zero]
    ac_rfl
  · exact fun _ _ pq ↦ all42 g card plane pq

/-- Stored bits, with each line named by direction and intercept. -/
abbrev Coord (X D B : Type*) := X ⊕ ((D × B) ⊕ Unit)

variable [Fintype X]

def encode (z : X → Bit) : Coord X D B → Bit
  | .inl x => z x
  | .inr (.inl l) => ∑ x, if f l.1 x = l.2 then z x else 0
  | .inr (.inr _) => ∑ x, z x

def touched (u : Read X D B) : Set (Coord X D B) :=
  {c | match c with
       | .inl x => dataBit f u.2.1 u.2.2 u.1 x = 1
       | .inr (.inl l) => l ∈ u.2.1
       | .inr (.inr _) => u.2.2 = 1}

def decode (u : Read X D B) (y : Coord X D B → Bit) : Bit :=
  (∑ x, dataBit f u.2.1 u.2.2 u.1 x * y (.inl x)) +
    (∑ l ∈ u.2.1, y (.inr (.inl l))) + u.2.2 * y (.inr (.inr ()))

theorem decode_encode (u : Read X D B) (z : X → Bit) :
    decode f u (encode f z) = z u.1 := by
  have h : ∀ a b c x : Bit, (a+b+c)*x + a*x + b*x = c*x := by decide
  have hv : (∑ l ∈ u.2.1, encode f z (.inr (.inl l))) = ∑ x, cov f u.2.1 x * z x := by
    simp only [encode,cov,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
  unfold decode
  rw [hv]
  simp only [encode,dataBit,mul_sum,←sum_add_distrib,h]
  simp [delta,ite_mul]

/-- Arbitrary decoding on a set of coordinates means the requested symbol is
constant on each fiber of the restricted encoder. -/
def CanRead (m : Multiset X) :=
  ∃ l : List (X × Set (Coord X D B)), (↑(l.map Prod.fst) : Multiset X) = m ∧
    l.Pairwise (fun u v ↦ Disjoint u.2 v.2) ∧
    ∀ u ∈ l, ∀ z w, (∀ c ∈ u.2, encode f z c = encode f w c) → z u.1 = w u.1

theorem sound {m : Multiset X} (h : Served f m) : CanRead f m := by
  obtain ⟨l,rfl,hl⟩ := h
  refine ⟨l.map (fun u ↦ (u.1,touched f u)),by rw [List.map_map]; rfl,
    List.pairwise_map.mpr (hl.imp ?_),?_⟩
  · intro u v huv
    apply Set.disjoint_left.mpr
    rintro (x|l|g) hx hy
    · exact huv.2.2 x hx hy
    · exact disjoint_left.mp huv.1 hx hy
    · change u.2.2 = 1 at hx
      change v.2.2 = 1 at hy
      rcases huv.2.1 with h|h
      · exact zero_ne_one (h.symm.trans hx)
      · exact zero_ne_one (h.symm.trans hy)
  · intro a ha z w e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    change z u.1 = w u.1
    rw [←decode_encode f u z,←decode_encode f u w]
    unfold decode
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)) ?_
    · intro x _
      rcases bitCases (dataBit f u.2.1 u.2.2 u.1 x) with hz|ho
      · simp [hz]
      · rw [e (.inl x) ho]
    · exact fun l hl' ↦ e (.inr (.inl l)) hl'
    · rcases bitCases u.2.2 with hz|ho
      · simp [hz]
      · rw [e (.inr (.inr ())) ho]

theorem reduction (card : Fintype.card D = 5) {s : D → Option K} (hs : Function.Injective s)
    (odd : (2 : K) ≠ 0) :
    (∀ m, Multiset.card m = 6 → CanRead (fun d ↦ Triangle.intercept (s d)) m) ↔
    ∀ p q, p ≠ q → CanRead (fun d ↦ Triangle.intercept (s d)) (copies p 3 + copies q 3) := by
  constructor
  · exact fun h p q _ ↦ h _ (by simp [copies])
  · intro h m size
    by_cases hm : ThreeThree m
    · obtain ⟨p,q,pq,rfl⟩ := hm
      exact h p q pq
    exact sound _ (non33 card hs odd m size hm)

end
end InfoTheory.PaperProofs.BatchCodesMultisetRedundancy
