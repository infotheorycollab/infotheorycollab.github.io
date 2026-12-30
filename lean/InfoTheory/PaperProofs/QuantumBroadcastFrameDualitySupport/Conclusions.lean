import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.CovariantExact
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.TwirlEntropy

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
open Set
open scoped Classical
variable {G L X Y : Type} {d : ℕ} [Fintype G] [Nonempty G] [Fintype L] [Fintype Y]
variable {N : Channel X Y d}

/-- Classical conditioning of independent uniform products, specialized to output blocks. -/
lemma tags (h : ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty B], UniformFlag A B) :
    tagLaw (X:=X) := by
  intro A B instA instB nea neb f g xs hf
  have he (p q : ProbDist (A × B)) (hp : p.pmf = q.pmf) : p=q := by
    cases p; cases q; congr
  have hp : ProbDist.uniform (α:=A × B) =
      (ProbDist.uniform (α:=A)).prod (ProbDist.uniform (α:=B)) := by
    apply he
    funext i
    simp [ProbDist.uniform,ProbDist.prod,Fintype.card_prod,mul_comm]
  rw [hp,h A B]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : (block f xs).pull (fun a => (a,b)) =
      block g (xs.map fun x a => x (a,b)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,block,block,← ih,← hf]
      rfl
  rw [hb]

/-- A dimension bound and positivity of conditional entropy on separable states. -/
structure Bounds : Prop where
  dimension : ∀ (A : Type) [Fintype A] (p : ProbDist A) (a : Wire A),
    S p a ≤ log2 a.dim
  separable : ∀ (A : Type) [Fintype A] (p : ProbDist A) (a b : Wire A), 0 ≤ cond p a b

lemma Bounds.output (h : Bounds) (N : Channel X Y d) :
    log2 d ∈ upperBounds (outputs N) := by
  rintro _ ⟨A,inst,p,x,rfl⟩
  exact h.dimension A p (second N x)

lemma bounded_gaps (c : CodingLaws N) (h : Bounds) : BddAbove (gaps N) := by
  refine ⟨log2 (Fintype.card Y),?_⟩
  rintro _ ⟨A,inst,p,x,q,rfl⟩
  have ha : S p (first N x) ≤ log2 (Fintype.card Y) := h.dimension A p (first N x)
  have hb := h.separable A p (second N x) q
  unfold cond at hb
  unfold gap
  linarith only [ha,hb,(c.entropy A p).subadd q (first N x)]

theorem marton_capacity (c : CodingLaws N) (k : MartonCoding N) :
    marton N ⊆ capacity N := by
  apply closure_minimal _ isClosed_closure
  rintro r ⟨A,inst,p,x,u,v,w,hu,hv,hw,hr⟩
  have h := c.entropy A p
  have he (q a : Wire A) : cond p (a.pair (empty A)) q = cond p a q := by
    rw [cond,cond,h.assoc,h.right]
  have hm : MartonRate p (block (first N) [x]) (block (second N) [x]) u v w r := by
    simpa only [MartonRate,block,info,cmi,h.right,he] using hr
  change r ∈ capacity N
  simpa [perUse] using k.coding A p [x] u v w r (by simp) hu hv hw hm

theorem strict_region (c : CodingLaws N) (k : MartonCoding N)
    (h : Bounds) (p : ProbDist L) (x : L → X) (q : Wire L) {m : ℝ}
    (hu : m ∈ upperBounds (sums (marton N)))
    (hl : m < S p (second N x) + gap N p x q) :
    marton N ⊂ closure (region N) := by
  refine ⟨(marton_capacity c k).trans (outer N c), fun hsub => ?_⟩
  let r : Rate := (cond p (first N x) q,info p q (second N x))
  have he := c.entropy L p
  have hr : r ∈ region N := by
    refine ⟨h.separable L p _ _,?_,L,_,p,x,q,?_,le_rfl,?_⟩
    · change 0 ≤ info p q (second N x)
      unfold info cond
      linarith [(he.subadd q (second N x))]
    · change cond p (first N x) q ≤ _
      unfold cond
      linarith [he.subadd q (first N x)]
    · change cond p (first N x) q + info p q (second N x) ≤ _
      unfold info cond
      linarith
  rw [← sum_id] at hl
  exact hl.not_ge (hu (show r.1+r.2 ∈ sums (marton N) from ⟨r,hsub (subset_closure hr),rfl⟩))

theorem covariant_sums [Nonempty X] (a : Action N G) (hd : 0 < d)
    (c : CodingLaws N) (k : MartonCoding N) (b : Bounds) (hp : productLaw (X:=X))
    (ht : ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty B], UniformFlag A B)
    (hr : ∀ (A : Type) [Fintype A] (p : ProbDist A), RegisterLaws p)
    (hs : ∀ (A : Type) [Fintype A] (p : ProbDist A), ProductRegisters p) :
    IsLUB (sums (capacity N)) (log2 d + regularized N) ∧
    IsLUB (sums (marton N)) (log2 d + Γ N 1) := by
  apply covariant a _ c ⟨c.entropy,hp,bounded_gaps c b⟩ (tags ht) (b.output N) hr
  exact ⟨c.entropy,hs,fun A _ p xs => orbit_entropy a p xs hd (ht A _),k⟩

open Lean in
run_cmd do
  for n in #[``tags, ``bounded_gaps, ``marton_capacity, ``strict_region, ``covariant_sums] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
end
