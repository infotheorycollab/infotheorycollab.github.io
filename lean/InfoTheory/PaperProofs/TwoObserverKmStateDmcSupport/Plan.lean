import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Ideal

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open Finset
namespace Nested
variable {G K L : Type} [Fintype G] [AddCommGroup G] [Fintype K] [Fintype L]

/-- The first observer sends a label of S. The second sends an auxiliary
label of T and the shifted B word. Only the latter depends on the input. -/
structure Plan (G K L : Type) where
  first : G → K
  aux : G → L
  shift : G → G
  read : K → L → G

def Plan.win (C : Plan G K L) (t z : G) : ℝ :=
  if C.read (C.first (t+z)) (C.aux t) = C.shift t + z then 1 else 0

def Plan.success (C : Plan G K L) (N : ProbDist G) : ℝ :=
  ∑ t,(ProbDist.uniform : ProbDist G).pmf t * ∑ z,N.pmf z * C.win t z

variable {F : Type} [Field F] [Module F G] [AddCommGroup K] [Module F K]
  [AddCommGroup L] [Module F L]

def scheme (A : Checks F G K L) (T : Finset G) (d : K) (e : G → G) :
    Plan G (K × L) L where
  first t := A t
  aux t := (A (t-e t)).2
  shift := e
  read s b := decoder T A (s.1-d,s.2-b)

theorem wins (A : Checks F G K L) (T : Finset G) (d : K) (e : G → G)
    (z t : G) (he : pre A (e t) = pre A t - d) :
    (scheme A T d e).win t z = hit T A (e t + z) := by
  have hm : ((A (t+z)).1-d,(A (t+z)).2-(A (t-e t)).2) = A (e t + z) := by
    unfold pre at he
    ext <;> simp [map_add,map_sub,he] <;> abel
  simp only [Plan.win,scheme,hm,hit]

theorem deterministic [Fintype (Checks F G K L)] (A : Checks F G K L) (T : Finset G) (N : ProbDist G) (p : G → ℝ)
    (hp : ∀ e,0 ≤ p e) :
    ∃ C : Plan G (K × L) L, merit p N T A ≤ C.success N := by
  let f := fun k => reward (pre A) (score N T A) k (best (pre A) (score N T A) k)
  obtain ⟨d,hd⟩ := choose_offset (ProbDist.uniform : ProbDist G) (pre A) f
  let e := fun t => best (pre A) (score N T A) (pre A t - d)
  refine ⟨scheme A T d e, (fiber_selection p hp _ _ (score_mem N T A)).trans
    (hd.trans ?_)⟩
  unfold Plan.success
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
  change reward (pre A) (score N T A) (pre A t - d) (e t) ≤ _
  unfold reward
  split
  next h =>
    unfold score
    apply sum_le_sum
    intro z _
    rw [wins A T d e z t h]
  exact sum_nonneg fun z _ =>
    mul_nonneg (N.nonneg z) (by unfold Plan.win;split <;> norm_num)

theorem construct (F : Type) [Field F] [Module F G] [Module F K] [Module F L]
    [Fintype (Checks F G K L)] (p : G → ℝ) (N : ProbDist G) (T : Finset G)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i,p i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ i, p i * (Fintype.card K - 1 : ℝ) ≤ δ)
    (ht : (T.card:ℝ)/Fintype.card (K × L) ≤ δ)
    (hg : 1-2*δ ≤ ∑ e,p e * retained N T e) :
    ∃ C : Plan G (K × L) L, 1-7*δ ≤ C.success N := by
  obtain ⟨A,ha⟩ := find_checks (F:=F) p N T hp hs hδ hf ht hg
  obtain ⟨C,hC⟩ := deterministic A T N p hp
  exact ⟨C,ha.trans hC⟩

end Nested

open Lean in
run_cmd do
  for n in #[``Nested.wins, ``Nested.deterministic, ``Nested.construct] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
