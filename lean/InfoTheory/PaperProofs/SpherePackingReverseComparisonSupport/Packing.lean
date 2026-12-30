import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Round

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Metric MeasureTheory Filter Topology

variable {X : Type*} [MetricSpace X] {r : ℝ} {A C : Set X}
def Sep (r : ℝ) (C : Set X) := C.Pairwise (fun x y => 2*r ≤ dist x y)

def counts (A : Set X) (r : ℝ) :=
  {k : ℕ | ∃ S : Finset X, (S : Set X) ⊆ A ∧ Sep r (S : Set X) ∧ S.card = k}

def maxCount (A : Set X) (r : ℝ) := sSup (counts A r)

theorem covered_bound [Nonempty X] (ha : IsCompact A) (hr : 0 < r) :
    ∃ k : ℕ, ∀ C ⊆ A, Sep r C → C.Finite ∧ C.ncard ≤ k := by
  classical
  obtain ⟨T, -, hf, hc⟩ := finite_cover_balls_of_compact ha hr
  refine ⟨T.ncard, ?_⟩
  intro C hC hs
  have hcov : ∀ x ∈ C, ∃ y ∈ T, dist x y < r := by
    intro x hx
    simpa using hc (hC hx)
  choose! f hfT hd using hcov
  have hi : Set.InjOn f C := by
    intro x hx y hy he
    by_contra hxy
    have hh := hd x hx
    rw [he] at hh
    linarith [dist_triangle_right x y (f y), hd y hy, hs hx hy hxy]
  exact ⟨hf.of_injOn hfT hi, Set.ncard_le_ncard_of_injOn f hfT hi hf⟩

theorem count_bdd [Nonempty X] (ha : IsCompact A) (hr : 0 < r) :
    BddAbove (counts A r) := by
  obtain ⟨k,hk⟩ := covered_bound ha hr
  refine ⟨k, ?_⟩
  rintro _ ⟨S,hS,hs,rfl⟩
  simpa using (hk S hS hs).2

theorem count_max [Nonempty X] (ha : IsCompact A) (hr : 0 < r) :
    ∃ S : Finset X, (S : Set X) ⊆ A ∧ Sep r (S : Set X) ∧ S.card = maxCount A r := by
  apply Nat.sSup_mem (s:=counts A r) _ (count_bdd ha hr)
  exact ⟨0,∅, by simp, by simp [Sep],rfl⟩

theorem count_le [Nonempty X] (ha : IsCompact A) (hr : 0 < r)
    {S : Finset X} (hS : (S : Set X) ⊆ A) (hs : Sep r (S : Set X)) : S.card ≤ maxCount A r :=
  le_csSup (count_bdd ha hr) ⟨S,hS,hs,rfl⟩

def M (n : ℕ) (s : ℝ) := maxCount (sphere (0:H n) 1) s
def B (n : ℕ) (s : ℝ) := s * ((M n s : ℝ) ^ (n⁻¹:ℝ))

def occupied (C : Set X) (r : ℝ) := ⋃ x ∈ C, ball x r

theorem occupied_volume {n : ℕ} [NeZero n] (S : Finset (E n)) (hr : 0 < r) (hs : Sep r (S : Set (E n))) :
    volume.real (occupied (S:Set (E n)) r) = S.card * (r^n*v n) := by
  have hd : Set.PairwiseDisjoint (S:Set (E n)) (fun x => ball x r) := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hz hzy
    rw [mem_ball] at hz hzy
    linarith [dist_triangle_left x y z, hs hx hy hxy]
  simp only [occupied, Finset.mem_coe]
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)]
  simp [volume_ball _ _ hr.le]

open Lean in
run_cmd do
  for result in [``covered_bound, ``count_bdd, ``count_max, ``count_le, ``occupied_volume] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
