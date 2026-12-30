import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Face

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace Measured
variable {U D : Type} [Fintype U] [Fintype D]

def rest (s : Finset U) (p : U → ℝ) := s.filter (fun u => p u = 0)
def split (p q : U → ℝ) (u : U) := if p u = 0 then q u else 0
def combine (p c : U → ℝ) (a : ℝ) (u : U) := if p u = 0 then c u else a

lemma smaller {s : Finset U} {p : U → ℝ} (hp : p ∈ laws s) : rest s p ⊂ s := by
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro h
  have hz (u : U) : p u = 0 := by
    by_cases e : u ∈ s
    · exact (Finset.mem_filter.mp (h e)).2
    exact hp.1.2 _ e
  simpa [hz] using hp.2

variable (A : Spectral U D)

lemma glue {s : Finset U} {p : U → ℝ} (hp : p ∈ laws s)
    (h : ∀ q, face s q → A.F q ≤ (∑ u, q u)*A.F p)
    (c q r : U → ℝ) (hq : face s q) (hr : face (rest s p) r)
    (hd : ∀ u, p u = 0 → q u = 0) :
    A.F (q+r) - cost (q+r) (combine p c (A.F p)) =
      (A.F q - (∑ u, q u)*A.F p) + (A.F r - cost r c) := by
  have hsep (u v : U) (hu : 0 < q u) (hv : 0 < r v)
      (i : D) (hi : 0 < A.M p u i) : A.M p v i = 0 := by
    have e : v ∈ rest s p := by
      by_contra hn
      exact hv.ne' (hr.2 _ hn)
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp e
    exact missing A hp h h₁ h₂ u
      (lt_of_le_of_ne (hp.1.1 u) (fun e => hu.ne' (hd _ e.symm))) i hi
  have he : cost (q+r) (combine p c (A.F p)) = (∑ u, q u)*A.F p + cost r c := by
    unfold cost
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    by_cases e : p u = 0
    · simp [combine,e,hd u e]
    have hz := hr.2 u (by simp [rest,e])
    simp [combine,e,hz]
  rw [he,A.blocks p q r hp.1.1 hq.1 hr.1 hsep]
  ring

/-- A supporting linear functional tight at a full-support vector, with
one constant price on each recursively extracted orthogonal component. -/
theorem supporting (b : ℝ) (hb : ∀ p : U → ℝ, (∀ i, 0 ≤ p i) →
      A.F p ≤ (∑ i, p i)*b) (s : Finset U) :
    ∃ w c : U → ℝ, face s w ∧ (∀ i ∈ s, 0 < w i) ∧ (∀ i ∈ s, c i ≤ b) ∧
      A.F w = cost w c ∧ ∀ q, face s q → A.F q ≤ cost q c := by
  refine s.strongInductionOn ?_
  intro S ih
  by_cases hS : S.Nonempty
  · obtain ⟨p,hp,h⟩ := optimum A hS
    obtain ⟨r,c,hr,hpos,hc,he,hc'⟩ := ih (rest S p) (smaller hp)
    refine ⟨p+r,combine p c (A.F p),?_,?_,?_,?_,?_⟩
    · refine ⟨fun i => add_nonneg (hp.1.1 i) (hr.1 i),fun i hi => ?_⟩
      simp [hp.1.2 _ hi,hr.2 i (by simp [rest,hi])]
    · intro i hi
      rcases (hp.1.1 i).eq_or_lt with e|g
      · exact add_pos_of_nonneg_of_pos (hp.1.1 i) (hpos i (Finset.mem_filter.mpr ⟨hi,e.symm⟩))
      exact add_pos_of_pos_of_nonneg g (hr.1 i)
    · intro i hi
      unfold combine
      split
      · rename_i h0
        exact hc _ (Finset.mem_filter.mpr ⟨hi,h0⟩)
      simpa only [hp.2,one_mul] using hb p hp.1.1
    · apply sub_eq_zero.mp
      rw [glue A hp h c p r hp.1 hr (fun _ e => e),hp.2,one_mul,he]
      ring
    intro y hy
    let q := y - split p y
    have hq : face S q := by
      refine ⟨fun i => ?_,fun i hi => by simp [q,split,hy.2 _ hi]⟩
      by_cases e : p i = 0
      · simp [q,split,e]
      simpa [q,split,e] using hy.1 i
    have ht : face (rest S p) (split p y) := by
      refine ⟨fun i => by unfold split; split <;> simp [hy.1 i],fun i hi => ?_⟩
      by_cases e : p i = 0
      · have g : i ∉ S := fun h0 => hi (Finset.mem_filter.mpr ⟨h0,e⟩)
        simp [split,e,hy.2 _ g]
      simp [split,e]
    have g := glue A hp h c q (split p y) hq ht (by intro i hi; simp [q,split,hi])
    rw [show q + split p y = y from sub_add_cancel _ _] at g
    linarith only [g,h q hq,hc' _ ht]
  have hz : A.F 0 = 0 := by
    simpa using A.homogeneous 0 (fun _ => le_rfl) 0 le_rfl
  refine ⟨0,0,⟨fun _ => le_rfl,fun _ _ => rfl⟩,fun i hi => False.elim (hS ⟨i,hi⟩),
    fun i hi => False.elim (hS ⟨i,hi⟩),by simp [cost,hz],?_⟩
  intro q hq
  have hq0 : q = 0 := funext fun i => hq.2 i (fun hi => hS ⟨i,hi⟩)
  simp [hq0,cost,hz]

end Measured

open Lean in
run_cmd do
  for n in #[``Measured.supporting] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
