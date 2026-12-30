module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Profiles

/-! The minimizer of two simultaneous majorization constraints. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.DSH
open Finset
variable {α β : Type} [Fintype α] [Fintype β] {u v : ℕ → ℝ}
    {d : α → ℝ} {g : β → ℝ}

def feasible (d : α → ℝ) (g : β → ℝ) : Set (ℕ → ℝ) :=
  {u | Profile (Fintype.card β) (∑ i, g i) u ∧ rankSum d ≤ u ∧ rankSum g ≤ u}

def hull (d : α → ℝ) (g : β → ℝ) (k : ℕ) := sInf ((fun u => u k) '' feasible d g)

def Phi (d : α → ℝ) (g : β → ℝ) :=
  sInf ((fun u => cost (Fintype.card β) u) '' feasible d g)

theorem hull_le (hu : u ∈ feasible d g) : hull d g ≤ u := by
  intro k
  refine csInf_le ⟨rankSum d k,?_⟩ ⟨u,hu,rfl⟩
  rintro _ ⟨v,hv,rfl⟩
  exact hv.2.1 _

theorem hull_ge (h : (feasible d g).Nonempty) (k : ℕ) {a : ℝ}
    (ha : ∀ u ∈ feasible d g, a ≤ u k) : a ≤ hull d g k := by
  refine le_csInf (h.image _) ?_
  rintro _ ⟨u,hu,rfl⟩
  exact ha u hu

theorem hull_feasible (h : (feasible d g).Nonempty) : hull d g ∈ feasible d g := by
  obtain ⟨w,hw⟩ := h
  have he : (feasible d g).Nonempty := ⟨w,hw⟩
  refine ⟨⟨?_,?_,?_,?_⟩,fun k => hull_ge he k (fun _ hu => hu.2.1 k),
    fun k => hull_ge he k (fun _ hu => hu.2.2 k)⟩
  · exact le_antisymm ((hull_le hw 0).trans hw.1.start.le)
      (hull_ge he 0 fun _ hu => hu.1.start.ge)
  · intro i hi
    exact le_antisymm ((hull_le hw i).trans (hw.1.stop i hi).le)
      (hull_ge he i fun _ hu => (hu.1.stop i hi).ge)
  · intro i j hij
    exact hull_ge he j fun _ hu => (hull_le hu i).trans (hu.1.mono hij)
  · apply antitone_nat_of_succ_le
    intro i
    have hh : (hull d g i + hull d g (i+2))/2 ≤ hull d g (i+1) := by
      apply hull_ge he
      intro u hu
      have hc := hu.1.concave (Nat.le_succ i)
      unfold slope at hc
      linarith [hull_le hu i,hull_le hu (i+2)]
    unfold slope
    linarith

theorem phi_eq (h : (feasible d g).Nonempty) :
    Phi d g = cost (Fintype.card β) (hull d g) := by
  have hm (u) (hu : u ∈ feasible d g) :
      cost (Fintype.card β) (hull d g) ≤ cost (Fintype.card β) u :=
    le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
      (major_cost hu.1 (hull_feasible h).1 (hull_le hu))
  have hl : ∀ x ∈ (fun u => cost (Fintype.card β) u) '' feasible d g,
      cost (Fintype.card β) (hull d g) ≤ x := by
    rintro _ ⟨u,hu,rfl⟩
    exact hm u hu
  exact le_antisymm (csInf_le ⟨_,hl⟩ ⟨_,hull_feasible h,rfl⟩) (le_csInf (h.image _) hl)

theorem phi_upper (hu : u ∈ feasible d g) : Phi d g ≤ cost (Fintype.card β) u := by
  have h : (feasible d g).Nonempty := ⟨_,hu⟩
  rw [phi_eq h]
  exact le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
    (major_cost hu.1 (hull_feasible h).1 (hull_le hu))

theorem phi_right (h : (feasible d g).Nonempty) (hg : ∀ i, 0 ≤ g i) :
    ∑ i, g i ^ 2 ≤ Phi d g := by
  have hf := hull_feasible h
  rw [phi_eq h,← prefix_cost g le_rfl]
  exact le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
    (major_cost hf.1 (prefix_profile hg) hf.2.2)

theorem phi_left (h : (feasible d g).Nonempty) (hd : ∀ i, 0 ≤ d i)
    (he : ∑ i,d i = ∑ i,g i) : ∑ i, d i^2 ≤ Phi d g := by
  let M := max (Fintype.card α) (Fintype.card β)
  have hf := hull_feasible h
  have hp := prefix_profile hd
  rw [he] at hp
  rw [phi_eq h,cost_widen hf.1 (le_max_right (Fintype.card α) _),
    ← prefix_cost d (le_max_left _ (Fintype.card β))]
  exact le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
    (major_cost (widen hf.1 (le_max_right _ _)) (widen hp (le_max_left _ _)) hf.2.1)

theorem phi_strict (h : (feasible d g).Nonempty) (hd : ∀ i, 0 ≤ d i) (hg : ∀ i, 0 ≤ g i)
    (he : ∑ i,d i = ∑ i,g i) (h₁ : ¬rankSum d ≤ rankSum g) (h₂ : ¬rankSum g ≤ rankSum d) :
    max (∑ i, d i^2) (∑ i, g i^2) < Phi d g := by
  have hf := hull_feasible h
  have hp := prefix_profile hd
  rw [he] at hp
  rw [phi_eq h,max_lt_iff]
  constructor
  · rw [cost_widen hf.1 (le_max_right (Fintype.card α) _),
      ← prefix_cost d (le_max_left _ (Fintype.card β))]
    exact major_strict (widen hf.1 (le_max_right _ _)) (widen hp (le_max_left _ _)) hf.2.1
      (fun h => h₂ (hf.2.2.trans h))
  rw [← prefix_cost g le_rfl]
  exact major_strict hf.1 (prefix_profile hg) hf.2.2 (fun h => h₁ (hf.2.1.trans h))

theorem phi_collapse (hg : ∀ i, 0 ≤ g i) (h : rankSum d ≤ rankSum g) :
    Phi d g = ∑ i, g i ^ 2 := by
  have hf : rankSum g ∈ feasible d g := ⟨prefix_profile hg,h,le_rfl⟩
  exact le_antisymm ((phi_upper hf).trans (prefix_cost g le_rfl).le)
    (phi_right ⟨_,hf⟩ hg)

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.DSH
