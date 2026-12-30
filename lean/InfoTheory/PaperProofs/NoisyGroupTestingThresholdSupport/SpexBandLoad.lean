import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexOpenChain
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexPrefix

/-! Bounds on the known and unknown competing items at a receiver. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

variable {s J R n : ℕ} [NeZero s]

def Balanced (g : Fin n → Fin (J*s)) (S : Finset (Fin n)) (m : ℕ) : Prop :=
  ∀ a, (S.filter fun i => g i = a).card ≤ m

def groupID (g : Fin n → Fin (J*s)) (i : Fin n) := (g i).val

def past (g : Fin n → Fin (J*s)) (S : Finset (Fin n)) (i : Fin n) :=
  prefixSet (groupID g) (groupID g i) S

private theorem band_load {g : Fin n → Fin (J*s)} {S A : Finset (Fin n)} {m : ℕ}
    (hb : Balanced g S m) (i : Fin n) (j : Fin (R*s)) (V : Finset (Fin s))
    (hs : A ⊆ S) (h : ∀ k ∈ A, sameBand g i k j →
      offset (groupID g k) (residue j) ∈ V) :
    (donors (sameBand g) A i j).card ≤ V.card*m := by
  let d := donors (sameBand g) A i j
  let f k := offset (groupID g k) (residue j)
  have hv (k) (hk : k ∈ d) : f k ∈ V := h k (mem_filter.mp hk).1 (mem_filter.mp hk).2.2
  have hl (u : Fin s) : (d.filter fun k => f k = u).card ≤ m := by
    let a := endpoint (g i).val (residue j) - u.val
    by_cases ha : a < J*s
    · apply le_trans _ (hb ⟨a,ha⟩)
      apply card_le_card
      intro k hk
      obtain ⟨hd,hf⟩ := mem_filter.mp hk
      obtain ⟨hak,_,he⟩ := mem_filter.mp hd
      refine mem_filter.mpr ⟨hs hak,Fin.ext ?_⟩
      change (g k).val = endpoint (g i).val (residue j)-u.val
      change endpoint (g i).val (residue j) = (g k).val + (f k).val at he
      rw [he,hf,Nat.add_sub_cancel]
    · have h0 : (d.filter fun k => f k = u) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨hd,hf⟩ := mem_filter.mp hk
        have he := (mem_filter.mp hd).2.2
        change endpoint (g i).val (residue j) = (g k).val + (f k).val at he
        apply ha
        unfold a
        rw [he,hf,Nat.add_sub_cancel]
        exact (g k).isLt
      simp [h0]
  have ht := sum_fiberwise_of_maps_to hv (fun _ => (1:ℕ))
  have hu := sum_le_sum (s := V) (fun u _ => hl u)
  simp only [sum_const,smul_eq_mul,mul_one] at ht hu
  exact ht.symm.le.trans hu

theorem donor_bounds {g : Fin n → Fin (J*s)} {S : Finset (Fin n)} {m : ℕ}
    (hb : Balanced g S m) (i : Fin n) (j : Fin (R*s)) :
    let u := offset (groupID g i) (residue j)
    let P := past g S i
    (donors (sameBand g) S i j).card ≤ s*m ∧
    (donors (sameBand g) P i j).card ≤ (s-1-u.val)*m ∧
    (donors (sameBand g) (S \ P) i j).card ≤ (u.val+1)*m := by
  intro u P
  refine ⟨?_,?_,?_⟩
  · simpa using band_load hb i j univ (Subset.refl S) (fun _ _ _ => mem_univ _)
  · rw [← Fin.card_Ioi u]
    apply band_load hb i j _ (filter_subset _ S)
    intro k hk he
    have ht := (mem_filter.mp hk).2
    change groupID g i + u.val = groupID g k + (offset (groupID g k) (residue j)).val at he
    rw [mem_Ioi,Fin.lt_def]
    omega
  · rw [← Fin.card_Iic u]
    apply band_load hb i j _ sdiff_subset
    intro k hk he
    obtain ⟨hk,hn⟩ := mem_sdiff.mp hk
    have ht : ¬groupID g k < groupID g i := fun h => hn (mem_filter.mpr ⟨hk,h⟩)
    change groupID g i + u.val = groupID g k + (offset (groupID g k) (residue j)).val at he
    rw [mem_Iic,Fin.le_def]
    omega

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``donor_bounds
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
