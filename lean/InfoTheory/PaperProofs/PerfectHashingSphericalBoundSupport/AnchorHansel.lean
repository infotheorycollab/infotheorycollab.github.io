import InfoTheory.Solutions.PerfectHashingFourCapacity
import Lean.Util.CollectAxioms

/-! Hansel's covering bound with an arbitrary set of k-2 fixed codewords. -/

open Finset InfoTheory

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

/-- Perfect k-hashing on a finite codebook. -/
def IsPerfectHashCode (k n : ℕ) (C : Finset (Fin n → Fin k)) : Prop :=
  ∀ S : Finset (Fin n → Fin k), S ⊆ C → S.card = k →
    ∃ i : Fin n, Set.InjOn (fun x : Fin n → Fin k => x i) ↑S

/-- The contribution of a coordinate after fixing a set of anchors. -/
noncomputable def anchorContribution {k n : ℕ} (C H : Finset (Fin n → Fin k))
    (i : Fin n) : ℝ := by
  classical
  exact if Set.InjOn (fun x : Fin n → Fin k => x i) ↑H then
    ((C.filter (fun x => x i ∉ H.image (fun y => y i))).card : ℝ)/(C.card : ℝ)
    else 0

/-- The exact fixed-anchor bound used before averaging the extra anchor words. -/
theorem fixed_anchor_hansel {k n : ℕ} (hk : 2 ≤ k) {C H : Finset (Fin n → Fin k)}
    (hC : IsPerfectHashCode k n C) (hM : k ≤ C.card)
    (hH : H ⊆ C) (hcard : H.card = k-2) :
    ((C.card - (k-2) : ℕ) : ℝ)/(C.card : ℝ) *
      log2 ((C.card - (k-2) : ℕ) : ℝ) ≤ ∑ i, anchorContribution C H i := by
  classical
  let V := C \ H
  let good (i : Fin n) := Set.InjOn (fun x : Fin n → Fin k => x i) ↑H
  let miss (i : Fin n) := Finset.univ \ H.image (fun y => y i)
  have hVcard : V.card = C.card - (k-2) := by
    rw [Finset.card_sdiff_of_subset hH,hcard]
  have hV : V.Nonempty := Finset.card_pos.mp (by omega)
  have hVpos : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast (show 0 < C.card by omega)
  have ht (i : Fin n) : good i → ∃ a b : Fin k, a ≠ b ∧ miss i = {a,b} := by
    intro hi
    apply Finset.card_eq_two.mp
    change (Finset.univ \ H.image (fun y => y i)).card = 2
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injOn hi,hcard]
    omega
  have hsplit (i : Fin n) : ∃ a b : Fin k, good i → a ≠ b ∧ miss i = {a,b} := by
    by_cases hi : good i
    · obtain ⟨a,b,hab,he⟩ := ht i hi
      exact ⟨a,b,fun _ => ⟨hab,he⟩⟩
    · letI : NeZero k := ⟨by omega⟩
      exact ⟨0,0,fun h => (hi h).elim⟩
  choose a b ha using hsplit
  let A (i : Fin n) := V.filter (fun x => good i ∧ x i = a i)
  let B (i : Fin n) := V.filter (fun x => good i ∧ x i = b i)
  have hsA (i : Fin n) : A i ⊆ V := Finset.filter_subset _ _
  have hsB (i : Fin n) : B i ⊆ V := Finset.filter_subset _ _
  have hd (i : Fin n) : Disjoint (A i) (B i) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    exact (ha i hx'.1).1 (hx'.2.symm.trans hy'.2)
  have hcover : ∀ x ∈ V, ∀ y ∈ V, x ≠ y →
      ∃ i : Fin n, (x ∈ A i ∧ y ∈ B i) ∨ (y ∈ A i ∧ x ∈ B i) := by
    intro x hx y hy hxy
    obtain ⟨hxC,hxH⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyC,hyH⟩ := Finset.mem_sdiff.mp hy
    let S := insert x (insert y H)
    have hS : S ⊆ C := Finset.insert_subset hxC (Finset.insert_subset hyC hH)
    have hx' : x ∉ insert y H := by simp [hxy,hxH]
    have hSc : S.card = k := by
      simp only [S,Finset.card_insert_of_notMem hx',Finset.card_insert_of_notMem hyH,hcard]
      omega
    obtain ⟨i,hi⟩ := hC S hS hSc
    have hHi : good i := hi.mono fun z hz => by simp [S,hz]
    have hxS : x ∈ S := Finset.mem_insert_self _ _
    have hyS : y ∈ S := by simp [S]
    have hxi : x i ∈ miss i := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,fun h => ?_⟩
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
      exact hxH ((hi hxS (by simp [S,hz]) he.symm).symm ▸ hz)
    have hyi : y i ∈ miss i := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,fun h => ?_⟩
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
      exact hyH ((hi hyS (by simp [S,hz]) he.symm).symm ▸ hz)
    rw [(ha i hHi).2] at hxi hyi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hxi hyi
    have hneq : x i ≠ y i := fun he => hxy (hi hxS hyS he)
    refine ⟨i,?_⟩
    rcases hxi with hh | hh
    · have hyb := hyi.resolve_left (fun he => hneq (hh.trans he.symm))
      exact Or.inl ⟨Finset.mem_filter.mpr ⟨hx,hHi,hh⟩,Finset.mem_filter.mpr ⟨hy,hHi,hyb⟩⟩
    · have hya := hyi.resolve_right (fun he => hneq (hh.trans he.symm))
      exact Or.inr ⟨Finset.mem_filter.mpr ⟨hy,hHi,hya⟩,Finset.mem_filter.mpr ⟨hx,hHi,hh⟩⟩
  have h := InfoTheory.Solutions.PerfectHashingFourCapacity.hansel_bipartite_cover
    V hV A B hsA hsB hd hcover
  rw [le_div_iff₀ hVpos] at h
  have hterm (i : Fin n) :
      (((A i).card : ℝ)+(B i).card)/(C.card : ℝ) = anchorContribution C H i := by
    by_cases hi : good i
    · have he : A i ∪ B i = C.filter (fun x => x i ∉ H.image (fun y => y i)) := by
        ext x
        have hmiss : x i ∉ H.image (fun y => y i) ↔ x i = a i ∨ x i = b i := by
          have hx : x i ∈ miss i ↔ x i ∉ H.image (fun y => y i) := by simp [miss]
          rw [(ha i hi).2] at hx
          exact hx.symm.trans (by simp)
        have hex : x i ∉ H.image (fun y => y i) → x ∉ H := fun h hx =>
          h (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
        simp only [A,B,V,Finset.mem_union,Finset.mem_filter,Finset.mem_sdiff,hi,true_and]
        constructor
        · intro h'
          rcases h' with ⟨⟨hmem,_⟩,hh⟩ | ⟨⟨hmem,_⟩,hh⟩
          · exact ⟨hmem,hmiss.mpr (Or.inl hh)⟩
          · exact ⟨hmem,hmiss.mpr (Or.inr hh)⟩
        · rintro ⟨hmem,hx⟩
          exact (hmiss.mp hx).elim (fun hh => Or.inl ⟨⟨hmem,hex hx⟩,hh⟩)
            (fun hh => Or.inr ⟨⟨hmem,hex hx⟩,hh⟩)
      rw [anchorContribution, if_pos hi, ← he, Finset.card_union_of_disjoint (hd i), Nat.cast_add]
    · have hA0 : A i = ∅ := by ext x; simp [A,hi]
      have hB0 : B i = ∅ := by ext x; simp [B,hi]
      rw [anchorContribution, if_neg hi, hA0, hB0]
      simp
  rw [← hVcard]
  calc
    _ = log2 (V.card : ℝ) * (V.card : ℝ) / (C.card : ℝ) := by ring
    _ ≤ (∑ i : Fin n, (((A i).card : ℝ)+(B i).card))/(C.card : ℝ) :=
      div_le_div_of_nonneg_right h hCpos.le
    _ = _ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => hterm i

run_cmd do
  for result in #[``fixed_anchor_hansel] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
