import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.HgpAbelConfinement

/-!
# End-to-End `w`-Free Noisy `η_flip`-SSF Decoding on Actual `HGP(H, H)` Expanders (Theorem 6(b))

Extends `HgpAbelConfinement` to prove Theorem 6(b) directly on an actual
`(d_v, d_c)`-biregular two-sided `(γ_A, δ_A, γ_B, δ_B)`-expander `G = (A ⊔ B, E)` and its
hypergraph product CSS code `HGP(H, H)`:
1. Exact noisy syndrome-drop identity `noisyDrop G u1 u2 D F1 F2 = 2 |((σ(u) △ D) ∩ σ(F))| - |σ(F)|`.
2. Explicit lower bound on `noisyDrop` for every interior piece `F_{i,j}` and exterior
   singleton in the Abel-summation partition `P(u)` using the pairwise-disjoint private check
   regions `Rtot` and repeat-entry set `RepSet`.
3. **End-to-end `η_flip`-SSF termination theorem (`hgp_abel_noisy_ssf_termination`):**
   If `u = (u1, u2)` is locally minimal with `|u1| ≤ γ_A |A|`, `|u2| ≤ γ_B |B|`, and no
   single-generator flip `F ∈ F` reduces the noisy syndrome weight `|hgpZSynd G u1 u2 △ D|`
   by at least `η_flip * |F|`, then
   `|u1| + |u2| ≤ (2 / (γ_SSF - η_flip)) * |D| = β * |D|`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.HgpAbelSsf

open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.AbelExpanders
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.SpacetimePercolation
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.HgpAbelConfinement

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Exact noisy syndrome weight drop `|σ(u) △ D| - |(σ(u) △ D) △ σ(F)|` when flipping
`F = (F1, F2)` on noisy syndrome `σ(u) △ D`. -/
def noisyDrop (G : BipartiteExpander A B)
    (u1 : Finset (A × A)) (u2 : Finset (B × B)) (D : Finset (B × A))
    (F1 : Finset (A × A)) (F2 : Finset (B × B)) : ℝ :=
  ((symmDiff (hgpZSynd G u1 u2) D).card : ℝ) -
    ((symmDiff (symmDiff (hgpZSynd G u1 u2) D) (hgpZSynd G F1 F2)).card : ℝ)

/-- Exact identity: `noisyDrop G u1 u2 D F1 F2 = 2 |((σ(u) △ D) ∩ σ(F))| - |σ(F)|`. -/
lemma noisyDrop_eq (G : BipartiteExpander A B)
    (u1 : Finset (A × A)) (u2 : Finset (B × B)) (D : Finset (B × A))
    (F1 : Finset (A × A)) (F2 : Finset (B × B)) :
    noisyDrop G u1 u2 D F1 F2 =
      2 * (((symmDiff (hgpZSynd G u1 u2) D) ∩ hgpZSynd G F1 F2).card : ℝ) -
        ((hgpZSynd G F1 F2).card : ℝ) := by
  unfold noisyDrop
  set X := symmDiff (hgpZSynd G u1 u2) D
  set Y := hgpZSynd G F1 F2
  have hdisj : Disjoint (X \ Y) (Y \ X) := Finset.disjoint_left.mpr fun z h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hcard_sd : (symmDiff X Y).card = (X \ Y).card + (Y \ X).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
  have h1 := Finset.card_sdiff_add_card_inter X Y
  have h2 := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm] at h2
  have hnat : (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by omega
  have hR : ((symmDiff X Y).card : ℝ) + 2 * ((X ∩ Y).card : ℝ) = (X.card : ℝ) + (Y.card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Lower bound on `noisyDrop` using any private check region `R ⊆ hgpZSynd G F1 F2` and
repeat-entry set `RepSet` such that `R \ RepSet ⊆ hgpZSynd G u1 u2`:
`noisyDrop G u1 u2 D F1 F2 ≥ 2 |R| - |σ(F)| - 2 |R ∩ RepSet| - 2 |R ∩ D|`. -/
lemma noisyDrop_ge_of_private (G : BipartiteExpander A B)
    (u1 : Finset (A × A)) (u2 : Finset (B × B)) (D : Finset (B × A))
    (F1 : Finset (A × A)) (F2 : Finset (B × B))
    (R RepSet : Finset (B × A))
    (hR_sub : R ⊆ hgpZSynd G F1 F2)
    (hR_synd : R \ RepSet ⊆ hgpZSynd G u1 u2) :
    2 * (R.card : ℝ) - ((hgpZSynd G F1 F2).card : ℝ) -
      2 * ((R ∩ RepSet).card : ℝ) - 2 * ((R ∩ D).card : ℝ) ≤
      noisyDrop G u1 u2 D F1 F2 := by
  rw [noisyDrop_eq]
  -- Every check in `(R \ RepSet) \ D` belongs to `(σ(u) △ D) ∩ σ(F)`!
  have hsub : (R \ RepSet) \ D ⊆ (symmDiff (hgpZSynd G u1 u2) D) ∩ hgpZSynd G F1 F2 := by
    intro c hc
    obtain ⟨hc1, hcD⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨hcR, _⟩ := Finset.mem_sdiff.mp hc1
    refine Finset.mem_inter.mpr ⟨?_, hR_sub hcR⟩
    rw [Finset.mem_symmDiff]
    exact Or.inl ⟨hR_synd hc1, hcD⟩
  have hcard_le : ((R \ RepSet) \ D).card ≤ ((symmDiff (hgpZSynd G u1 u2) D) ∩ hgpZSynd G F1 F2).card :=
    Finset.card_le_card hsub
  have hcard_lo : R.card ≤ ((R \ RepSet) \ D).card + (R ∩ RepSet).card + (R ∩ D).card := by
    have h1 := Finset.card_sdiff_add_card_inter R RepSet
    have h2 := Finset.card_sdiff_add_card_inter (R \ RepSet) D
    have h3 : ((R \ RepSet) ∩ D).card ≤ (R ∩ D).card :=
      Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)
    omega
  have hR1 : (R.card : ℝ) ≤ (((R \ RepSet) \ D).card : ℝ) + ((R ∩ RepSet).card : ℝ) + ((R ∩ D).card : ℝ) := by
    exact_mod_cast hcard_lo
  have hR2 : (((R \ RepSet) \ D).card : ℝ) ≤ (((symmDiff (hgpZSynd G u1 u2) D) ∩ hgpZSynd G F1 F2).card : ℝ) := by
    exact_mod_cast hcard_le
  linarith

/-- Exact syndrome of a single-generator flip `F = ({a0} × SA, SB × {b0})` where
`SA ⊆ nA G b0` and `SB ⊆ nB G a0`: `hgpZSynd G F1 F2 = symmDiff (nB G a0 ×ˢ SA) (SB ×ˢ nA G b0)`. -/
lemma hgpZSynd_single_generator (G : BipartiteExpander A B)
    (a0 : A) (b0 : B) (SA : Finset A) (SB : Finset B)
    (_hSA : SA ⊆ nA G b0) (_hSB : SB ⊆ nB G a0) :
    hgpZSynd G (SA.image fun a' => (a0, a')) (SB.image fun b => (b, b0)) =
      symmDiff (nB G a0 ×ˢ SA) (SB ×ˢ nA G b0) := by
  ext ⟨b, a'⟩
  simp only [hgpZSynd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff,
    Finset.mem_product]
  have h1 : ((nA G b).filter fun a => (a, a') ∈ SA.image fun x => (a0, x)) =
      if b ∈ nB G a0 ∧ a' ∈ SA then {a0} else ∅ := by
    ext a
    simp only [Finset.mem_filter, nA, nB, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hadj, x, hx, rfl, rfl⟩
      rw [ite_eq_left ⟨hadj, hx⟩]; simp
    · intro h
      split_ifs at h with hcond
      · rw [Finset.mem_singleton.mp h]; exact ⟨hcond.1, a', hcond.2, rfl, rfl⟩
      · exact absurd h (Finset.notMem_empty _)
  have h2 : ((nB G a').filter fun b' => (b, b') ∈ SB.image fun y => (y, b0)) =
      if b ∈ SB ∧ a' ∈ nA G b0 then {b0} else ∅ := by
    ext b'
    simp only [Finset.mem_filter, nA, nB, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hadj, y, hy, rfl, rfl⟩
      rw [ite_eq_left ⟨hy, hadj⟩]; simp
    · intro h
      split_ifs at h with hcond
      · rw [Finset.mem_singleton.mp h]; exact ⟨hcond.2, b, hcond.1, rfl, rfl⟩
      · exact absurd h (Finset.notMem_empty _)
  rw [h1, h2]
  by_cases hc1 : b ∈ nB G a0 ∧ a' ∈ SA <;> by_cases hc2 : b ∈ SB ∧ a' ∈ nA G b0 <;>
    simp [hc1, hc2]

/-- Single-generator `η_flip`-SSF termination predicate on `HGP(H, H)`:
every nonempty subset `F = ({a0} × SA, SB × {b0})` of a single `X`-generator `(a0, b0)` with
`1 ≤ |SA| + |SB| ≤ (dv + dc) / 2` has noisy syndrome drop strictly less than `η_flip * (|SA| + |SB|)`
(or `≤` suffices for the non-strict bound `|u| ≤ β |D|`). -/
def NoFlipAbove (G : BipartiteExpander A B)
    (u1 : Finset (A × A)) (u2 : Finset (B × B)) (D : Finset (B × A)) (ηFlip : ℝ) : Prop :=
  ∀ (a0 : A) (b0 : B) (SA : Finset A) (SB : Finset B),
    SA ⊆ nA G b0 → SB ⊆ nB G a0 →
    1 ≤ SA.card + SB.card → SA.card + SB.card ≤ (G.dv + G.dc) / 2 →
    noisyDrop G u1 u2 D (SA.image fun a' => (a0, a')) (SB.image fun b => (b, b0)) ≤
      ηFlip * ((SA.card : ℝ) + (SB.card : ℝ))

/-- **End-to-End Theorem 6(b) (`w`-Free Noisy `η_flip`-SSF Termination on Actual `HGP(H, H)`):**
For ANY simple `(d_v, d_c)`-biregular two-sided `(γ_A, δ_A, γ_B, δ_B)`-expander `G = (A ⊔ B, E)`
with `d_v ≥ 1, d_c ≥ 1`, ANY locally minimal residual `u = (u_1, u_2)` with
`|u_1| ≤ γ_A |A|` and `|u_2| ≤ γ_B |B|`, and ANY syndrome defect `D : Finset (B × A)`:
if `u` satisfies `NoFlipAbove G u1 u2 D ηFlip` with `ηFlip < γ_SSF = min((cQuad - 4 δ_A) d_v, (cQuad - 4 δ_B) d_c)`,
then
`|u_1| + |u_2| ≤ (2 / (γ_SSF - η_flip)) * |D|`. -/
theorem hgp_abel_noisy_ssf_termination (G : BipartiteExpander A B)
    (hdv : 1 ≤ G.dv) (hdc : 1 ≤ G.dc)
    (u1 : Finset (A × A)) (u2 : Finset (B × B)) (D : Finset (B × A))
    (hmin : LocallyMinimal G u1 u2)
    (hu1 : (u1.card : ℝ) ≤ G.γA * (Fintype.card A : ℝ))
    (hu2 : (u2.card : ℝ) ≤ G.γB * (Fintype.card B : ℝ))
    {cQuad ηFlip : ℝ}
    (hγ_gt : ηFlip < min ((cQuad - 4 * G.δA) * (G.dv : ℝ)) ((cQuad - 4 * G.δB) * (G.dc : ℝ)))
    (hcQuad : ∀ p q : ℕ, p ≤ G.dc → q ≤ G.dv → 1 ≤ p + q → p + q ≤ (G.dv + G.dc) / 2 →
      cQuad * ((p : ℝ) * G.dv + (q : ℝ) * G.dc) ≤
        ((p : ℝ) * G.dv + (q : ℝ) * G.dc - 2 * (p : ℝ) * (q : ℝ)))
    (hterm : NoFlipAbove G u1 u2 D ηFlip) :
    (u1.card : ℝ) + (u2.card : ℝ) ≤
      (2 / (min ((cQuad - 4 * G.δA) * (G.dv : ℝ)) ((cQuad - 4 * G.δB) * (G.dc : ℝ)) - ηFlip)) *
        (D.card : ℝ) := by
  classical
  -- Reuse the exact same decreasing-weight sorted partition `L`, `M`, `P`, `Q`, `SA`, `SB`, `Rtot`, `RepSet`!
  let R1 : Finset A := u1.image Prod.fst
  let C2 : Finset B := u2.image Prod.snd
  let r := R1.card
  let s := C2.card
  let listA : List A := R1.toList.mergeSort (fun x y => decide (rowWt u1 y ≤ rowWt u1 x))
  have hlistA_perm : listA.Perm R1.toList := List.mergeSort_perm _ _
  have hlistA_len : listA.length = r := by rw [hlistA_perm.length_eq, Finset.length_toList]
  have hlistA_nd : listA.Nodup := hlistA_perm.nodup_iff.mpr R1.nodup_toList
  have hlistA_sorted : listA.Pairwise (fun x y => rowWt u1 y ≤ rowWt u1 x) := by
    have hp := List.pairwise_mergeSort (le := fun x y => decide (rowWt u1 y ≤ rowWt u1 x))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega)
      R1.toList
    exact hp.imp fun h => by simpa using h
  let L : Fin r → A := fun i => listA[i.val]'(by omega)
  have hL_inj : Function.Injective L := fun i j h => by
    have hfin := List.nodup_iff_injective_getElem.mp hlistA_nd
      (a₁ := (⟨i.val, by omega⟩ : Fin listA.length))
      (a₂ := (⟨j.val, by omega⟩ : Fin listA.length)) h
    exact Fin.ext (congrArg (fun x : Fin listA.length => x.val) hfin)
  have hL_mem : ∀ i : Fin r, L i ∈ R1 := fun i =>
    Finset.mem_toList.mp (hlistA_perm.subset (List.getElem_mem _))
  have hL_surj : ∀ a ∈ R1, ∃ i : Fin r, L i = a := fun a ha => by
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hlistA_perm.symm.subset (Finset.mem_toList.mpr ha))
    exact ⟨⟨idx, by omega⟩, rfl⟩
  have hL_anti : ∀ i j : Fin r, i ≤ j → rowWt u1 (L j) ≤ rowWt u1 (L i) := fun i j hij => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hlistA_sorted i.val j.val (by omega) (by omega) hlt
  let listB : List B := C2.toList.mergeSort (fun x y => decide (colWt u2 y ≤ colWt u2 x))
  have hlistB_perm : listB.Perm C2.toList := List.mergeSort_perm _ _
  have hlistB_len : listB.length = s := by rw [hlistB_perm.length_eq, Finset.length_toList]
  have hlistB_nd : listB.Nodup := hlistB_perm.nodup_iff.mpr C2.nodup_toList
  have hlistB_sorted : listB.Pairwise (fun x y => colWt u2 y ≤ colWt u2 x) := by
    have hp := List.pairwise_mergeSort (le := fun x y => decide (colWt u2 y ≤ colWt u2 x))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega)
      C2.toList
    exact hp.imp fun h => by simpa using h
  let M : Fin s → B := fun j => listB[j.val]'(by omega)
  have hM_inj : Function.Injective M := fun i j h => by
    have hfin := List.nodup_iff_injective_getElem.mp hlistB_nd
      (a₁ := (⟨i.val, by omega⟩ : Fin listB.length))
      (a₂ := (⟨j.val, by omega⟩ : Fin listB.length)) h
    exact Fin.ext (congrArg (fun x : Fin listB.length => x.val) hfin)
  have hM_mem : ∀ j : Fin s, M j ∈ C2 := fun j =>
    Finset.mem_toList.mp (hlistB_perm.subset (List.getElem_mem _))
  have hM_surj : ∀ b' ∈ C2, ∃ j : Fin s, M j = b' := fun b' hb' => by
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hlistB_perm.symm.subset (Finset.mem_toList.mpr hb'))
    exact ⟨⟨idx, by omega⟩, rfl⟩
  have hM_anti : ∀ i j : Fin s, i ≤ j → colWt u2 (M j) ≤ colWt u2 (M i) := fun i j hij => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hlistB_sorted i.val j.val (by omega) (by omega) hlt
  have hr_le : (r : ℝ) ≤ G.γA * (Fintype.card A : ℝ) :=
    le_trans (by exact_mod_cast (Finset.card_image_le : r ≤ u1.card)) hu1
  have hs_le : (s : ℝ) ≤ G.γB * (Fintype.card B : ℝ) :=
    le_trans (by exact_mod_cast (Finset.card_image_le : s ≤ u2.card)) hu2
  have hsum_w1 : ∑ i : Fin r, rowWt u1 (L i) = u1.card := by
    have h1 : ∑ a ∈ R1, rowWt u1 a = u1.card := by
      unfold rowWt
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨a, a'⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, R1, Finset.mem_image]
        exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨a, ⟨(a, a'), h, rfl⟩, h, rfl⟩⟩
      · intro a1 _ a2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← h1]
    exact Finset.sum_bij (fun i _ => L i) (fun i _ => hL_mem i)
      (fun _ _ _ _ h => hL_inj h) (fun a ha => by obtain ⟨i, rfl⟩ := hL_surj a ha; exact ⟨i, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hsum_w2 : ∑ j : Fin s, colWt u2 (M j) = u2.card := by
    have h1 : ∑ b' ∈ C2, colWt u2 b' = u2.card := by
      unfold colWt
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨b, b'⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, C2, Finset.mem_image]
        exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨b', ⟨(b, b'), h, rfl⟩, h, rfl⟩⟩
      · intro b1 _ b2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← h1]
    exact Finset.sum_bij (fun j _ => M j) (fun j _ => hM_mem j)
      (fun _ _ _ _ h => hM_inj h) (fun b' hb' => by obtain ⟨j, rfl⟩ := hM_surj b' hb'; exact ⟨j, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  let P (i : Fin r) : Finset B :=
    nB G (L i) \ ((Finset.univ.filter fun k : Fin r => k < i).biUnion fun k => nB G (L k))
  let Q (j : Fin s) : Finset A :=
    nA G (M j) \ ((Finset.univ.filter fun l : Fin s => l < j).biUnion fun l => nA G (M l))
  have hP_sub : ∀ i, P i ⊆ nB G (L i) := fun _ => Finset.sdiff_subset
  have hQ_sub : ∀ j, Q j ⊆ nA G (M j) := fun _ => Finset.sdiff_subset
  have hP_disj : Pairwise fun i1 i2 : Fin r => Disjoint (P i1) (P i2) := by
    intro i1 i2 hne
    wlog hlt : i1 < i2 generalizing i1 i2
    · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
    rw [Finset.disjoint_left]; intro b hb1 hb2
    exact (Finset.mem_sdiff.mp hb2).2
      (Finset.mem_biUnion.mpr ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hP_sub i1 hb1⟩)
  have hQ_disj : Pairwise fun j1 j2 : Fin s => Disjoint (Q j1) (Q j2) := by
    intro j1 j2 hne
    wlog hlt : j1 < j2 generalizing j1 j2
    · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
    rw [Finset.disjoint_left]; intro a ha1 ha2
    exact (Finset.mem_sdiff.mp ha2).2
      (Finset.mem_biUnion.mpr ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hQ_sub j1 ha1⟩)
  have habelA := prefix_partition_repeat_bound_A G L hL_inj (rowWt u1) hL_anti hr_le
  have habelB := prefix_partition_repeat_bound_B G M hM_inj (colWt u2) hM_anti hs_le
  rw [← Nat.cast_sum, hsum_w1] at habelA
  rw [← Nat.cast_sum, hsum_w2] at habelB
  let NBR1 : Finset B := Finset.univ.biUnion P
  let NAC2 : Finset A := Finset.univ.biUnion Q
  let SA (i : Fin r) (j : Fin s) : Finset A := (Q j).filter fun a' => (L i, a') ∈ u1
  let SB (i : Fin r) (j : Fin s) : Finset B := (P i).filter fun b => (b, M j) ∈ u2
  let Rint (i : Fin r) (j : Fin s) : Finset (B × A) := symmDiff (P i ×ˢ SA i j) (SB i j ×ˢ Q j)
  let RepSet : Finset (B × A) :=
    (Finset.univ.biUnion fun k : Fin r =>
      (nB G (L k) \ P k) ×ˢ (Finset.univ.filter fun a' : A => (L k, a') ∈ u1)) ∪
    (Finset.univ.biUnion fun l : Fin s =>
      (Finset.univ.filter fun b : B => (b, M l) ∈ u2) ×ˢ (nA G (M l) \ Q l))
  -- Total repeat-entry cardinality bound
  have hRep_card : (RepSet.card : ℝ) ≤
      G.δA * (G.dv : ℝ) * (u1.card : ℝ) + G.δB * (G.dc : ℝ) * (u2.card : ℝ) := by
    have h1 : (Finset.univ.biUnion fun k : Fin r =>
        (nB G (L k) \ P k) ×ˢ (Finset.univ.filter fun a' : A => (L k, a') ∈ u1)).card ≤
        ∑ k : Fin r, (G.dv - (P k).card) * rowWt u1 (L k) := by
      calc _ ≤ ∑ k : Fin r, ((nB G (L k) \ P k) ×ˢ (Finset.univ.filter fun a' : A => (L k, a') ∈ u1)).card :=
            Finset.card_biUnion_le
        _ = ∑ k : Fin r, (G.dv - (P k).card) * rowWt u1 (L k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.card_product, Finset.card_sdiff_of_subset (hP_sub k), nB, G.regA (L k)]
            congr 1; unfold rowWt
            refine Finset.card_bij (fun a' _ => (L k, a'))
              (fun a' ha' => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha').2, rfl⟩)
              (fun _ _ _ _ h => congrArg Prod.snd h) ?_
            rintro ⟨a, a'⟩ hp; obtain ⟨hpe, hpa⟩ := Finset.mem_filter.mp hp; subst hpa
            exact ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe⟩, rfl⟩
    have h2 : (Finset.univ.biUnion fun l : Fin s =>
        (Finset.univ.filter fun b : B => (b, M l) ∈ u2) ×ˢ (nA G (M l) \ Q l)).card ≤
        ∑ l : Fin s, colWt u2 (M l) * (G.dc - (Q l).card) := by
      calc _ ≤ ∑ l : Fin s, ((Finset.univ.filter fun b : B => (b, M l) ∈ u2) ×ˢ (nA G (M l) \ Q l)).card :=
            Finset.card_biUnion_le
        _ = ∑ l : Fin s, colWt u2 (M l) * (G.dc - (Q l).card) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.card_product, Finset.card_sdiff_of_subset (hQ_sub l), nA, G.regB (M l)]
            congr 1; unfold colWt
            refine Finset.card_bij (fun b _ => (b, M l))
              (fun b hb => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, rfl⟩)
              (fun _ _ _ _ h => congrArg Prod.fst h) ?_
            rintro ⟨b, b'⟩ hp; obtain ⟨hpe, hpb⟩ := Finset.mem_filter.mp hp; subst hpb
            exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe⟩, rfl⟩
    have hu : RepSet.card ≤
        (∑ k : Fin r, (G.dv - (P k).card) * rowWt u1 (L k)) +
        (∑ l : Fin s, colWt u2 (M l) * (G.dc - (Q l).card)) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
    have hcast1 : ((∑ k : Fin r, (G.dv - (P k).card) * rowWt u1 (L k) : ℕ) : ℝ) =
        ∑ k : Fin r, (rowWt u1 (L k) : ℝ) * ((G.dv : ℝ) - ((P k).card : ℝ)) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      have hle : (P k).card ≤ G.dv := (Finset.card_le_card (hP_sub k)).trans_eq (by rw [nB]; exact G.regA (L k))
      rw [Nat.cast_mul, Nat.cast_sub hle, mul_comm]
    have hcast2 : ((∑ l : Fin s, colWt u2 (M l) * (G.dc - (Q l).card) : ℕ) : ℝ) =
        ∑ l : Fin s, (colWt u2 (M l) : ℝ) * ((G.dc : ℝ) - ((Q l).card : ℝ)) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      have hle : (Q l).card ≤ G.dc := (Finset.card_le_card (hQ_sub l)).trans_eq (by rw [nA]; exact G.regB (M l))
      rw [Nat.cast_mul, Nat.cast_sub hle]
    have huR : (RepSet.card : ℝ) ≤
        ((∑ k : Fin r, (G.dv - (P k).card) * rowWt u1 (L k) : ℕ) : ℝ) +
        ((∑ l : Fin s, colWt u2 (M l) * (G.dc - (Q l).card) : ℕ) : ℝ) := by exact_mod_cast hu
    linarith
  -- Total private check regions for all 3 piece types
  let Ext1 (i : Fin r) : Finset A := Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ u1
  let Ext2 (j : Fin s) : Finset B := Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ u2
  -- Helper: every `c ∈ Rint i j \ RepSet`, `c ∈ (P i ×ˢ {a'}) \ RepSet`, `c ∈ ({b} ×ˢ Q j) \ RepSet` is in `hgpZSynd G u1 u2`
  have hmem_NBR1 : ∀ i : Fin r, ∀ b ∈ nB G (L i), b ∈ NBR1 := by
    intro i b hb
    let S := Finset.univ.filter fun k : Fin r => b ∈ nB G (L k)
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    let k0 := S.min' hSne
    refine Finset.mem_biUnion.mpr ⟨k0, Finset.mem_univ _,
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, ?_⟩⟩
    intro hbad; obtain ⟨k', hk'lt, hbk'⟩ := Finset.mem_biUnion.mp hbad
    exact not_le_of_gt (Finset.mem_filter.mp hk'lt).2
      (Finset.min'_le S k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbk'⟩))
  have hmem_NAC2 : ∀ j : Fin s, ∀ a ∈ nA G (M j), a ∈ NAC2 := by
    intro j a ha
    let S := Finset.univ.filter fun l : Fin s => a ∈ nA G (M l)
    have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    let l0 := S.min' hSne
    refine Finset.mem_biUnion.mpr ⟨l0, Finset.mem_univ _,
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, ?_⟩⟩
    intro hbad; obtain ⟨l', hl'lt, hal'⟩ := Finset.mem_biUnion.mp hbad
    exact not_le_of_gt (Finset.mem_filter.mp hl'lt).2
      (Finset.min'_le S l' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal'⟩))
  have huniqA : ∀ (i : Fin r) (b : B) (a' : A), b ∈ P i → (b, a') ∉ RepSet →
      ((nA G b).filter fun a => (a, a') ∈ u1) = if (L i, a') ∈ u1 then {L i} else ∅ := by
    intro i b a' hbP hnotRep
    ext a; simp only [Finset.mem_filter, nA, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hadj, hae1⟩
      obtain ⟨k, rfl⟩ := hL_surj a (Finset.mem_image.mpr ⟨(a, a'), hae1, rfl⟩)
      have hki : k = i := by
        by_contra hne
        exact hnotRep (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩,
            Finset.disjoint_left.mp (hP_disj (Ne.symm hne)) hbP⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hae1⟩⟩⟩))
      subst hki; simp [hae1]
    · intro h; split_ifs at h with h1
      · rw [Finset.mem_singleton.mp h]; exact ⟨(Finset.mem_filter.mp (hP_sub i hbP)).2, h1⟩
      · exact absurd h (Finset.notMem_empty _)
  have huniqB : ∀ (j : Fin s) (b : B) (a' : A), a' ∈ Q j → (b, a') ∉ RepSet →
      ((nB G a').filter fun b' => (b, b') ∈ u2) = if (b, M j) ∈ u2 then {M j} else ∅ := by
    intro j b a' haQ hnotRep
    ext b'; simp only [Finset.mem_filter, nB, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hadj, hbe2⟩
      obtain ⟨l, rfl⟩ := hM_surj b' (Finset.mem_image.mpr ⟨(b, b'), hbe2, rfl⟩)
      have hlj : l = j := by
        by_contra hne
        exact hnotRep (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbe2⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩,
              Finset.disjoint_left.mp (hQ_disj (Ne.symm hne)) haQ⟩⟩⟩))
      subst hlj; simp [hbe2]
    · intro h; split_ifs at h with h1
      · rw [Finset.mem_singleton.mp h]; exact ⟨(Finset.mem_filter.mp (hQ_sub j haQ)).2, h1⟩
      · exact absurd h (Finset.notMem_empty _)
  have hzeroA : ∀ (b : B) (a' : A), b ∉ NBR1 → ((nA G b).filter fun a => (a, a') ∈ u1) = ∅ := by
    intro b a' hbnot; rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    obtain ⟨hadj, hae1⟩ := Finset.mem_filter.mp ha
    obtain ⟨k, rfl⟩ := hL_surj a (Finset.mem_image.mpr ⟨(a, a'), hae1, rfl⟩)
    exact hbnot (hmem_NBR1 k b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hadj).2⟩))
  have hzeroB : ∀ (b : B) (a' : A), a' ∉ NAC2 → ((nB G a').filter fun b' => (b, b') ∈ u2) = ∅ := by
    intro b a' hanot; rw [Finset.eq_empty_iff_forall_notMem]; intro b' hb'
    obtain ⟨hadj, hbe2⟩ := Finset.mem_filter.mp hb'
    obtain ⟨l, rfl⟩ := hM_surj b' (Finset.mem_image.mpr ⟨(b, b'), hbe2, rfl⟩)
    exact hanot (hmem_NAC2 l a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hadj).2⟩))
  -- Apply `noisyDrop_ge_of_private` + `hterm` to every interior piece `(i, j)`!
  have hbound_int : ∀ ij : Fin r × Fin s,
      2 * ((Rint ij.1 ij.2).card : ℝ) -
        (((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ) + ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ) -
          2 * ((SA ij.1 ij.2).card : ℝ) * ((SB ij.1 ij.2).card : ℝ)) -
      2 * ((Rint ij.1 ij.2 ∩ RepSet).card : ℝ) - 2 * ((Rint ij.1 ij.2 ∩ D).card : ℝ) ≤
      ηFlip * (((SA ij.1 ij.2).card : ℝ) + ((SB ij.1 ij.2).card : ℝ)) := by
    rintro ⟨i, j⟩
    by_cases h0 : (SA i j).card + (SB i j).card = 0
    · have hA0 : (SA i j).card = 0 := by omega
      have hB0 : (SB i j).card = 0 := by omega
      have hR0 : Rint i j = ∅ := by
        simp [Rint, Finset.card_eq_zero.mp hA0, Finset.card_eq_zero.mp hB0]
      simp [hA0, hB0, hR0]
    · have hSA_sub : SA i j ⊆ nA G (M j) := (Finset.filter_subset _ _).trans (hQ_sub j)
      have hSB_sub : SB i j ⊆ nB G (L i) := (Finset.filter_subset _ _).trans (hP_sub i)
      have hloc : (SA i j).card + (SB i j).card ≤ (G.dv + G.dc) / 2 :=
        (Nat.add_le_add (Finset.card_le_card (Finset.filter_subset_filter _ (hQ_sub j)))
          (Finset.card_le_card (Finset.filter_subset_filter _ (hP_sub i)))).trans (hmin (L i) (M j))
      have hdrop_le := hterm (L i) (M j) (SA i j) (SB i j) hSA_sub hSB_sub (by omega) hloc
      have hRsub : Rint i j ⊆ hgpZSynd G ((SA i j).image fun a' => (L i, a')) ((SB i j).image fun b => (b, M j)) := by
        rw [hgpZSynd_single_generator G (L i) (M j) (SA i j) (SB i j) hSA_sub hSB_sub]
        rintro ⟨b, a'⟩ hc
        rw [Finset.mem_symmDiff] at hc ⊢
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨hbP, haSA⟩ := Finset.mem_product.mp h1
          exact Or.inl ⟨Finset.mem_product.mpr ⟨hP_sub i hbP, haSA⟩,
            fun h => h2 (Finset.mem_product.mpr ⟨(Finset.mem_product.mp h).1, (Finset.mem_filter.mp haSA).1⟩)⟩
        · obtain ⟨hbSB, haQ⟩ := Finset.mem_product.mp h1
          exact Or.inr ⟨Finset.mem_product.mpr ⟨hbSB, hQ_sub j haQ⟩,
            fun h => h2 (Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hbSB).1, (Finset.mem_product.mp h).2⟩)⟩
      have hRsynd : Rint i j \ RepSet ⊆ hgpZSynd G u1 u2 := by
        rintro ⟨b, a'⟩ hc
        obtain ⟨hR, hnotRep⟩ := Finset.mem_sdiff.mp hc
        simp only [hgpZSynd, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.mem_symmDiff] at hR
        rcases hR with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨hbP, haSA⟩ := Finset.mem_product.mp h1
          obtain ⟨haQ, h1in⟩ := Finset.mem_filter.mp haSA
          have h2out : (b, M j) ∉ u2 := fun h2in =>
            h2 (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hbP, h2in⟩, haQ⟩)
          rw [huniqA i b a' hbP hnotRep, huniqB j b a' haQ hnotRep, ite_eq_left h1in, ite_eq_right h2out]; simp
        · obtain ⟨hbSB, haQ⟩ := Finset.mem_product.mp h1
          obtain ⟨hbP, h2in⟩ := Finset.mem_filter.mp hbSB
          have h1out : (L i, a') ∉ u1 := fun h1in =>
            h2 (Finset.mem_product.mpr ⟨hbP, Finset.mem_filter.mpr ⟨haQ, h1in⟩⟩)
          rw [huniqA i b a' hbP hnotRep, huniqB j b a' haQ hnotRep, ite_eq_right h1out, ite_eq_left h2in]; simp
      have hdrop_ge := noisyDrop_ge_of_private G u1 u2 D _ _ (Rint i j) RepSet hRsub hRsynd
      have hFcard : ((hgpZSynd G ((SA i j).image fun a' => (L i, a')) ((SB i j).image fun b => (b, M j))).card : ℝ) =
          ((SA i j).card : ℝ) * (G.dv : ℝ) + ((SB i j).card : ℝ) * (G.dc : ℝ) -
          2 * ((SA i j).card : ℝ) * ((SB i j).card : ℝ) := by
        rw [hgpZSynd_single_generator G (L i) (M j) (SA i j) (SB i j) hSA_sub hSB_sub,
          hgp_hook_syndrome_weight (nA G (M j)) (SA i j) (nB G (L i)) (SB i j) hSA_sub hSB_sub,
          nA, nB, G.regA (L i), G.regB (M j)]
        have hle : 2 * (SA i j).card * (SB i j).card ≤ (SA i j).card * G.dv + (SB i j).card * G.dc := by
          have h1 : (SA i j).card ≤ G.dc := (Finset.card_le_card hSA_sub).trans_eq (by rw [nA]; exact G.regB (M j))
          have h2 : (SB i j).card ≤ G.dv := (Finset.card_le_card hSB_sub).trans_eq (by rw [nB]; exact G.regA (L i))
          have h3 : (SA i j).card * (SB i j).card ≤ (SA i j).card * G.dv := Nat.mul_le_mul_left _ h2
          have h4 : (SA i j).card * (SB i j).card ≤ (SB i j).card * G.dc := by
            rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h1
          rw [Nat.mul_assoc]; omega
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [hFcard] at hdrop_ge
      linarith
  -- Apply `noisyDrop_ge_of_private` + `hterm` to every exterior-1 singleton `(L i, a')` (`a' ∈ Ext1 i`)!
  have hbound_ext1 : ∀ (i : Fin r) (a' : A), a' ∈ Ext1 i →
      2 * ((P i).card : ℝ) - (G.dv : ℝ) -
      2 * (((P i ×ˢ ({a'} : Finset A)) ∩ RepSet).card : ℝ) -
      2 * (((P i ×ˢ ({a'} : Finset A)) ∩ D).card : ℝ) ≤ ηFlip := by
    intro i a' ha'
    obtain ⟨_, haNot, h1in⟩ := Finset.mem_filter.mp ha'
    -- Pick any `b0 ∈ nB G a'` (exists since `G.dv ≥ 1`) so `{a'} ⊆ nA G b0`
    obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (show 0 < (nB G a').card by rw [nB, G.regA a']; exact hdv)
    have hSA_sub : ({a'} : Finset A) ⊆ nA G b0 := by
      intro x hx; rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb0).2⟩
    have hdrop_le := hterm (L i) b0 {a'} ∅ hSA_sub (Finset.empty_subset _) (by simp) (by simp; omega)
    have hRsub : P i ×ˢ ({a'} : Finset A) ⊆ hgpZSynd G (({a'} : Finset A).image fun x => (L i, x)) ((∅ : Finset B).image fun y => (y, b0)) := by
      rw [hgpZSynd_single_generator G (L i) b0 {a'} ∅ hSA_sub (Finset.empty_subset _)]
      rintro ⟨b, x⟩ hc
      obtain ⟨hbP, hx⟩ := Finset.mem_product.mp hc
      rw [Finset.mem_symmDiff]
      exact Or.inl ⟨Finset.mem_product.mpr ⟨hP_sub i hbP, hx⟩, by simp⟩
    have hRsynd : (P i ×ˢ ({a'} : Finset A)) \ RepSet ⊆ hgpZSynd G u1 u2 := by
      rintro ⟨b, x⟩ hc
      obtain ⟨hR, hnotRep⟩ := Finset.mem_sdiff.mp hc
      obtain ⟨hbP, hx⟩ := Finset.mem_product.mp hR
      have hx' : x = a' := Finset.mem_singleton.mp hx
      subst hx'
      simp only [hgpZSynd, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [huniqA i b x hbP hnotRep, hzeroB b x haNot, ite_eq_left h1in]; simp
    have hdrop_ge := noisyDrop_ge_of_private G u1 u2 D _ _ (P i ×ˢ ({a'} : Finset A)) RepSet hRsub hRsynd
    have hFcard : (hgpZSynd G (({a'} : Finset A).image fun x => (L i, x)) ((∅ : Finset B).image fun y => (y, b0))).card = G.dv := by
      rw [hgpZSynd_single_generator G (L i) b0 {a'} ∅ hSA_sub (Finset.empty_subset _), Finset.empty_product]
      have hsd : symmDiff (nB G (L i) ×ˢ ({a'} : Finset A)) ∅ = nB G (L i) ×ˢ ({a'} : Finset A) := by
        ext ⟨b, x⟩; simp [Finset.mem_symmDiff]
      rw [hsd, Finset.card_product, Finset.card_singleton, mul_one, nB, G.regA (L i)]
    have hPcard : (P i ×ˢ ({a'} : Finset A)).card = (P i).card := by simp
    rw [hFcard, hPcard] at hdrop_ge
    simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero, add_zero, mul_one] at hdrop_le
    linarith
  -- Apply `noisyDrop_ge_of_private` + `hterm` to every exterior-2 singleton `(b, M j)` (`b ∈ Ext2 j`)!
  have hbound_ext2 : ∀ (j : Fin s) (b : B), b ∈ Ext2 j →
      2 * ((Q j).card : ℝ) - (G.dc : ℝ) -
      2 * (((({b} : Finset B) ×ˢ Q j) ∩ RepSet).card : ℝ) -
      2 * (((({b} : Finset B) ×ˢ Q j) ∩ D).card : ℝ) ≤ ηFlip := by
    intro j b hb
    obtain ⟨_, hbNot, h2in⟩ := Finset.mem_filter.mp hb
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (show 0 < (nA G b).card by rw [nA, G.regB b]; exact hdc)
    have hSB_sub : ({b} : Finset B) ⊆ nB G a0 := by
      intro x hx; rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha0).2⟩
    have hdrop_le := hterm a0 (M j) ∅ {b} (Finset.empty_subset _) hSB_sub (by simp) (by simp; omega)
    have hRsub : ({b} : Finset B) ×ˢ Q j ⊆ hgpZSynd G ((∅ : Finset A).image fun x => (a0, x)) (({b} : Finset B).image fun y => (y, M j)) := by
      rw [hgpZSynd_single_generator G a0 (M j) ∅ {b} (Finset.empty_subset _) hSB_sub]
      rintro ⟨x, a'⟩ hc
      obtain ⟨hx, haQ⟩ := Finset.mem_product.mp hc
      rw [Finset.mem_symmDiff]
      exact Or.inr ⟨Finset.mem_product.mpr ⟨hx, hQ_sub j haQ⟩, by simp⟩
    have hRsynd : (({b} : Finset B) ×ˢ Q j) \ RepSet ⊆ hgpZSynd G u1 u2 := by
      rintro ⟨x, a'⟩ hc
      obtain ⟨hR, hnotRep⟩ := Finset.mem_sdiff.mp hc
      obtain ⟨hx, haQ⟩ := Finset.mem_product.mp hR
      have hx' : x = b := Finset.mem_singleton.mp hx
      subst hx'
      simp only [hgpZSynd, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hzeroA x a' hbNot, huniqB j x a' haQ hnotRep, ite_eq_left h2in]; simp
    have hdrop_ge := noisyDrop_ge_of_private G u1 u2 D _ _ (({b} : Finset B) ×ˢ Q j) RepSet hRsub hRsynd
    have hFcard : (hgpZSynd G ((∅ : Finset A).image fun x => (a0, x)) (({b} : Finset B).image fun y => (y, M j))).card = G.dc := by
      rw [hgpZSynd_single_generator G a0 (M j) ∅ {b} (Finset.empty_subset _) hSB_sub, Finset.product_empty]
      have hsd : symmDiff ∅ (({b} : Finset B) ×ˢ nA G (M j)) = ({b} : Finset B) ×ˢ nA G (M j) := by
        ext ⟨x, a'⟩; simp [Finset.mem_symmDiff]
      rw [hsd, Finset.card_product, Finset.card_singleton, one_mul, nA, G.regB (M j)]
    have hQcard : (({b} : Finset B) ×ˢ Q j).card = (Q j).card := by simp
    rw [hFcard, hQcard] at hdrop_ge
    simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero, zero_add, mul_one] at hdrop_le
    linarith
  -- Pairwise disjointness of all private regions gives `∑ |R ∩ X| ≤ |X|` for `X ∈ {RepSet, D}`!
  have hsum_inter_le : ∀ X : Finset (B × A),
      (∑ ij : Fin r × Fin s, (Rint ij.1 ij.2 ∩ X).card) +
      (∑ i : Fin r, ∑ a' ∈ Ext1 i, ((P i ×ˢ ({a'} : Finset A)) ∩ X).card) +
      (∑ j : Fin s, ∑ b ∈ Ext2 j, ((({b} : Finset B) ×ˢ Q j) ∩ X).card) ≤ X.card := by
    intro X
    let S1 := (Finset.univ : Finset (Fin r × Fin s)).biUnion fun ij => Rint ij.1 ij.2 ∩ X
    let S2 := (Finset.univ : Finset (Fin r)).biUnion fun i =>
      (Ext1 i).biUnion fun a' => (P i ×ˢ ({a'} : Finset A)) ∩ X
    let S3 := (Finset.univ : Finset (Fin s)).biUnion fun j =>
      (Ext2 j).biUnion fun b => (({b} : Finset B) ×ˢ Q j) ∩ X
    have hS1 : S1.card = ∑ ij : Fin r × Fin s, (Rint ij.1 ij.2 ∩ X).card := by
      apply Finset.card_biUnion
      rintro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      rintro ⟨b, a'⟩ h1 h2
      have h1R := (Finset.mem_inter.mp h1).1; have h2R := (Finset.mem_inter.mp h2).1
      have h1PQ : b ∈ P i1 ∧ a' ∈ Q j1 := by
        rw [Finset.mem_symmDiff] at h1R; rcases h1R with ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨(Finset.mem_product.mp h).1, (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1⟩
        · exact ⟨(Finset.mem_filter.mp (Finset.mem_product.mp h).1).1, (Finset.mem_product.mp h).2⟩
      have h2PQ : b ∈ P i2 ∧ a' ∈ Q j2 := by
        rw [Finset.mem_symmDiff] at h2R; rcases h2R with ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨(Finset.mem_product.mp h).1, (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1⟩
        · exact ⟨(Finset.mem_filter.mp (Finset.mem_product.mp h).1).1, (Finset.mem_product.mp h).2⟩
      exact hne (Prod.ext (by by_contra h; exact Finset.disjoint_left.mp (hP_disj h) h1PQ.1 h2PQ.1)
        (by by_contra h; exact Finset.disjoint_left.mp (hQ_disj h) h1PQ.2 h2PQ.2))
    have hS2 : S2.card = ∑ i : Fin r, ∑ a' ∈ Ext1 i, ((P i ×ˢ ({a'} : Finset A)) ∩ X).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.card_biUnion ?_
        intro a1 _ a2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        rintro ⟨b, a'⟩ h1 h2
        have e1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp h1).1).2
        have e2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp h2).1).2
        exact hne (e1.symm.trans e2)
      · intro i1 _ i2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        rintro ⟨b, a'⟩ h1 h2
        obtain ⟨_, _, hm1⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨_, _, hm2⟩ := Finset.mem_biUnion.mp h2
        exact Finset.disjoint_left.mp (hP_disj hne)
          (Finset.mem_product.mp (Finset.mem_inter.mp hm1).1).1
          (Finset.mem_product.mp (Finset.mem_inter.mp hm2).1).1
    have hS3 : S3.card = ∑ j : Fin s, ∑ b ∈ Ext2 j, ((({b} : Finset B) ×ˢ Q j) ∩ X).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => Finset.card_biUnion ?_
        intro b1 _ b2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        rintro ⟨b, a'⟩ h1 h2
        have e1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp h1).1).1
        have e2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp h2).1).1
        exact hne (e1.symm.trans e2)
      · intro j1 _ j2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        rintro ⟨b, a'⟩ h1 h2
        obtain ⟨_, _, hm1⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨_, _, hm2⟩ := Finset.mem_biUnion.mp h2
        exact Finset.disjoint_left.mp (hQ_disj hne)
          (Finset.mem_product.mp (Finset.mem_inter.mp hm1).1).2
          (Finset.mem_product.mp (Finset.mem_inter.mp hm2).1).2
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; rintro ⟨b, a'⟩ h1 h2
      obtain ⟨⟨i, j⟩, _, hm1⟩ := Finset.mem_biUnion.mp h1
      have h1R := (Finset.mem_inter.mp hm1).1
      have haQ : a' ∈ Q j := by
        rw [Finset.mem_symmDiff] at h1R; rcases h1R with ⟨h, _⟩ | ⟨h, _⟩
        · exact (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1
        · exact (Finset.mem_product.mp h).2
      obtain ⟨i', _, hm2⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨a0, ha0, hm2'⟩ := Finset.mem_biUnion.mp hm2
      have heq : a' = a0 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp hm2').1).2
      rw [heq] at haQ
      exact (Finset.mem_filter.mp ha0).2.1 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, haQ⟩)
    have hd123 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]; rintro ⟨b, a'⟩ h12 h3
      obtain ⟨j', _, hm3⟩ := Finset.mem_biUnion.mp h3
      obtain ⟨b0, hb0, hm3'⟩ := Finset.mem_biUnion.mp hm3
      have heq : b = b0 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp hm3').1).1
      have hbNot : b ∉ NBR1 := heq ▸ (Finset.mem_filter.mp hb0).2.1
      rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨⟨i, j⟩, _, hm1⟩ := Finset.mem_biUnion.mp h1
        have h1R := (Finset.mem_inter.mp hm1).1
        have hbP : b ∈ P i := by
          rw [Finset.mem_symmDiff] at h1R; rcases h1R with ⟨h, _⟩ | ⟨h, _⟩
          · exact (Finset.mem_product.mp h).1
          · exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).1
        exact hbNot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hbP⟩)
      · obtain ⟨i, _, hm2⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨_, _, hm2'⟩ := Finset.mem_biUnion.mp hm2
        exact hbNot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          (Finset.mem_product.mp (Finset.mem_inter.mp hm2').1).1⟩)
    rw [← hS1, ← hS2, ← hS3, ← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123]
    apply Finset.card_le_card
    intro c hc
    rcases Finset.mem_union.mp hc with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp h1; exact (Finset.mem_inter.mp hm).2
      · obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨_, _, hm'⟩ := Finset.mem_biUnion.mp hm; exact (Finset.mem_inter.mp hm').2
    · obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp h3
      obtain ⟨_, _, hm'⟩ := Finset.mem_biUnion.mp hm; exact (Finset.mem_inter.mp hm').2
  -- Now sum `hbound_int`, `hbound_ext1`, `hbound_ext2` and combine with `habelA`, `habelB`, `hRep_card`, `hsum_inter_le`!
  have hrow_part : ∀ i : Fin r, (∑ j : Fin s, (SA i j).card) + (Ext1 i).card = rowWt u1 (L i) := by
    intro i
    let S_all := Finset.univ.filter fun a' : A => (L i, a') ∈ u1
    have hS_eq : S_all.card = rowWt u1 (L i) := by
      unfold rowWt
      refine Finset.card_bij (fun a' _ => (L i, a'))
        (fun a' ha' => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha').2, rfl⟩)
        (fun _ _ _ _ h => congrArg Prod.snd h) ?_
      rintro ⟨a, a'⟩ hp; obtain ⟨hpe, hpa⟩ := Finset.mem_filter.mp hp; subst hpa
      exact ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe⟩, rfl⟩
    rw [← hS_eq]
    have hbi : (Finset.univ.biUnion fun j : Fin s => SA i j).card = ∑ j : Fin s, (SA i j).card :=
      Finset.card_biUnion fun j1 _ j2 _ hne =>
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hQ_disj hne)
    rw [← hbi, ← Finset.card_union_of_disjoint]
    · congr 1; ext a'
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, SA, Ext1,
        Finset.mem_filter, S_all, NAC2]
      constructor
      · rintro (⟨j, _, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h; by_cases hm : ∃ j : Fin s, a' ∈ Q j
        · obtain ⟨j, hj⟩ := hm; left; exact ⟨j, hj, h⟩
        · right; exact ⟨hm, h⟩
    · rw [Finset.disjoint_left]; intro a' h1 h2
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h1
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp hj).1⟩)
  have hcol_part : ∀ j : Fin s, (∑ i : Fin r, (SB i j).card) + (Ext2 j).card = colWt u2 (M j) := by
    intro j
    let S_all := Finset.univ.filter fun b : B => (b, M j) ∈ u2
    have hS_eq : S_all.card = colWt u2 (M j) := by
      unfold colWt
      refine Finset.card_bij (fun b _ => (b, M j))
        (fun b hb => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, rfl⟩)
        (fun _ _ _ _ h => congrArg Prod.fst h) ?_
      rintro ⟨b, b'⟩ hp; obtain ⟨hpe, hpb⟩ := Finset.mem_filter.mp hp; subst hpb
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe⟩, rfl⟩
    rw [← hS_eq]
    have hbi : (Finset.univ.biUnion fun i : Fin r => SB i j).card = ∑ i : Fin r, (SB i j).card :=
      Finset.card_biUnion fun i1 _ i2 _ hne =>
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hP_disj hne)
    rw [← hbi, ← Finset.card_union_of_disjoint]
    · congr 1; ext b
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, SB, Ext2,
        Finset.mem_filter, S_all, NBR1]
      constructor
      · rintro (⟨i, _, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h; by_cases hm : ∃ i : Fin r, b ∈ P i
        · obtain ⟨i, hi⟩ := hm; left; exact ⟨i, hi, h⟩
        · right; exact ⟨hm, h⟩
    · rw [Finset.disjoint_left]; intro b h1 h2
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩)
  -- Sum the three bounds
  have hsum1 := Finset.sum_le_sum fun ij (_ : ij ∈ Finset.univ) => hbound_int ij
  have hsum2 : ∑ i : Fin r, ∑ a' ∈ Ext1 i,
      (2 * ((P i).card : ℝ) - (G.dv : ℝ) -
        2 * (((P i ×ˢ ({a'} : Finset A)) ∩ RepSet).card : ℝ) -
        2 * (((P i ×ˢ ({a'} : Finset A)) ∩ D).card : ℝ)) ≤
      ∑ i : Fin r, ((Ext1 i).card : ℝ) * ηFlip := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc _ ≤ ∑ _a' ∈ Ext1 i, ηFlip := Finset.sum_le_sum fun a' ha' => hbound_ext1 i a' ha'
      _ = ((Ext1 i).card : ℝ) * ηFlip := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum3 : ∑ j : Fin s, ∑ b ∈ Ext2 j,
      (2 * ((Q j).card : ℝ) - (G.dc : ℝ) -
        2 * (((({b} : Finset B) ×ˢ Q j) ∩ RepSet).card : ℝ) -
        2 * (((({b} : Finset B) ×ˢ Q j) ∩ D).card : ℝ)) ≤
      ∑ j : Fin s, ((Ext2 j).card : ℝ) * ηFlip := by
    refine Finset.sum_le_sum fun j _ => ?_
    calc _ ≤ ∑ _b ∈ Ext2 j, ηFlip := Finset.sum_le_sum fun b hb => hbound_ext2 j b hb
      _ = ((Ext2 j).card : ℝ) * ηFlip := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Exact cardinality of `Rint i j`
  have hRint_card : ∀ i j,
      ((Rint i j).card : ℝ) =
        ((SA i j).card : ℝ) * ((P i).card : ℝ) + ((SB i j).card : ℝ) * ((Q j).card : ℝ) -
        2 * ((SA i j).card : ℝ) * ((SB i j).card : ℝ) := by
    intro i j
    have hnat := hgp_hook_syndrome_weight (Q j) (SA i j) (P i) (SB i j)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle : 2 * (SA i j).card * (SB i j).card ≤ (SA i j).card * (P i).card + (SB i j).card * (Q j).card := by
      have h1 : (SA i j).card * (SB i j).card ≤ (SA i j).card * (P i).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))
      have h2 : (SA i j).card * (SB i j).card ≤ (SB i j).card * (Q j).card := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))
      rw [Nat.mul_assoc]; omega
    rw [hnat, Nat.cast_sub hle]; push_cast; ring
  -- Evaluate total RHS = `ηFlip * (|u1| + |u2|)`
  have hRHS_eq :
      (∑ ij : Fin r × Fin s, ηFlip * (((SA ij.1 ij.2).card : ℝ) + ((SB ij.1 ij.2).card : ℝ))) +
      (∑ i : Fin r, ((Ext1 i).card : ℝ) * ηFlip) +
      (∑ j : Fin s, ((Ext2 j).card : ℝ) * ηFlip) =
      ηFlip * ((u1.card : ℝ) + (u2.card : ℝ)) := by
    have hA : (∑ ij : Fin r × Fin s, ((SA ij.1 ij.2).card : ℝ)) + (∑ i : Fin r, ((Ext1 i).card : ℝ)) =
        (u1.card : ℝ) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      have : ∑ i : Fin r, ((∑ j : Fin s, ((SA i j).card : ℝ)) + ((Ext1 i).card : ℝ)) =
          ∑ i : Fin r, (rowWt u1 (L i) : ℝ) :=
        Finset.sum_congr rfl fun i _ => by exact_mod_cast hrow_part i
      rw [this, ← Nat.cast_sum, hsum_w1]
    have hB : (∑ ij : Fin r × Fin s, ((SB ij.1 ij.2).card : ℝ)) + (∑ j : Fin s, ((Ext2 j).card : ℝ)) =
        (u2.card : ℝ) := by
      rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
      have : ∑ j : Fin s, ((∑ i : Fin r, ((SB i j).card : ℝ)) + ((Ext2 j).card : ℝ)) =
          ∑ j : Fin s, (colWt u2 (M j) : ℝ) :=
        Finset.sum_congr rfl fun j _ => by exact_mod_cast hcol_part j
      rw [this, ← Nat.cast_sum, hsum_w2]
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [← hA, ← hB]
    ring
  -- Evaluate the main `H_Z F - 2(|H_Z F| - |R(F)|)` part on the LHS
  have hRep_inter :
      (∑ ij : Fin r × Fin s, ((Rint ij.1 ij.2 ∩ RepSet).card : ℝ)) +
      (∑ i : Fin r, ∑ a' ∈ Ext1 i, (((P i ×ˢ ({a'} : Finset A)) ∩ RepSet).card : ℝ)) +
      (∑ j : Fin s, ∑ b ∈ Ext2 j, (((({b} : Finset B) ×ˢ Q j) ∩ RepSet).card : ℝ)) ≤
      (RepSet.card : ℝ) := by exact_mod_cast hsum_inter_le RepSet
  have hD_inter :
      (∑ ij : Fin r × Fin s, ((Rint ij.1 ij.2 ∩ D).card : ℝ)) +
      (∑ i : Fin r, ∑ a' ∈ Ext1 i, (((P i ×ˢ ({a'} : Finset A)) ∩ D).card : ℝ)) +
      (∑ j : Fin s, ∑ b ∈ Ext2 j, (((({b} : Finset B) ×ˢ Q j) ∩ D).card : ℝ)) ≤
      (D.card : ℝ) := by exact_mod_cast hsum_inter_le D
  -- Simplify `hsum1 + hsum2 + hsum3`
  have hcomb_LHS :
      (∑ ij : Fin r × Fin s,
        (((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ) + ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ) -
          2 * ((SA ij.1 ij.2).card : ℝ) * ((SB ij.1 ij.2).card : ℝ))) +
      (∑ i : Fin r, ((Ext1 i).card : ℝ) * (G.dv : ℝ)) +
      (∑ j : Fin s, ((Ext2 j).card : ℝ) * (G.dc : ℝ)) -
      2 * (∑ i : Fin r, (rowWt u1 (L i) : ℝ) * ((G.dv : ℝ) - ((P i).card : ℝ))) -
      2 * (∑ j : Fin s, (colWt u2 (M j) : ℝ) * ((G.dc : ℝ) - ((Q j).card : ℝ))) -
      2 * (RepSet.card : ℝ) - 2 * (D.card : ℝ) ≤
      ηFlip * ((u1.card : ℝ) + (u2.card : ℝ)) := by
    have hr1 : ∑ i : Fin r, (rowWt u1 (L i) : ℝ) * ((G.dv : ℝ) - ((P i).card : ℝ)) =
        (∑ ij : Fin r × Fin s, ((SA ij.1 ij.2).card : ℝ) * ((G.dv : ℝ) - ((P ij.1).card : ℝ))) +
        ∑ i : Fin r, ((Ext1 i).card : ℝ) * ((G.dv : ℝ) - ((P i).card : ℝ)) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only; rw [← Finset.sum_mul, ← add_mul]; congr 1
      exact_mod_cast (hrow_part i).symm
    have hr2 : ∑ j : Fin s, (colWt u2 (M j) : ℝ) * ((G.dc : ℝ) - ((Q j).card : ℝ)) =
        (∑ ij : Fin r × Fin s, ((SB ij.1 ij.2).card : ℝ) * ((G.dc : ℝ) - ((Q ij.2).card : ℝ))) +
        ∑ j : Fin s, ((Ext2 j).card : ℝ) * ((G.dc : ℝ) - ((Q j).card : ℝ)) := by
      rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only; rw [← Finset.sum_mul, ← add_mul]; congr 1
      exact_mod_cast (hcol_part j).symm
    have hs1 : ∑ ij : Fin r × Fin s,
        (2 * ((Rint ij.1 ij.2).card : ℝ) -
          (((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ) + ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ) -
            2 * ((SA ij.1 ij.2).card : ℝ) * ((SB ij.1 ij.2).card : ℝ)) -
          2 * ((Rint ij.1 ij.2 ∩ RepSet).card : ℝ) - 2 * ((Rint ij.1 ij.2 ∩ D).card : ℝ)) =
        (∑ ij : Fin r × Fin s,
          (((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ) + ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ) -
            2 * ((SA ij.1 ij.2).card : ℝ) * ((SB ij.1 ij.2).card : ℝ))) -
        2 * (∑ ij : Fin r × Fin s, ((SA ij.1 ij.2).card : ℝ) * ((G.dv : ℝ) - ((P ij.1).card : ℝ))) -
        2 * (∑ ij : Fin r × Fin s, ((SB ij.1 ij.2).card : ℝ) * ((G.dc : ℝ) - ((Q ij.2).card : ℝ))) -
        2 * (∑ ij : Fin r × Fin s, ((Rint ij.1 ij.2 ∩ RepSet).card : ℝ)) -
        2 * (∑ ij : Fin r × Fin s, ((Rint ij.1 ij.2 ∩ D).card : ℝ)) := by
      simp_rw [hRint_card, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hs2 : ∑ i : Fin r, ∑ a' ∈ Ext1 i,
        (2 * ((P i).card : ℝ) - (G.dv : ℝ) -
          2 * (((P i ×ˢ ({a'} : Finset A)) ∩ RepSet).card : ℝ) -
          2 * (((P i ×ˢ ({a'} : Finset A)) ∩ D).card : ℝ)) =
        (∑ i : Fin r, ((Ext1 i).card : ℝ) * (G.dv : ℝ)) -
        2 * (∑ i : Fin r, ((Ext1 i).card : ℝ) * ((G.dv : ℝ) - ((P i).card : ℝ))) -
        2 * (∑ i : Fin r, ∑ a' ∈ Ext1 i, (((P i ×ˢ ({a'} : Finset A)) ∩ RepSet).card : ℝ)) -
        2 * (∑ i : Fin r, ∑ a' ∈ Ext1 i, (((P i ×ˢ ({a'} : Finset A)) ∩ D).card : ℝ)) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have hfirst : (∑ i : Fin r, ((Ext1 i).card : ℝ) * (2 * ((P i).card : ℝ))) -
          (∑ i : Fin r, ((Ext1 i).card : ℝ) * (G.dv : ℝ)) =
          (∑ i : Fin r, ((Ext1 i).card : ℝ) * (G.dv : ℝ)) -
          2 * (∑ i : Fin r, ((Ext1 i).card : ℝ) * ((G.dv : ℝ) - ((P i).card : ℝ))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hfirst]
    have hs3 : ∑ j : Fin s, ∑ b ∈ Ext2 j,
        (2 * ((Q j).card : ℝ) - (G.dc : ℝ) -
          2 * (((({b} : Finset B) ×ˢ Q j) ∩ RepSet).card : ℝ) -
          2 * (((({b} : Finset B) ×ˢ Q j) ∩ D).card : ℝ)) =
        (∑ j : Fin s, ((Ext2 j).card : ℝ) * (G.dc : ℝ)) -
        2 * (∑ j : Fin s, ((Ext2 j).card : ℝ) * ((G.dc : ℝ) - ((Q j).card : ℝ))) -
        2 * (∑ j : Fin s, ∑ b ∈ Ext2 j, (((({b} : Finset B) ×ˢ Q j) ∩ RepSet).card : ℝ)) -
        2 * (∑ j : Fin s, ∑ b ∈ Ext2 j, (((({b} : Finset B) ×ˢ Q j) ∩ D).card : ℝ)) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have hfirst : (∑ j : Fin s, ((Ext2 j).card : ℝ) * (2 * ((Q j).card : ℝ))) -
          (∑ j : Fin s, ((Ext2 j).card : ℝ) * (G.dc : ℝ)) =
          (∑ j : Fin s, ((Ext2 j).card : ℝ) * (G.dc : ℝ)) -
          2 * (∑ j : Fin s, ((Ext2 j).card : ℝ) * ((G.dc : ℝ) - ((Q j).card : ℝ))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hfirst]
    linarith
  -- Bound the `H_Z F` sum from below by `cQuad * (dv * |u1| + dc * |u2|)`!
  have hc1 : cQuad ≤ 1 := by
    have hp := hcQuad 1 0 hdc (Nat.zero_le _) le_rfl (by omega)
    simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero, mul_zero, sub_zero] at hp
    have hdv_pos : (0 : ℝ) < (G.dv : ℝ) := Nat.cast_pos.mpr hdv
    nlinarith
  have hquad_sum :
      cQuad * ((G.dv : ℝ) * (u1.card : ℝ) + (G.dc : ℝ) * (u2.card : ℝ)) ≤
      (∑ ij : Fin r × Fin s,
        (((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ) + ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ) -
          2 * ((SA ij.1 ij.2).card : ℝ) * ((SB ij.1 ij.2).card : ℝ))) +
      (∑ i : Fin r, ((Ext1 i).card : ℝ) * (G.dv : ℝ)) +
      (∑ j : Fin s, ((Ext2 j).card : ℝ) * (G.dc : ℝ)) := by
    have hterm_ij : ∀ ij : Fin r × Fin s,
        cQuad * (((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ) + ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ)) ≤
        ((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ) + ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ) -
          2 * ((SA ij.1 ij.2).card : ℝ) * ((SB ij.1 ij.2).card : ℝ) := by
      rintro ⟨i, j⟩
      by_cases h0 : (SA i j).card + (SB i j).card = 0
      · have hA0 : (SA i j).card = 0 := by omega
        have hB0 : (SB i j).card = 0 := by omega
        simp [hA0, hB0]
      · have hp_le : (SA i j).card ≤ G.dc :=
          (Finset.card_le_card ((Finset.filter_subset _ _).trans (hQ_sub j))).trans_eq (by rw [nA]; exact G.regB (M j))
        have hq_le : (SB i j).card ≤ G.dv :=
          (Finset.card_le_card ((Finset.filter_subset _ _).trans (hP_sub i))).trans_eq (by rw [nB]; exact G.regA (L i))
        have hloc : (SA i j).card + (SB i j).card ≤ (G.dv + G.dc) / 2 :=
          (Nat.add_le_add (Finset.card_le_card (Finset.filter_subset_filter _ (hQ_sub j)))
            (Finset.card_le_card (Finset.filter_subset_filter _ (hP_sub i)))).trans (hmin (L i) (M j))
        exact hcQuad (SA i j).card (SB i j).card hp_le hq_le (by omega) hloc
    have hA : (∑ ij : Fin r × Fin s, ((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ)) +
        (∑ i : Fin r, ((Ext1 i).card : ℝ) * (G.dv : ℝ)) = (G.dv : ℝ) * (u1.card : ℝ) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      have : ∑ i : Fin r, ((∑ j : Fin s, ((SA i j).card : ℝ) * (G.dv : ℝ)) + ((Ext1 i).card : ℝ) * (G.dv : ℝ)) =
          ∑ i : Fin r, (rowWt u1 (L i) : ℝ) * (G.dv : ℝ) :=
        Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, ← add_mul]; congr 1; exact_mod_cast hrow_part i
      rw [this, ← Finset.sum_mul, ← Nat.cast_sum, hsum_w1, mul_comm]
    have hB : (∑ ij : Fin r × Fin s, ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ)) +
        (∑ j : Fin s, ((Ext2 j).card : ℝ) * (G.dc : ℝ)) = (G.dc : ℝ) * (u2.card : ℝ) := by
      rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
      have : ∑ j : Fin s, ((∑ i : Fin r, ((SB i j).card : ℝ) * (G.dc : ℝ)) + ((Ext2 j).card : ℝ) * (G.dc : ℝ)) =
          ∑ j : Fin s, (colWt u2 (M j) : ℝ) * (G.dc : ℝ) :=
        Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, ← add_mul]; congr 1; exact_mod_cast hcol_part j
      rw [this, ← Finset.sum_mul, ← Nat.cast_sum, hsum_w2, mul_comm]
    have h1 := Finset.sum_le_sum fun ij (_ : ij ∈ Finset.univ) => hterm_ij ij
    have h2 : cQuad * (∑ i : Fin r, ((Ext1 i).card : ℝ) * (G.dv : ℝ)) ≤
        ∑ i : Fin r, ((Ext1 i).card : ℝ) * (G.dv : ℝ) :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => by positivity) hc1
    have h3 : cQuad * (∑ j : Fin s, ((Ext2 j).card : ℝ) * (G.dc : ℝ)) ≤
        ∑ j : Fin s, ((Ext2 j).card : ℝ) * (G.dc : ℝ) :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => by positivity) hc1
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h1
    have hsum_eq : cQuad * ((G.dv : ℝ) * (u1.card : ℝ) + (G.dc : ℝ) * (u2.card : ℝ)) =
        cQuad * ((∑ ij : Fin r × Fin s, ((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ)) +
                 (∑ ij : Fin r × Fin s, ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ))) +
        cQuad * (∑ i : Fin r, ((Ext1 i).card : ℝ) * (G.dv : ℝ)) +
        cQuad * (∑ j : Fin s, ((Ext2 j).card : ℝ) * (G.dc : ℝ)) := by
      rw [← hA, ← hB]; ring
    linarith
  -- Final step: `(γ_SSF - ηFlip) * (|u1| + |u2|) ≤ 2 * |D|`!
  set γSSF : ℝ := min ((cQuad - 4 * G.δA) * (G.dv : ℝ)) ((cQuad - 4 * G.δB) * (G.dc : ℝ))
  have hγ_pos : 0 < γSSF - ηFlip := sub_pos.mpr hγ_gt
  have hm1 : γSSF * (u1.card : ℝ) ≤ (cQuad - 4 * G.δA) * (G.dv : ℝ) * (u1.card : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  have hm2 : γSSF * (u2.card : ℝ) ≤ (cQuad - 4 * G.δB) * (G.dc : ℝ) * (u2.card : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
  have hmul : (γSSF - ηFlip) * ((u1.card : ℝ) + (u2.card : ℝ)) ≤ 2 * (D.card : ℝ) := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ_pos]
  linarith

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.HgpAbelSsf
