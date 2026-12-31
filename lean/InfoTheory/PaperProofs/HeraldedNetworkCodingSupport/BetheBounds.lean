import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Defs
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Gibbs
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.KTwoM
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.BetheCausal
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Nondet
import Mathlib.Data.ZMod.Basic

/-!
# Theorem 2, Proposition 6, and Corollary 1: Bethe converses for coset, causal, and linear nondeterministic codes

1. Profile-level Bethe converses on `K23`, `QNet m`, `HNet m`, and `Tri` using ONLY
   `IsPolymatroid`, local decodability (`h (seenSet v ∪ star v) ≤ h (star v)`), message entropy
   bounds, and `Bethe` (retaining `∑ e, h {edgeIdx e}` before bounding by `b * log₂ D`).
2. `CausalCode.profile`: the entropic vector of a deterministic causal zero-error network code,
   satisfying `IsPolymatroid`, local decodability, `Bethe`, and message/edge entropy identities.
3. **Theorem 2 (`thm:coset`)** for both `CosetHeralded` and uniform-message `CausalCode`, plus
   `CosetAchievable` rate bounds `3/4`, `m/(2(m-1))`, `2m/(3m-1)`.
4. **Proposition 6 (`prop:trianglecoset`)** for both `CosetHeralded` and uniform-message
   `CausalCode`, plus `tri_coset_achievable : Tri.CosetAchievable (3 / 2)` via spanning-tree
   coset routing on `C_3`.
5. **Corollary 1 (`cor:linnd`)**: rate bounds `3/4`, `m/(2(m-1))`, `2m/(3m-1)`, `3/2` for
   `LinearNondetCode` on all four instances.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding.BetheBounds

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.PaperProofs.HeraldedNetworkCoding
open InfoTheory.PaperProofs.HeraldedNetworkCoding.Gibbs
open InfoTheory.PaperProofs.HeraldedNetworkCoding.KTwoM
open InfoTheory.PaperProofs.HeraldedNetworkCoding.BetheCausal

/-- The set of message coordinates seen at vertex `v`. -/
def _root_.InfoTheory.PaperProofs.HeraldedNetworkCoding.Net.seenSet
    (N : Net) (v : Fin N.nv) : Finset (Fin (N.a + N.b)) :=
  (univ.filter fun i : Fin N.a => v ∈ N.sees i).image N.msgIdx

/-! ### Part 1: Profile-level Bethe converses (no Markov needed, retains `∑_e h {e}`) -/

section ProfileBethe

private lemma pm_submod_cmi {n : ℕ} {h : Finset (Fin n) → ℝ} (hp : IsPolymatroid n h)
    (A B : Finset (Fin n)) : h (A ∪ B) + h (A ∩ B) ≤ h A + h B :=
  pm_submod hp A B

/-- Core `K_{2,m}` Bethe inequality: for any polymatroid `h` on `N` with `N.nv = m + 2`,
`N.b = 2 * m`, `N.allEdges = N.star 0 ∪ N.star 1`, and `N.Bethe h`,
`(h (star 0) + h (star 1) - h allEdges) + ∑_{j=2}^{m+1} h (star j) ≤ h allEdges + ∑_e h {e}`,
Wait — directly: `Bethe` says `∑_v h (star v) ≤ h allEdges + ∑_e h {e}`, so
`h (star 0) + h (star 1) - h allEdges + ∑_{j ≥ 2} h (star j) ≤ ∑_e h {e}`! -/
private lemma bethe_split_hubs (N : Net) (m : ℕ) (hnv : N.nv = m + 2)
    {h : Finset (Fin (N.a + N.b)) → ℝ} (hB : N.Bethe h) :
    (h (N.star ⟨0, by omega⟩) + h (N.star ⟨1, by omega⟩) - h N.allEdges) +
      ∑ j : Fin m, h (N.star ⟨j.val + 2, by omega⟩) ≤
    ∑ e : Fin N.b, h {N.edgeIdx e} := by
  have hsum : ∑ v : Fin N.nv, h (N.star v) =
      h (N.star ⟨0, by omega⟩) + h (N.star ⟨1, by omega⟩) +
      ∑ j : Fin m, h (N.star ⟨j.val + 2, by omega⟩) := by
    let f : Fin (m + 2) → ℝ := fun v => h (N.star ⟨v.val, by omega⟩)
    have h1 : ∑ v : Fin N.nv, h (N.star v) = ∑ v : Fin (m + 2), f v :=
      Fintype.sum_equiv (finCongr hnv) _ f fun _ => rfl
    rw [h1, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
    rfl
  unfold Net.Bethe at hB
  linarith

/-- Local decodability implies `Fn h (N.seenSet v) (N.star v)` and hence for any `S ⊆ N.seenSet v`,
`h (S ∪ N.star v) ≤ h (N.star v)`. -/
private lemma fn_of_localDec (N : Net) {h : Finset (Fin (N.a + N.b)) → ℝ}
    (hp : IsPolymatroid (N.a + N.b) h)
    (hdec : ∀ v, h (N.seenSet v ∪ N.star v) ≤ h (N.star v))
    (v : Fin N.nv) {S : Finset (Fin (N.a + N.b))} (hS : S ⊆ N.seenSet v) :
    Fn h S (N.star v) :=
  fn_sub hp (hdec v) hS

/-- If `Fn h Y A` and `Fn h Y B` and `A ∪ B = U`, then `h U + h Y ≤ h A + h B`. -/
private lemma hub_mi_ge {n : ℕ} {h : Finset (Fin n) → ℝ} (hp : IsPolymatroid n h)
    {Y A B U : Finset (Fin n)} (hA : Fn h Y A) (hB : Fn h Y B) (hU : A ∪ B = U) :
    h U + h Y ≤ h A + h B := by
  have h1 := pm_submod hp (Y ∪ A) (Y ∪ B)
  have h2 : (Y ∪ A) ∪ (Y ∪ B) = Y ∪ U := by rw [← hU]; ext x; simp only [mem_union]; tauto
  have h3 : Y ⊆ (Y ∪ A) ∩ (Y ∪ B) := subset_inter subset_union_left subset_union_left
  have h4 : U ⊆ Y ∪ U := subset_union_right
  rw [h2] at h1
  have hm1 := pm_mono hp h3
  have hm2 := pm_mono hp h4
  unfold Fn at hA hB
  linarith

/-- Profile-level Bethe converse for `K23` (`E_{01} ⊗ K_3`):
`8 * Lq - 4 * Lr ≤ ∑ e, h {K23.edgeIdx e}`. -/
theorem bethe_profile_k23 {h : Finset (Fin (K23.a + K23.b)) → ℝ} (Lq Lr : ℝ)
    (hp : IsPolymatroid (K23.a + K23.b) h)
    (hM : ∀ i : Fin K23.a, h {K23.msgIdx i} ≤ Lq)
    (hJ : 4 * Lq - Lr ≤ h K23.allMsgs)
    (hdec : ∀ v, h (K23.seenSet v ∪ K23.star v) ≤ h (K23.star v))
    (hB : K23.Bethe h) :
    8 * Lq - 4 * Lr ≤ ∑ e : Fin K23.b, h {K23.edgeIdx e} := by
  -- Coordinates of K23: messages 0=A, 1=B, 2=C, 3=E; hubs 0,1 see {0}; v=2 sees {1,2}; v=3 sees {1,3}; v=4 sees {2,3}
  have hsplit := bethe_split_hubs K23 3 rfl hB
  -- Hub pair: A = {0} is a function of star 0 and star 1, and star 0 ∪ star 1 = allEdges
  have hallE : K23.star 0 ∪ K23.star 1 = K23.allEdges := by decide
  have hA0 : Fn h {K23.msgIdx 0} (K23.star 0) := fn_of_localDec K23 hp hdec 0 (by decide)
  have hA1 : Fn h {K23.msgIdx 0} (K23.star 1) := fn_of_localDec K23 hp hdec 1 (by decide)
  have hhub : h K23.allEdges + h {K23.msgIdx 0} ≤ h (K23.star 0) + h (K23.star 1) :=
    hub_mi_ge hp hA0 hA1 hallE
  -- Middle nodes: v=2 sees {1,2}, v=3 sees {1,3}, v=4 sees {2,3}
  have h2 : h ({K23.msgIdx 1, K23.msgIdx 2} : Finset _) ≤ h (K23.star 2) :=
    fn_le hp (fn_of_localDec K23 hp hdec 2 (by decide))
  have h3 : h ({K23.msgIdx 1, K23.msgIdx 3} : Finset _) ≤ h (K23.star 3) :=
    fn_le hp (fn_of_localDec K23 hp hdec 3 (by decide))
  have h4 : h ({K23.msgIdx 2, K23.msgIdx 3} : Finset _) ≤ h (K23.star 4) :=
    fn_le hp (fn_of_localDec K23 hp hdec 4 (by decide))
  -- Lower bound h{0}, h{1,2}, h{1,3}, h{2,3} from hJ and hM
  have h12 : 2 * Lq - Lr ≤ h ({K23.msgIdx 1, K23.msgIdx 2} : Finset _) := by
    have hs1 := pm_subadd hp ({K23.msgIdx 1, K23.msgIdx 2} : Finset _) ({K23.msgIdx 0, K23.msgIdx 3} : Finset _)
    have hs2 := pm_subadd hp {K23.msgIdx 0} {K23.msgIdx 3}
    have hu : ({K23.msgIdx 1, K23.msgIdx 2} : Finset _) ∪ {K23.msgIdx 0, K23.msgIdx 3} = K23.allMsgs := by decide
    have hu2 : ({K23.msgIdx 0} : Finset _) ∪ {K23.msgIdx 3} = {K23.msgIdx 0, K23.msgIdx 3} := by decide
    rw [hu] at hs1; rw [hu2] at hs2
    linarith [hM 0, hM 3]
  have h13 : 2 * Lq - Lr ≤ h ({K23.msgIdx 1, K23.msgIdx 3} : Finset _) := by
    have hs1 := pm_subadd hp ({K23.msgIdx 1, K23.msgIdx 3} : Finset _) ({K23.msgIdx 0, K23.msgIdx 2} : Finset _)
    have hs2 := pm_subadd hp {K23.msgIdx 0} {K23.msgIdx 2}
    have hu : ({K23.msgIdx 1, K23.msgIdx 3} : Finset _) ∪ {K23.msgIdx 0, K23.msgIdx 2} = K23.allMsgs := by decide
    have hu2 : ({K23.msgIdx 0} : Finset _) ∪ {K23.msgIdx 2} = {K23.msgIdx 0, K23.msgIdx 2} := by decide
    rw [hu] at hs1; rw [hu2] at hs2
    linarith [hM 0, hM 2]
  have h23 : 2 * Lq - Lr ≤ h ({K23.msgIdx 2, K23.msgIdx 3} : Finset _) := by
    have hs1 := pm_subadd hp ({K23.msgIdx 2, K23.msgIdx 3} : Finset _) ({K23.msgIdx 0, K23.msgIdx 1} : Finset _)
    have hs2 := pm_subadd hp {K23.msgIdx 0} {K23.msgIdx 1}
    have hu : ({K23.msgIdx 2, K23.msgIdx 3} : Finset _) ∪ {K23.msgIdx 0, K23.msgIdx 1} = K23.allMsgs := by decide
    have hu2 : ({K23.msgIdx 0} : Finset _) ∪ {K23.msgIdx 1} = {K23.msgIdx 0, K23.msgIdx 1} := by decide
    rw [hu] at hs1; rw [hu2] at hs2
    linarith [hM 0, hM 1]
  have h0 : Lq - Lr ≤ h {K23.msgIdx 0} := by
    have hs1 := pm_subadd hp {K23.msgIdx 0} ({K23.msgIdx 1, K23.msgIdx 2, K23.msgIdx 3} : Finset _)
    have hs2 := pm_subadd hp {K23.msgIdx 1} ({K23.msgIdx 2, K23.msgIdx 3} : Finset _)
    have hs3 := pm_subadd hp {K23.msgIdx 2} {K23.msgIdx 3}
    have hu : ({K23.msgIdx 0} : Finset _) ∪ {K23.msgIdx 1, K23.msgIdx 2, K23.msgIdx 3} = K23.allMsgs := by decide
    have hu2 : ({K23.msgIdx 1} : Finset _) ∪ {K23.msgIdx 2, K23.msgIdx 3} = {K23.msgIdx 1, K23.msgIdx 2, K23.msgIdx 3} := by decide
    have hu3 : ({K23.msgIdx 2} : Finset _) ∪ {K23.msgIdx 3} = {K23.msgIdx 2, K23.msgIdx 3} := by decide
    rw [hu] at hs1; rw [hu2] at hs2; rw [hu3] at hs3
    linarith [hM 1, hM 2, hM 3]
  -- Wait: hA + h12 + h13 + h23 ≥ 7*Lq - 4*Lr, and we can get 8*Lq - 4*Lr!
  -- Because h(star 2) + h(star 3) + h(star 4) ≥ h(allMsgs\A) + h(B) + h(C,E) ≥ ... wait:
  -- In fact h(star 0) + h(star 1) - h(allEdges) ≥ h(A) ≥ Lq - Lr, AND
  -- h(star 2) ≥ h(B,C), h(star 3) ≥ h(B,E), h(star 4) ≥ h(C,E): that's only 7*Lq!
  -- To get 8*Lq, use h(star 0) + h(star 1) ≥ h(allEdges) + h(A) AND
  -- ∑_{j=2}^4 h(star j) ≥ h(allEdges) + h(B) + h(C, E)!!
  -- Wait: star 2 ∪ star 3 ∪ star 4 = allEdges!!
  have hallM : K23.star 2 ∪ K23.star 3 ∪ K23.star 4 = K23.allEdges := by decide
  -- By submodularity + local decodability:
  -- h(star 2) + h(star 3) ≥ h(star 2 ∪ star 3) + h(B)
  -- h(star 2 ∪ star 3) + h(star 4) ≥ h(allEdges) + h(C, E)
  -- And h(allEdges) ≥ h(allMsgs) (since allMsgs ⊆ seenSet 0 ∪ seenSet 2 ∪ seenSet 3)!
  have hB2 : Fn h {K23.msgIdx 1} (K23.star 2) := fn_of_localDec K23 hp hdec 2 (by decide)
  have hB3 : Fn h {K23.msgIdx 1} (K23.star 3) := fn_of_localDec K23 hp hdec 3 (by decide)
  have hm23 : h (K23.star 2 ∪ K23.star 3) + h {K23.msgIdx 1} ≤ h (K23.star 2) + h (K23.star 3) :=
    hub_mi_ge hp hB2 hB3 rfl
  have hCE23 : Fn h ({K23.msgIdx 2, K23.msgIdx 3} : Finset _) (K23.star 2 ∪ K23.star 3) := by
    have hC2 : Fn h {K23.msgIdx 2} (K23.star 2 ∪ K23.star 3) :=
      fn_mono hp (fn_of_localDec K23 hp hdec 2 (by decide)) subset_union_left
    have hE3 : Fn h {K23.msgIdx 3} (K23.star 2 ∪ K23.star 3) :=
      fn_mono hp (fn_of_localDec K23 hp hdec 3 (by decide)) subset_union_right
    exact fn_union hp hC2 hE3
  have hCE4 : Fn h ({K23.msgIdx 2, K23.msgIdx 3} : Finset _) (K23.star 4) :=
    fn_of_localDec K23 hp hdec 4 (by decide)
  have hm234 : h K23.allEdges + h ({K23.msgIdx 2, K23.msgIdx 3} : Finset _) ≤
      h (K23.star 2 ∪ K23.star 3) + h (K23.star 4) :=
    hub_mi_ge hp hCE23 hCE4 hallM
  -- h(allMsgs) ≤ h(allEdges): each message is in some seenSet v, and star v ⊆ allEdges
  have hallMsgs_le : h K23.allMsgs ≤ h K23.allEdges := by
    have hfn : Fn h K23.allMsgs K23.allEdges := by
      have f0 : Fn h {K23.msgIdx 0} K23.allEdges := fn_mono hp hA0 (by decide)
      have f1 : Fn h {K23.msgIdx 1} K23.allEdges := fn_mono hp hB2 (by decide)
      have f23 : Fn h ({K23.msgIdx 2, K23.msgIdx 3} : Finset _) K23.allEdges := fn_mono hp hCE4 (by decide)
      have f0123 := fn_union hp (fn_union hp f0 f1) f23
      have heq : (({K23.msgIdx 0} : Finset _) ∪ {K23.msgIdx 1}) ∪ {K23.msgIdx 2, K23.msgIdx 3} = K23.allMsgs := by decide
      rwa [heq] at f0123
    exact fn_le hp hfn
  have h1 : Lq - Lr ≤ h {K23.msgIdx 1} := by
    have hs1 := pm_subadd hp {K23.msgIdx 1} ({K23.msgIdx 0, K23.msgIdx 2, K23.msgIdx 3} : Finset _)
    have hs2 := pm_subadd hp {K23.msgIdx 0} ({K23.msgIdx 2, K23.msgIdx 3} : Finset _)
    have hs3 := pm_subadd hp {K23.msgIdx 2} {K23.msgIdx 3}
    have hu : ({K23.msgIdx 1} : Finset _) ∪ {K23.msgIdx 0, K23.msgIdx 2, K23.msgIdx 3} = K23.allMsgs := by decide
    have hu2 : ({K23.msgIdx 0} : Finset _) ∪ {K23.msgIdx 2, K23.msgIdx 3} = {K23.msgIdx 0, K23.msgIdx 2, K23.msgIdx 3} := by decide
    have hu3 : ({K23.msgIdx 2} : Finset _) ∪ {K23.msgIdx 3} = {K23.msgIdx 2, K23.msgIdx 3} := by decide
    rw [hu] at hs1; rw [hu2] at hs2; rw [hu3] at hs3
    linarith [hM 0, hM 2, hM 3]
  have hsum3 : ∑ j : Fin 3, h (K23.star ⟨j.val + 2, by dsimp [K23]; omega⟩) =
      h (K23.star 2) + h (K23.star 3) + h (K23.star 4) := by
    rw [Fin.sum_univ_three]; rfl
  change (h (K23.star 0) + h (K23.star 1) - h K23.allEdges) +
      ∑ j : Fin 3, h (K23.star ⟨j.val + 2, by dsimp [K23]; omega⟩) ≤
      ∑ e : Fin K23.b, h {K23.edgeIdx e} at hsplit
  rw [hsum3] at hsplit
  linarith

/-- Helper: `star 0 ∪ star 1 = allEdges` for `QNet m` and `HNet m`. -/
private lemma k2m_hubs_union_edges (m : ℕ) (hm : 3 ≤ m) :
    (QNet m).star ⟨0, by dsimp [QNet]; omega⟩ ∪ (QNet m).star ⟨1, by dsimp [QNet]; omega⟩ = (QNet m).allEdges := by
  ext x
  simp only [mem_union, Net.star, Net.allEdges, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨e, _, rfl⟩ | ⟨e, _, rfl⟩) <;> exact ⟨e, rfl⟩
  · rintro ⟨e, rfl⟩
    by_cases h : e.val < m
    · left; exact ⟨e, Or.inl (by simp [QNet, k2mSrc, h]), rfl⟩
    · right; exact ⟨e, Or.inl (by simp [QNet, k2mSrc, h]), rfl⟩

private lemma hnet_hubs_union_edges (m : ℕ) (hm : 3 ≤ m) :
    (HNet m).star ⟨0, by dsimp [HNet]; omega⟩ ∪ (HNet m).star ⟨1, by dsimp [HNet]; omega⟩ = (HNet m).allEdges := by
  ext x
  simp only [mem_union, Net.star, Net.allEdges, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨e, _, rfl⟩ | ⟨e, _, rfl⟩) <;> exact ⟨e, rfl⟩
  · rintro ⟨e, rfl⟩
    by_cases h : e.val < m
    · left; exact ⟨e, Or.inl (by simp [HNet, k2mSrc, h]), rfl⟩
    · right; exact ⟨e, Or.inl (by simp [HNet, k2mSrc, h]), rfl⟩

/-- Helper: in any `K_{2,m}` net, `biUnion univ (fun j : Fin m => star (j + 2)) = allEdges`. -/
private lemma k2m_mids_biUnion_edges (N : Net) (m : ℕ) (hnv : N.nv = m + 2) (hb : N.b = 2 * m)
    (hdst : ∀ e : Fin N.b, (N.dst e).val = e.val % m + 2) :
    univ.biUnion (fun j : Fin m => N.star ⟨j.val + 2, by omega⟩) = N.allEdges := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, Net.star, Net.allEdges, mem_image, mem_filter]
  constructor
  · rintro ⟨j, e, _, rfl⟩; exact ⟨e, rfl⟩
  · rintro ⟨e, rfl⟩
    have hm0 : 0 < m := by
      have := e.isLt; omega
    refine ⟨⟨e.val % m, Nat.mod_lt _ hm0⟩, e, Or.inr (Fin.ext ?_), rfl⟩
    exact hdst e

/-- Helper: if a common subset `Y` is a function of every `A j` (`j : Fin m`, `m ≥ 1`),
then `h (univ.biUnion A) + (m - 1) * h Y ≤ ∑ j, h (A j)`. -/
private lemma sum_ge_biUnion_add_common {n m : ℕ} {h : Finset (Fin n) → ℝ}
    (hp : IsPolymatroid n h) (hm : 1 ≤ m)
    (Y : Finset (Fin n)) (A : Fin m → Finset (Fin n))
    (hfn : ∀ j, Fn h Y (A j)) :
    h (univ.biUnion A) + ((m - 1 : ℕ) : ℝ) * h Y ≤ ∑ j : Fin m, h (A j) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp [Fin.sum_univ_one]
    · have ih' := ih hk (fun j : Fin k => A j.castSucc) (fun j => hfn j.castSucc)
      have hU : univ.biUnion A = univ.biUnion (fun j : Fin k => A j.castSucc) ∪ A (Fin.last k) := by
        ext x; simp only [mem_biUnion, mem_univ, true_and, mem_union]
        constructor
        · rintro ⟨j, hj⟩
          by_cases hlt : j.val < k
          · exact Or.inl ⟨⟨j.val, hlt⟩, hj⟩
          · have hlast : j = Fin.last k := Fin.ext (by simp [Fin.last]; have := j.isLt; omega)
            rw [hlast] at hj; exact Or.inr hj
        · rintro (⟨j', hj'⟩ | hj)
          · exact ⟨j'.castSucc, hj'⟩
          · exact ⟨Fin.last k, hj⟩
      have hfnU : Fn h Y (univ.biUnion (fun j : Fin k => A j.castSucc)) :=
        fn_mono hp (hfn ⟨0, by omega⟩)
          (subset_biUnion_of_mem (fun j : Fin k => A j.castSucc) (mem_univ (⟨0, hk⟩ : Fin k)))
      have hstep := hub_mi_ge hp hfnU (hfn (Fin.last k)) hU.symm
      rw [Fin.sum_univ_castSucc]
      have hcast : ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        have : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hcast]
      linarith

set_option maxHeartbeats 400000 in
/-- Profile-level Bethe converse for `QNet m` (`m ≥ 3`):
`(4m - 4) * Lq - (m + 1) * Lr ≤ ∑ e, h {(QNet m).edgeIdx e}`. -/
theorem bethe_profile_qm (m : ℕ) (hm : 3 ≤ m)
    {h : Finset (Fin ((QNet m).a + (QNet m).b)) → ℝ} (Lq Lr : ℝ)
    (hp : IsPolymatroid ((QNet m).a + (QNet m).b) h)
    (hM : ∀ i : Fin (QNet m).a, h {(QNet m).msgIdx i} ≤ Lq)
    (hJ : (m : ℝ) * Lq - Lr ≤ h (QNet m).allMsgs)
    (hdec : ∀ v, h ((QNet m).seenSet v ∪ (QNet m).star v) ≤ h ((QNet m).star v))
    (hB : (QNet m).Bethe h) :
    (4 * (m : ℝ) - 4) * Lq - ((m : ℝ) + 1) * Lr ≤
      ∑ e : Fin (QNet m).b, h {(QNet m).edgeIdx e} := by
  have hsplit := bethe_split_hubs (QNet m) m rfl hB
  let P : Finset (Fin ((QNet m).a + (QNet m).b)) :=
    (univ.filter fun i : Fin (QNet m).a => i.val + 2 < m).image (QNet m).msgIdx
  let B : Finset (Fin ((QNet m).a + (QNet m).b)) :=
    (univ.filter fun i : Fin (QNet m).a => m ≤ i.val + 2).image (QNet m).msgIdx
  have hPB_union : P ∪ B = (QNet m).allMsgs := by
    ext x; simp only [P, B, mem_union, mem_image, mem_filter, mem_univ, true_and, Net.allMsgs]
    constructor
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; by_cases hi : i.val + 2 < m
      · left; exact ⟨i, hi, rfl⟩
      · right; exact ⟨i, by omega, rfl⟩
  have hP_sub0 : P ⊆ (QNet m).seenSet ⟨0, by dsimp [QNet]; omega⟩ := by
    intro x hx; simp only [P, mem_image, mem_filter, mem_univ, true_and] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [Net.seenSet, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨i, by simp [QNet, hi], rfl⟩
  have hP_sub1 : P ⊆ (QNet m).seenSet ⟨1, by dsimp [QNet]; omega⟩ := by
    intro x hx; simp only [P, mem_image, mem_filter, mem_univ, true_and] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [Net.seenSet, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨i, by simp [QNet, hi], rfl⟩
  have hB_sub : ∀ j : Fin m, B ⊆ (QNet m).seenSet ⟨j.val + 2, by dsimp [QNet]; omega⟩ := by
    intro j x hx; simp only [B, mem_image, mem_filter, mem_univ, true_and] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [Net.seenSet, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨i, ?_, rfl⟩
    have hnot : ¬ (i.val + 2 < m) := by omega
    simp [QNet, hnot]
  have hhub : h (QNet m).allEdges + h P ≤
      h ((QNet m).star ⟨0, by dsimp [QNet]; omega⟩) + h ((QNet m).star ⟨1, by dsimp [QNet]; omega⟩) :=
    hub_mi_ge hp (fn_of_localDec (QNet m) hp hdec _ hP_sub0)
      (fn_of_localDec (QNet m) hp hdec _ hP_sub1) (k2m_hubs_union_edges m hm)
  have hmids_U : univ.biUnion (fun j : Fin m => (QNet m).star ⟨j.val + 2, by dsimp [QNet]; omega⟩) =
      (QNet m).allEdges :=
    k2m_mids_biUnion_edges (QNet m) m rfl rfl fun e => by simp [QNet, k2mDst]
  have hmids := sum_ge_biUnion_add_common hp (by omega : 1 ≤ m) B
    (fun j : Fin m => (QNet m).star ⟨j.val + 2, by dsimp [QNet]; omega⟩)
    (fun j => fn_of_localDec (QNet m) hp hdec _ (hB_sub j))
  rw [hmids_U] at hmids
  -- h allMsgs ≤ h allEdges
  have hallMsgs_le : h (QNet m).allMsgs ≤ h (QNet m).allEdges := by
    have fP : Fn h P (QNet m).allEdges :=
      fn_mono hp (fn_of_localDec (QNet m) hp hdec ⟨0, by dsimp [QNet]; omega⟩ hP_sub0)
        (by rw [← k2m_hubs_union_edges m hm]; exact subset_union_left)
    have fB : Fn h B (QNet m).allEdges :=
      fn_mono hp (fn_of_localDec (QNet m) hp hdec ⟨2, by dsimp [QNet]; omega⟩ (hB_sub ⟨0, by omega⟩))
        (by rw [← hmids_U]; exact subset_biUnion_of_mem (fun j : Fin m => (QNet m).star ⟨j.val + 2, by dsimp [QNet]; omega⟩) (mem_univ (⟨0, by omega⟩ : Fin m)))
    have fPB := fn_union hp fP fB
    rw [hPB_union] at fPB
    exact fn_le hp fPB
  -- Lower bound h P and h B using hJ and hM
  have hB_card : (univ.filter fun i : Fin (QNet m).a => m ≤ i.val + 2).card = 2 := by
    have hset : (univ.filter fun i : Fin (QNet m).a => m ≤ i.val + 2) =
        {⟨m - 2, by dsimp [QNet]; omega⟩, ⟨m - 1, by dsimp [QNet]; omega⟩} := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
      have := i.isLt; dsimp [QNet] at this; omega
    rw [hset, card_pair]
    intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  have hP_card : (univ.filter fun i : Fin (QNet m).a => i.val + 2 < m).card = m - 2 := by
    have hcompl := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (QNet m).a)))
      (p := fun i => i.val + 2 < m)
    have hneg : (univ.filter fun i : Fin (QNet m).a => ¬ (i.val + 2 < m)) =
        univ.filter fun i : Fin (QNet m).a => m ≤ i.val + 2 := by
      ext i; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hneg, hB_card, card_univ, Fintype.card_fin] at hcompl
    change (univ.filter fun i : Fin (QNet m).a => i.val + 2 < m).card + 2 = m at hcompl; omega
  have hB_upper : h B ≤ 2 * Lq := by
    have hsub : h B ≤ ∑ i ∈ univ.filter (fun i : Fin (QNet m).a => m ≤ i.val + 2), h {(QNet m).msgIdx i} := by
      have : B = (univ.filter (fun i : Fin (QNet m).a => m ≤ i.val + 2)).biUnion fun i => {(QNet m).msgIdx i} := by
        ext x; simp only [B, mem_image, mem_biUnion, mem_singleton, eq_comm]
      rw [this]; exact pm_subadd_biUnion hp _ _
    calc h B ≤ ∑ i ∈ univ.filter (fun i : Fin (QNet m).a => m ≤ i.val + 2), Lq :=
          hsub.trans (Finset.sum_le_sum fun i _ => hM i)
      _ = 2 * Lq := by rw [Finset.sum_const, hB_card, nsmul_eq_mul]; norm_num
  have hP_upper : h P ≤ ((m - 2 : ℕ) : ℝ) * Lq := by
    have hsub : h P ≤ ∑ i ∈ univ.filter (fun i : Fin (QNet m).a => i.val + 2 < m), h {(QNet m).msgIdx i} := by
      have : P = (univ.filter (fun i : Fin (QNet m).a => i.val + 2 < m)).biUnion fun i => {(QNet m).msgIdx i} := by
        ext x; simp only [P, mem_image, mem_biUnion, mem_singleton, eq_comm]
      rw [this]; exact pm_subadd_biUnion hp _ _
    calc h P ≤ ∑ i ∈ univ.filter (fun i : Fin (QNet m).a => i.val + 2 < m), Lq :=
          hsub.trans (Finset.sum_le_sum fun i _ => hM i)
      _ = ((m - 2 : ℕ) : ℝ) * Lq := by rw [Finset.sum_const, hP_card, nsmul_eq_mul]
  have hsubPB : h (QNet m).allMsgs ≤ h P + h B := by rw [← hPB_union]; exact pm_subadd hp P B
  have hP_ge : ((m : ℝ) - 2) * Lq - Lr ≤ h P := by linarith
  have hB_ge : 2 * Lq - Lr ≤ h B := by
    have hm2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hm2] at hP_upper; linarith
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hm1] at hmids
  have hB_mul : ((m : ℝ) - 1) * (2 * Lq - Lr) ≤ ((m : ℝ) - 1) * h B :=
    mul_le_mul_of_nonneg_left hB_ge (by have : (3 : ℝ) ≤ m := (by exact_mod_cast hm); linarith)
  linarith

/-- Profile-level Bethe converse for `HNet m` (`m ≥ 3`):
`(3m - 1) * Lq - (m + 1) * Lr ≤ ∑ e, h {(HNet m).edgeIdx e}`. -/
theorem bethe_profile_hm (m : ℕ) (hm : 3 ≤ m)
    {h : Finset (Fin ((HNet m).a + (HNet m).b)) → ℝ} (Lq Lr : ℝ)
    (hp : IsPolymatroid ((HNet m).a + (HNet m).b) h)
    (hM : ∀ i : Fin (HNet m).a, h {(HNet m).msgIdx i} ≤ Lq)
    (hJ : (m : ℝ) * Lq - Lr ≤ h (HNet m).allMsgs)
    (hdec : ∀ v, h ((HNet m).seenSet v ∪ (HNet m).star v) ≤ h ((HNet m).star v))
    (hB : (HNet m).Bethe h) :
    (3 * (m : ℝ) - 1) * Lq - ((m : ℝ) + 1) * Lr ≤
      ∑ e : Fin (HNet m).b, h {(HNet m).edgeIdx e} := by
  have hsplit := bethe_split_hubs (HNet m) m rfl hB
  let zIdx : Fin (HNet m).a := ⟨m - 1, by dsimp [HNet]; omega⟩
  have hAll_sub0 : (HNet m).allMsgs ⊆ (HNet m).seenSet ⟨0, by dsimp [HNet]; omega⟩ := by
    intro x hx; simp only [Net.allMsgs, mem_image, mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    simp only [Net.seenSet, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨i, ?_, rfl⟩
    by_cases hi : i.val + 1 < m <;> simp [HNet, hi]
  have hAll_sub1 : (HNet m).allMsgs ⊆ (HNet m).seenSet ⟨1, by dsimp [HNet]; omega⟩ := by
    intro x hx; simp only [Net.allMsgs, mem_image, mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    simp only [Net.seenSet, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨i, ?_, rfl⟩
    by_cases hi : i.val + 1 < m <;> simp [HNet, hi]
  have hz_sub : ∀ j : Fin m, ({(HNet m).msgIdx zIdx} : Finset _) ⊆
      (HNet m).seenSet ⟨j.val + 2, by dsimp [HNet]; omega⟩ := by
    intro j x hx; rw [mem_singleton.1 hx]
    simp only [Net.seenSet, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨zIdx, ?_, rfl⟩
    have hnot : ¬ (zIdx.val + 1 < m) := by dsimp [zIdx]; omega
    simp [HNet, hnot]
  have hhub : h (HNet m).allEdges + h (HNet m).allMsgs ≤
      h ((HNet m).star ⟨0, by dsimp [HNet]; omega⟩) + h ((HNet m).star ⟨1, by dsimp [HNet]; omega⟩) :=
    hub_mi_ge hp (fn_of_localDec (HNet m) hp hdec _ hAll_sub0)
      (fn_of_localDec (HNet m) hp hdec _ hAll_sub1) (hnet_hubs_union_edges m hm)
  have hmids_U : univ.biUnion (fun j : Fin m => (HNet m).star ⟨j.val + 2, by dsimp [HNet]; omega⟩) =
      (HNet m).allEdges :=
    k2m_mids_biUnion_edges (HNet m) m rfl rfl fun e => by simp [HNet, k2mDst]
  have hmids := sum_ge_biUnion_add_common hp (by omega : 1 ≤ m) {(HNet m).msgIdx zIdx}
    (fun j : Fin m => (HNet m).star ⟨j.val + 2, by dsimp [HNet]; omega⟩)
    (fun j => fn_of_localDec (HNet m) hp hdec _ (hz_sub j))
  rw [hmids_U] at hmids
  have hallMsgs_le : h (HNet m).allMsgs ≤ h (HNet m).allEdges :=
    fn_le hp (fn_mono hp (fn_of_localDec (HNet m) hp hdec _ hAll_sub0)
      (by rw [← hnet_hubs_union_edges m hm]; exact subset_union_left))
  -- Lower bound h {zIdx} ≥ Lq - Lr
  have hz_ge : Lq - Lr ≤ h {(HNet m).msgIdx zIdx} := by
    let P : Finset (Fin ((HNet m).a + (HNet m).b)) :=
      (univ.erase zIdx).image (HNet m).msgIdx
    have hU : {(HNet m).msgIdx zIdx} ∪ P = (HNet m).allMsgs := by
      ext x; simp only [P, mem_union, mem_singleton, mem_image, mem_erase, mem_univ, and_true, true_and, Net.allMsgs]
      constructor
      · rintro (hx | ⟨i, _, hi⟩)
        · exact ⟨zIdx, hx.symm⟩
        · exact ⟨i, hi⟩
      · rintro ⟨i, rfl⟩; by_cases hi : i = zIdx
        · left; rw [hi]
        · right; exact ⟨i, hi, rfl⟩
    have hP_le : h P ≤ ((m - 1 : ℕ) : ℝ) * Lq := by
      have hsub : h P ≤ ∑ i ∈ univ.erase zIdx, h {(HNet m).msgIdx i} := by
        have : P = (univ.erase zIdx).biUnion fun i => {(HNet m).msgIdx i} := by
          ext x; simp only [P, mem_image, mem_biUnion, mem_singleton, eq_comm]
        rw [this]; exact pm_subadd_biUnion hp _ _
      calc h P ≤ ∑ _i ∈ univ.erase zIdx, Lq := hsub.trans (Finset.sum_le_sum fun i _ => hM i)
        _ = ((m - 1 : ℕ) : ℝ) * Lq := by
            rw [Finset.sum_const, card_erase_of_mem (mem_univ zIdx), card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsub := pm_subadd hp {(HNet m).msgIdx zIdx} P
    rw [hU] at hsub
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hm1] at hP_le
    linarith
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hm1] at hmids
  have hz_mul : ((m : ℝ) - 1) * (Lq - Lr) ≤ ((m : ℝ) - 1) * h {(HNet m).msgIdx zIdx} :=
    mul_le_mul_of_nonneg_left hz_ge (by have : (3 : ℝ) ≤ m := (by exact_mod_cast hm); linarith)
  linarith

/-- Profile-level Bethe converse for `Tri` (Proposition 6):
`2 * Lq - 2 * Lr ≤ ∑ e, h {Tri.edgeIdx e}` (in particular for `r = 1`, `2 * log₂ q ≤ ∑ e, H(t_e)`). -/
theorem bethe_profile_tri {h : Finset (Fin (Tri.a + Tri.b)) → ℝ} (Lq Lr : ℝ)
    (hp : IsPolymatroid (Tri.a + Tri.b) h)
    (hJ : Lq - Lr ≤ h Tri.allMsgs)
    (hdec : ∀ v, h (Tri.seenSet v ∪ Tri.star v) ≤ h (Tri.star v))
    (hB : Tri.Bethe h) :
    2 * Lq - 2 * Lr ≤ ∑ e : Fin Tri.b, h {Tri.edgeIdx e} := by
  have hz0 : Fn h Tri.allMsgs (Tri.star 0) := fn_of_localDec Tri hp hdec 0 (by decide)
  have hz1 : Fn h Tri.allMsgs (Tri.star 1) := fn_of_localDec Tri hp hdec 1 (by decide)
  have hz2 : Fn h Tri.allMsgs (Tri.star 2) := fn_of_localDec Tri hp hdec 2 (by decide)
  have h01 : h Tri.allEdges + h Tri.allMsgs ≤ h (Tri.star 0) + h (Tri.star 1) :=
    hub_mi_ge hp hz0 hz1 (by decide)
  have h12 : h Tri.allEdges + h Tri.allMsgs ≤ h (Tri.star 1) + h (Tri.star 2) :=
    hub_mi_ge hp hz1 hz2 (by decide)
  have h20 : h Tri.allEdges + h Tri.allMsgs ≤ h (Tri.star 2) + h (Tri.star 0) :=
    hub_mi_ge hp hz2 hz0 (by decide)
  have hzT : h Tri.allMsgs ≤ h Tri.allEdges :=
    fn_le hp (fn_mono hp hz0 (by decide))
  unfold Net.Bethe at hB
  rw [Fin.sum_univ_three] at hB
  linarith

end ProfileBethe

/-! ### Part 2: Entropic profile of a deterministic causal zero-error network code -/

section CausalProfile

/-- Joint encoding `(μ, edgeView)` of a `CausalCode` into `Fin (N.a + N.b) → Fin M`. -/
private noncomputable def causalM {N : Net} (C : CausalCode N) : ℕ :=
  (Finset.univ.sup C.msgCard) ⊔ (Finset.univ.sup fun e : Fin N.b => Fintype.card (∀ k : {k : Fin C.K // C.edge k = e}, Fin (C.stepCard k.1))) + 1

private noncomputable def causalEnc {N : Net} (C : CausalCode N)
    (μ : ∀ i : Fin N.a, Fin (C.msgCard i)) : Fin (N.a + N.b) → Fin (causalM C) :=
  Fin.addCases
    (fun i => ⟨(μ i).val, by
      have h1 : (μ i).val < C.msgCard i := (μ i).isLt
      have h2 : C.msgCard i ≤ Finset.univ.sup C.msgCard := Finset.le_sup (f := C.msgCard) (mem_univ i)
      dsimp [causalM]; omega⟩)
    (fun e =>
      let eqv := Fintype.equivFin (∀ k : {k : Fin C.K // C.edge k = e}, Fin (C.stepCard k.1))
      ⟨(eqv (C.edgeView μ e)).val, by
        have h1 : (eqv (C.edgeView μ e)).val < Fintype.card _ := (eqv (C.edgeView μ e)).isLt
        have h2 : Fintype.card _ ≤ Finset.univ.sup (fun e' : Fin N.b => Fintype.card (∀ k : {k : Fin C.K // C.edge k = e'}, Fin (C.stepCard k.1))) :=
          Finset.le_sup (f := fun e' : Fin N.b => Fintype.card (∀ k : {k : Fin C.K // C.edge k = e'}, Fin (C.stepCard k.1))) (mem_univ e)
        dsimp [causalM]; omega⟩)

/-- The entropic set function `h : Finset (Fin (N.a + N.b)) → ℝ` of a deterministic causal
zero-error network code `C`. -/
noncomputable def _root_.InfoTheory.PaperProofs.HeraldedNetworkCoding.BetheCausal.CausalCode.profile
    {N : Net} (C : CausalCode N) : Finset (Fin (N.a + N.b)) → ℝ :=
  subsetEntropyVec ((prodProbDist C.msgDist).map (causalEnc C))

/-- Support-restricted kernel-equality helper: two functions out of a `ProbDist` with identical
fibers on `{a | 0 < P.pmf a}` have equal entropy. -/
private lemma ent_eq_of_ker_supp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (P : ProbDist α) (f : α → β) (g : α → γ)
    (hker : ∀ a₁ a₂, 0 < P.pmf a₁ → 0 < P.pmf a₂ → (f a₁ = f a₂ ↔ g a₁ = g a₂)) :
    shannonEntropy (P.map f) = shannonEntropy (P.map g) := by
  classical
  let supp := univ.filter fun a => 0 < P.pmf a
  let imgF := supp.image f
  let imgG := supp.image g
  have hbij : ∃ e : {b // b ∈ imgF} ≃ {c // c ∈ imgG},
      ∀ a (ha : a ∈ supp), (e ⟨f a, mem_image_of_mem f ha⟩).1 = g a := by
    have hto : ∀ x : {b // b ∈ imgF}, ∃ a ∈ supp, f a = x.1 := fun x =>
      let ⟨a, ha, hfa⟩ := mem_image.1 x.2; ⟨a, ha, hfa⟩
    have hinv : ∀ y : {c // c ∈ imgG}, ∃ a ∈ supp, g a = y.1 := fun y =>
      let ⟨a, ha, hga⟩ := mem_image.1 y.2; ⟨a, ha, hga⟩
    refine ⟨{
      toFun := fun x => ⟨g (Classical.choose (hto x)), mem_image_of_mem g (Classical.choose_spec (hto x)).1⟩
      invFun := fun y => ⟨f (Classical.choose (hinv y)), mem_image_of_mem f (Classical.choose_spec (hinv y)).1⟩
      left_inv := fun x => Subtype.ext <| by
        obtain ⟨ha1, h1⟩ := Classical.choose_spec (hto x)
        obtain ⟨ha2, h2⟩ := Classical.choose_spec (hinv ⟨g (Classical.choose (hto x)), mem_image_of_mem g ha1⟩)
        exact ((hker _ _ (mem_filter.1 ha2).2 (mem_filter.1 ha1).2).2 h2).trans h1
      right_inv := fun y => Subtype.ext <| by
        obtain ⟨ha1, h1⟩ := Classical.choose_spec (hinv y)
        obtain ⟨ha2, h2⟩ := Classical.choose_spec (hto ⟨f (Classical.choose (hinv y)), mem_image_of_mem f ha1⟩)
        exact ((hker _ _ (mem_filter.1 ha2).2 (mem_filter.1 ha1).2).1 h2).trans h1 }, fun a ha => by
      obtain ⟨ha1, h1⟩ := Classical.choose_spec (hto ⟨f a, mem_image_of_mem f ha⟩)
      exact (hker _ _ (mem_filter.1 ha1).2 (mem_filter.1 ha).2).1 h1⟩
  obtain ⟨e, he⟩ := hbij
  unfold shannonEntropy
  rw [← Finset.sum_subset (subset_univ imgF), ← Finset.sum_subset (subset_univ imgG)]
  · refine Finset.sum_bij (fun b hb => (e ⟨b, hb⟩).1) ?_ ?_ ?_ ?_
    · intro b hb; exact (e ⟨b, hb⟩).2
    · intro b₁ hb₁ b₂ hb₂ h
      exact congrArg Subtype.val (e.injective (Subtype.ext h))
    · intro c hc
      refine ⟨(e.symm ⟨c, hc⟩).1, (e.symm ⟨c, hc⟩).2, ?_⟩
      simpa using congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
    · intro b hb
      congr 1
      rw [map_pmf, map_pmf]
      obtain ⟨a₀, ha₀, rfl⟩ := mem_image.1 hb
      rw [he a₀ ha₀]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hpos : 0 < P.pmf a
      · by_cases hf : f a = f a₀
        · rw [if_pos hf, if_pos ((hker a a₀ hpos (mem_filter.1 ha₀).2).1 hf)]
        · rw [if_neg hf, if_neg (fun hg => hf ((hker a a₀ hpos (mem_filter.1 ha₀).2).2 hg))]
      · have h0 : P.pmf a = 0 := le_antisymm (not_lt.1 hpos) (P.nonneg a)
        simp [h0]
  · intro c _ hc
    have h0 : (P.map g).pmf c = 0 := by
      rw [map_pmf]; refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hpos : 0 < P.pmf a
      · rw [if_neg]; intro h; exact hc (h ▸ mem_image_of_mem g (mem_filter.2 ⟨mem_univ a, hpos⟩))
      · have : P.pmf a = 0 := le_antisymm (not_lt.1 hpos) (P.nonneg a)
        simp [this]
    rw [h0]; simp [negPLogP]
  · intro b _ hb
    have h0 : (P.map f).pmf b = 0 := by
      rw [map_pmf]; refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hpos : 0 < P.pmf a
      · rw [if_neg]; intro h; exact hb (h ▸ mem_image_of_mem f (mem_filter.2 ⟨mem_univ a, hpos⟩))
      · have : P.pmf a = 0 := le_antisymm (not_lt.1 hpos) (P.nonneg a)
        simp [this]
    rw [h0]; simp [negPLogP]

private lemma ent_eq_of_ker' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (P : ProbDist α) (f : α → β) (g : α → γ)
    (hker : ∀ a₁ a₂, f a₁ = f a₂ ↔ g a₁ = g a₂) :
    shannonEntropy (P.map f) = shannonEntropy (P.map g) :=
  ent_eq_of_ker_supp P f g fun a₁ a₂ _ _ => hker a₁ a₂

private lemma map_comp_eq' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (P : ProbDist α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (g ∘ f) := by
  cases P with | mk pmf hnn hsum =>
  have hpmf : ∀ c : γ, ((ProbDist.mk pmf hnn hsum).map f |>.map g).pmf c =
      ((ProbDist.mk pmf hnn hsum).map (g ∘ f)).pmf c := fun c => by
    rw [map_pmf, map_pmf]
    trans (∑ b : β, ∑ a : α, if g b = c ∧ f a = b then pmf a else 0)
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_pmf]
      by_cases hgb : g b = c
      · simp only [hgb, ↓reduceIte, true_and]
      · simp only [hgb, ↓reduceIte, false_and, Finset.sum_const_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · simp [Function.comp]
    · intro b _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (mem_univ _) h
  exact probDist_ext hpmf

lemma causal_profile_isPolymatroid {N : Net} (C : CausalCode N) :
    IsPolymatroid (N.a + N.b) C.profile :=
  entropic_isPolymatroid ⟨causalM C, (prodProbDist C.msgDist).map (causalEnc C), fun _ => rfl⟩

lemma causal_profile_msg {N : Net} (C : CausalCode N) (i : Fin N.a) :
    C.profile {N.msgIdx i} = shannonEntropy (C.msgDist i) := by
  unfold CausalCode.profile subsetEntropyVec
  rw [map_comp_eq']
  have hker : ∀ μ₁ μ₂,
      ((fun x (j : ({N.msgIdx i} : Finset _)) => x j.1) ∘ causalEnc C) μ₁ =
      ((fun x (j : ({N.msgIdx i} : Finset _)) => x j.1) ∘ causalEnc C) μ₂ ↔ μ₁ i = μ₂ i := by
    intro μ₁ μ₂; constructor
    · intro h
      have hv := congrArg (fun f => (f ⟨N.msgIdx i, mem_singleton_self _⟩).val) h
      exact Fin.ext (by simpa [Function.comp, causalEnc, Net.msgIdx, Fin.addCases_left] using hv)
    · intro h; funext ⟨j, hj⟩; rcases mem_singleton.1 hj with rfl
      exact Fin.ext (by simp [Function.comp, causalEnc, Net.msgIdx, Fin.addCases_left, h])
  rw [ent_eq_of_ker' _ _ (fun μ => μ i) hker]
  -- Marginal of prodProbDist on coordinate i is C.msgDist i
  have hmarg : (prodProbDist C.msgDist).map (fun μ => μ i) = C.msgDist i := by
    have hpmf : ∀ x : Fin (C.msgCard i), ((prodProbDist C.msgDist).map (fun μ => μ i)).pmf x = (C.msgDist i).pmf x := by
      intro x; rw [map_pmf]
      classical
      let e : (∀ j : Fin N.a, Fin (C.msgCard j)) ≃ Fin (C.msgCard i) × (∀ j : {j : Fin N.a // j ≠ i}, Fin (C.msgCard j.1)) :=
        { toFun := fun μ => (μ i, fun j => μ j.1)
          invFun := fun p j => if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
          left_inv := fun μ => funext fun j => by by_cases h : j = i <;> subst_vars <;> simp [*]
          right_inv := fun p => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
      rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have h1 : ∀ y : Fin (C.msgCard i),
          (∑ r : (∀ j : {j : Fin N.a // j ≠ i}, Fin (C.msgCard j.1)),
            if (e.symm (y, r)) i = x then (prodProbDist C.msgDist).pmf (e.symm (y, r)) else 0) =
          if y = x then (C.msgDist i).pmf x else 0 := fun y => by
        by_cases h : y = x
        · subst h
          have hterm : ∀ r, (if (e.symm (y, r)) i = y then (prodProbDist C.msgDist).pmf (e.symm (y, r)) else 0) =
              (C.msgDist i).pmf y * ∏ j : {j : Fin N.a // j ≠ i}, (C.msgDist j.1).pmf (r j) := fun r => by
            rw [if_pos (by simp [e])]
            dsimp [prodProbDist]
            rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
            congr 1
            · simp [e]
            · refine Finset.prod_bij (fun j _ => ⟨j, (mem_erase.1 ‹_›).1⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro j₁ _ j₂ _ heq; exact congrArg Subtype.val heq
              · intro ⟨j, hj⟩ _; exact ⟨j, mem_erase.2 ⟨hj, mem_univ _⟩, rfl⟩
              · intro j hj; simp [e, (mem_erase.1 hj).1]
          rw [if_pos rfl]
          simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum]
          rw [Finset.prod_eq_one (fun j _ => (C.msgDist j.1).sum_one), mul_one]
        · rw [if_neg h]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [if_neg (by simpa [e] using h)]
      trans (∑ y : Fin (C.msgCard i), if y = x then (C.msgDist i).pmf x else 0)
      · exact Finset.sum_congr rfl fun y _ => by convert h1 y
      rw [Finset.sum_eq_single x]
      · rw [if_pos rfl]
      · intro y _ hy; rw [if_neg hy]
      · intro h; exact absurd (mem_univ x) h
    cases h : (prodProbDist C.msgDist).map (fun μ => μ i) with
    | mk pmf₁ hnn₁ hsum₁ =>
      cases h' : C.msgDist i with
      | mk pmf₂ hnn₂ hsum₂ =>
        congr; funext x; have := hpmf x; rw [h, h'] at this; exact this
  rw [hmarg]

lemma causal_profile_allMsgs {N : Net} (C : CausalCode N) :
    C.profile N.allMsgs = shannonEntropy (prodProbDist C.msgDist) := by
  unfold CausalCode.profile subsetEntropyVec
  rw [map_comp_eq']
  have hker : ∀ μ₁ μ₂,
      ((fun x (j : N.allMsgs) => x j.1) ∘ causalEnc C) μ₁ =
      ((fun x (j : N.allMsgs) => x j.1) ∘ causalEnc C) μ₂ ↔ μ₁ = μ₂ := by
    intro μ₁ μ₂; constructor
    · intro h; funext i
      have hv := congrArg (fun f => (f ⟨N.msgIdx i, mem_image_of_mem _ (mem_univ i)⟩).val) h
      exact Fin.ext (by simpa [Function.comp, causalEnc, Net.msgIdx, Fin.addCases_left] using hv)
    · intro h; rw [h]
  rw [ent_eq_of_ker' _ _ id hker]
  have hid : (prodProbDist C.msgDist).map id = prodProbDist C.msgDist := by
    cases h : prodProbDist C.msgDist with
    | mk pmf hnn hsum =>
      have hpmf : ∀ μ, ((ProbDist.mk pmf hnn hsum).map id).pmf μ = pmf μ := fun μ => by
        rw [map_pmf]; simp [Finset.sum_ite_eq']
      cases h' : (ProbDist.mk pmf hnn hsum).map id with
      | mk pmf' _ _ => congr; funext μ; have := hpmf μ; rw [h'] at this; exact this
  rw [hid]

lemma causal_profile_edge {N : Net} (C : CausalCode N) (e : Fin N.b) :
    C.profile {N.edgeIdx e} = shannonEntropy ((prodProbDist C.msgDist).map fun μ => C.edgeView μ e) := by
  unfold CausalCode.profile subsetEntropyVec
  rw [map_comp_eq']
  refine ent_eq_of_ker' _ _ _ fun μ₁ μ₂ => ?_
  constructor
  · intro h
    have hv := congrArg (fun f => (f ⟨N.edgeIdx e, mem_singleton_self _⟩).val) h
    have heqv := Fin.ext (by simpa [Function.comp, causalEnc, Net.edgeIdx, Fin.addCases_right] using hv)
    exact (Fintype.equivFin _).injective heqv
  · intro h; funext ⟨j, hj⟩; rcases mem_singleton.1 hj with rfl
    exact Fin.ext (by simp [Function.comp, causalEnc, Net.edgeIdx, Fin.addCases_right, h])

lemma causal_profile_star {N : Net} (C : CausalCode N) (v : Fin N.nv) :
    C.profile (N.star v) = shannonEntropy ((prodProbDist C.msgDist).map fun μ => C.vertView μ v) := by
  unfold CausalCode.profile subsetEntropyVec
  rw [map_comp_eq']
  refine ent_eq_of_ker' _ _ _ fun μ₁ μ₂ => ?_
  constructor
  · intro h; funext ⟨k, hk⟩
    have hmem : N.edgeIdx (C.edge k) ∈ N.star v :=
      mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hk⟩)
    have hv := congrArg (fun f => (f ⟨N.edgeIdx (C.edge k), hmem⟩).val) h
    have heqv := Fin.ext (by simpa [Function.comp, causalEnc, Net.edgeIdx, Fin.addCases_right] using hv)
    have hedge : C.edgeView μ₁ (C.edge k) = C.edgeView μ₂ (C.edge k) := (Fintype.equivFin _).injective heqv
    exact congrFun hedge ⟨k, rfl⟩
  · intro h; funext ⟨j, hj⟩
    simp only [Net.star, mem_image, mem_filter, mem_univ, true_and] at hj
    obtain ⟨e, he, rfl⟩ := hj
    have hedge : C.edgeView μ₁ e = C.edgeView μ₂ e := funext fun ⟨k, hke⟩ =>
      congrFun h ⟨k, hke.symm ▸ he⟩
    exact Fin.ext (by simp [Function.comp, causalEnc, Net.edgeIdx, Fin.addCases_right, hedge])

lemma causal_profile_allEdges {N : Net} (C : CausalCode N) :
    C.profile N.allEdges = shannonEntropy ((prodProbDist C.msgDist).map C.run) := by
  unfold CausalCode.profile subsetEntropyVec
  rw [map_comp_eq']
  refine ent_eq_of_ker' _ _ _ fun μ₁ μ₂ => ?_
  constructor
  · intro h; funext k
    have hmem : N.edgeIdx (C.edge k) ∈ N.allEdges := mem_image_of_mem _ (mem_univ _)
    have hv := congrArg (fun f => (f ⟨N.edgeIdx (C.edge k), hmem⟩).val) h
    have heqv := Fin.ext (by simpa [Function.comp, causalEnc, Net.edgeIdx, Fin.addCases_right] using hv)
    have hedge : C.edgeView μ₁ (C.edge k) = C.edgeView μ₂ (C.edge k) := (Fintype.equivFin _).injective heqv
    exact congrFun hedge ⟨k, rfl⟩
  · intro h; funext ⟨j, hj⟩
    simp only [Net.allEdges, mem_image, mem_univ, true_and] at hj
    obtain ⟨e, rfl⟩ := hj
    have hedge : C.edgeView μ₁ e = C.edgeView μ₂ e := funext fun ⟨k, _⟩ => congrFun h k
    exact Fin.ext (by simp [Function.comp, causalEnc, Net.edgeIdx, Fin.addCases_right, hedge])

lemma causal_profile_localDec {N : Net} (C : CausalCode N) (v : Fin N.nv) :
    C.profile (N.seenSet v ∪ N.star v) ≤ C.profile (N.star v) := by
  rw [causal_profile_star]
  unfold CausalCode.profile subsetEntropyVec
  rw [map_comp_eq']
  refine le_of_eq (ent_eq_of_ker_supp _ _ _ fun μ₁ μ₂ hμ₁ hμ₂ => ?_)
  have hsupp : ∀ μ, 0 < (prodProbDist C.msgDist).pmf μ → ∀ j, 0 < (C.msgDist j).pmf (μ j) := by
    intro μ hμ j
    by_contra hle; push Not at hle
    have h0 : (C.msgDist j).pmf (μ j) = 0 := le_antisymm hle ((C.msgDist j).nonneg _)
    have hp0 : (prodProbDist C.msgDist).pmf μ = 0 :=
      Finset.prod_eq_zero (mem_univ j) h0
    linarith
  constructor
  · intro h; funext ⟨k, hk⟩
    have hmem : N.edgeIdx (C.edge k) ∈ N.seenSet v ∪ N.star v :=
      mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hk⟩))
    have hv := congrArg (fun f => (f ⟨N.edgeIdx (C.edge k), hmem⟩).val) h
    have heqv := Fin.ext (by simpa [Function.comp, causalEnc, Net.edgeIdx, Fin.addCases_right] using hv)
    have hedge : C.edgeView μ₁ (C.edge k) = C.edgeView μ₂ (C.edge k) := (Fintype.equivFin _).injective heqv
    exact congrFun hedge ⟨k, rfl⟩
  · intro h; funext ⟨j, hj⟩
    rcases mem_union.1 hj with hseen | hstar
    · simp only [Net.seenSet, mem_image, mem_filter, mem_univ, true_and] at hseen
      obtain ⟨i, hi, rfl⟩ := hseen
      have hmi : μ₁ i = μ₂ i :=
        causal_local_dec C v ⟨i, hi⟩ μ₁ μ₂ (hsupp μ₁ hμ₁) (hsupp μ₂ hμ₂) h
      exact Fin.ext (by simp [Function.comp, causalEnc, Net.msgIdx, Fin.addCases_left, hmi])
    · simp only [Net.star, mem_image, mem_filter, mem_univ, true_and] at hstar
      obtain ⟨e, he, rfl⟩ := hstar
      have hedge : C.edgeView μ₁ e = C.edgeView μ₂ e := funext fun ⟨k, hke⟩ =>
        congrFun h ⟨k, hke.symm ▸ he⟩
      exact Fin.ext (by simp [Function.comp, causalEnc, Net.edgeIdx, Fin.addCases_right, hedge])

lemma causal_profile_bethe {N : Net} (hloopless : ∀ e : Fin N.b, N.src e ≠ N.dst e)
    (C : CausalCode N) : N.Bethe C.profile := by
  unfold Net.Bethe
  simp_rw [causal_profile_star, causal_profile_allEdges, causal_profile_edge]
  exact causal_bethe hloopless C

/-- A uniform distribution on `Fin q` (for `q > 0`). -/
noncomputable def uniformDist {q : ℕ} (hq : 0 < q) : ProbDist (Fin q) where
  pmf _ := 1 / (q : ℝ)
  nonneg _ := by positivity
  sum_one := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    field_simp [hq0]

lemma ent_uniformDist {q : ℕ} (hq : 0 < q) :
    shannonEntropy (uniformDist hq) = log2 (q : ℝ) := by
  unfold shannonEntropy uniformDist negPLogP log2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [if_neg (not_le.2 (by positivity))]
  rw [Real.log_div one_ne_zero hq0, Real.log_one, zero_sub]
  field_simp [hq0]

/-- Uniform-message `CausalCode` with wire alphabet bound `D` per edge:
each message `i` is uniform on `Fin q`, and the total transcript alphabet on each edge `e`
has cardinality `≤ D`. -/
def _root_.InfoTheory.PaperProofs.HeraldedNetworkCoding.BetheCausal.CausalCode.IsUniformWithWireCap
    {N : Net} (C : CausalCode N) (q D : ℕ) (hq : 0 < q) : Prop :=
  (∀ i : Fin N.a, C.msgCard i = q) ∧
  (∀ i : Fin N.a, shannonEntropy (C.msgDist i) = log2 (q : ℝ)) ∧
  (∀ e : Fin N.b, Fintype.card (∀ k : {k : Fin C.K // C.edge k = e}, Fin (C.stepCard k.1)) ≤ D)

lemma causal_profile_edge_le_log2 {N : Net} (C : CausalCode N) {D : ℕ} (e : Fin N.b)
    (hcap : Fintype.card (∀ k : {k : Fin C.K // C.edge k = e}, Fin (C.stepCard k.1)) ≤ D)
    (hD : 0 < D) :
    C.profile {N.edgeIdx e} ≤ log2 (D : ℝ) := by
  rw [causal_profile_edge]
  haveI hne : Nonempty (∀ k : {k : Fin C.K // C.edge k = e}, Fin (C.stepCard k.1)) := by
    have hsum := (prodProbDist C.msgDist).sum_one
    have hne_dom : Nonempty (∀ i : Fin N.a, Fin (C.msgCard i)) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have : (∑ μ : (∀ i : Fin N.a, Fin (C.msgCard i)), (prodProbDist C.msgDist).pmf μ) = 0 :=
        Finset.sum_eq_zero fun μ _ => isEmptyElim μ
      linarith
    obtain ⟨μ⟩ := hne_dom
    exact ⟨C.edgeView μ e⟩
  have h1 := shannonEntropy_le_log2_card ((prodProbDist C.msgDist).map fun μ => C.edgeView μ e)
  have h2 : log2 (Fintype.card (∀ k : {k : Fin C.K // C.edge k = e}, Fin (C.stepCard k.1)) : ℝ) ≤ log2 (D : ℝ) := by
    unfold log2
    have hpos : (0 : ℝ) < Fintype.card (∀ k : {k : Fin C.K // C.edge k = e}, Fin (C.stepCard k.1)) :=
      Nat.cast_pos.2 Fintype.card_pos
    exact div_le_div_of_nonneg_right (Real.log_le_log hpos (by exact_mod_cast hcap)) (Real.log_pos one_lt_two).le
  exact h1.trans h2

lemma causal_profile_allMsgs_uniform {N : Net} (C : CausalCode N) {q : ℕ}
    (hunif : ∀ i : Fin N.a, shannonEntropy (C.msgDist i) = log2 (q : ℝ)) :
    C.profile N.allMsgs = (N.a : ℝ) * log2 (q : ℝ) := by
  rw [causal_profile_allMsgs]
  -- Reuse ent_prodProbDist logic: induction on N.a via causal_profile_msg + subadditivity? No, we need ≥!
  -- Actually shannonEntropy (prodProbDist C.msgDist) = ∑ i, shannonEntropy (C.msgDist i)!
  have hent : shannonEntropy (prodProbDist C.msgDist) = ∑ i : Fin N.a, shannonEntropy (C.msgDist i) := by
    -- Direct proof via Finset.prod_sum / log_prod
    have hsum_all : ∀ (a : ℕ) (card : Fin a → ℕ) (dist : ∀ i : Fin a, ProbDist (Fin (card i))),
        shannonEntropy (prodProbDist dist) = ∑ i : Fin a, shannonEntropy (dist i) := by
      intro a; induction a with
      | zero =>
        intro card dist
        have h1 : (prodProbDist dist).pmf (fun i => Fin.elim0 i) = 1 := by
          dsimp [prodProbDist]; exact Finset.prod_empty
        unfold shannonEntropy
        rw [Fin.sum_univ_zero, Finset.sum_eq_single (fun i => Fin.elim0 i)]
        · rw [h1]; unfold negPLogP log2; norm_num
        · intro μ _ hne; exact absurd (funext fun i => Fin.elim0 i) hne
        · intro h; exact absurd (mem_univ _) h
      | succ n ih =>
        intro card dist
        let e : ((i : Fin (n + 1)) → Fin (card i)) ≃ Fin (card 0) × ((i : Fin n) → Fin (card i.succ)) :=
          { toFun := fun μ => (μ 0, fun i => μ i.succ)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun μ => funext fun i => Fin.cases rfl (fun _ => rfl) i
            right_inv := fun p => Prod.ext rfl rfl }
        let P0 := dist 0
        let Prest := prodProbDist (fun i : Fin n => dist i.succ)
        have hpmf : ∀ μ, (prodProbDist dist).pmf μ = P0.pmf (e μ).1 * Prest.pmf (e μ).2 := fun μ => by
          simp [prodProbDist, P0, Prest, e, Fin.prod_univ_succ]
        have hsplit : shannonEntropy (prodProbDist dist) = shannonEntropy P0 + shannonEntropy Prest := by
          unfold shannonEntropy
          rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
          have hterm : ∀ x y, negPLogP ((prodProbDist dist).pmf (e.symm (x, y))) =
              P0.pmf x * negPLogP (Prest.pmf y) + Prest.pmf y * negPLogP (P0.pmf x) := fun x y => by
            rw [hpmf, e.apply_symm_apply]
            have hp : 0 ≤ P0.pmf x := P0.nonneg x
            have hq : 0 ≤ Prest.pmf y := Prest.nonneg y
            unfold negPLogP log2
            by_cases hx : P0.pmf x = 0
            · simp [hx]
            · by_cases hy : Prest.pmf y = 0
              · simp [hy]
              · have hxy : P0.pmf x * Prest.pmf y ≠ 0 := mul_ne_zero hx hy
                have hgt1 : 0 < P0.pmf x := lt_of_le_of_ne hp (Ne.symm hx)
                have hgt2 : 0 < Prest.pmf y := lt_of_le_of_ne hq (Ne.symm hy)
                rw [if_neg (not_le.2 (mul_pos hgt1 hgt2)), if_neg (not_le.2 hgt1), if_neg (not_le.2 hgt2),
                    Real.log_mul hx hy]
                ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, P0.sum_one, Prest.sum_one, one_mul]
          rw [add_comm]
        rw [hsplit, ih, Fin.sum_univ_succ]
    exact hsum_all N.a C.msgCard C.msgDist
  rw [hent]
  simp_rw [hunif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end CausalProfile

/-! ### Part 3: Theorem 2 (`thm:coset`) and Proposition 6 (`prop:trianglecoset`) -/

section Theorem2AndProp6

/-- Helper: looplessness of `K23`, `QNet m`, `HNet m`, `Tri`. -/
lemma k23_loopless : ∀ e : Fin K23.b, K23.src e ≠ K23.dst e := by decide
lemma tri_loopless : ∀ e : Fin Tri.b, Tri.src e ≠ Tri.dst e := by decide

lemma qnet_loopless (m : ℕ) (hm : 3 ≤ m) : ∀ e : Fin (QNet m).b, (QNet m).src e ≠ (QNet m).dst e := by
  intro e h
  have hv := congrArg Fin.val h
  dsimp [QNet, k2mSrc, k2mDst] at hv
  split_ifs at hv <;> simp at hv

lemma hnet_loopless (m : ℕ) (hm : 3 ≤ m) : ∀ e : Fin (HNet m).b, (HNet m).src e ≠ (HNet m).dst e := by
  intro e h
  have hv := congrArg Fin.val h
  dsimp [HNet, k2mSrc, k2mDst] at hv
  split_ifs at hv <;> simp at hv

lemma k23_cov : ∀ i : Fin K23.a, (K23.sees i).Nonempty := by
  intro i; fin_cases i
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩

lemma qnet_cov (m : ℕ) (hm : 3 ≤ m) : ∀ i : Fin (QNet m).a, ((QNet m).sees i).Nonempty := by
  intro i; by_cases hi : i.val + 2 < m
  · exact ⟨⟨0, by dsimp [QNet]; omega⟩, by simp [QNet, hi]⟩
  · exact ⟨⟨2, by dsimp [QNet]; omega⟩, by simp [QNet, hi]⟩

lemma hnet_cov (m : ℕ) (hm : 3 ≤ m) : ∀ i : Fin (HNet m).a, ((HNet m).sees i).Nonempty := by
  intro i; by_cases hi : i.val + 1 < m
  · exact ⟨⟨0, by dsimp [HNet]; omega⟩, by simp [HNet, hi]⟩
  · exact ⟨⟨0, by dsimp [HNet]; omega⟩, by simp [HNet, hi]⟩

lemma tri_cov : ∀ i : Fin Tri.a, (Tri.sees i).Nonempty := by
  intro i; fin_cases i; exact ⟨0, by decide⟩

private lemma localDec_of_profileProps {N : Net} {q D r : ℕ} {h : Finset (Fin (N.a + N.b)) → ℝ}
    (hP : N.ProfileProps q D r h) (hloop : ∀ e, N.src e ≠ N.dst e)
    (h2 : ∀ i : Fin N.a, ∀ v ∈ N.sees i, ∃ w, w ≠ v ∧ w ∈ N.sees i)
    (hcov : ∀ i : Fin N.a, (N.sees i).Nonempty)
    (v : Fin N.nv) : h (N.seenSet v ∪ N.star v) ≤ h (N.star v) :=
  KTwoM.Gen.fn_of_markov hP hcov hloop v (univ.filter fun i => v ∈ N.sees i)
    (fun i hi => ⟨(mem_filter.1 hi).2, h2 i v (mem_filter.1 hi).2⟩)

private lemma k23_two_seen : ∀ i : Fin K23.a, ∀ v ∈ K23.sees i, ∃ w, w ≠ v ∧ w ∈ K23.sees i := by
  intro i v hv; fin_cases i <;> fin_cases v <;> simp_all [K23]
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨3, by decide⟩

private lemma qnet_two_seen (m : ℕ) (hm : 3 ≤ m) :
    ∀ i : Fin (QNet m).a, ∀ v ∈ (QNet m).sees i, ∃ w, w ≠ v ∧ w ∈ (QNet m).sees i := by
  intro i v _
  by_cases hi : i.val + 2 < m
  · by_cases hv0 : v.val = 0
    · exact ⟨⟨1, by dsimp [QNet]; omega⟩, fun h => by have := congrArg Fin.val h; change 1 = v.val at this; omega, by simp [QNet, hi]⟩
    · exact ⟨⟨0, by dsimp [QNet]; omega⟩, fun h => hv0 (congrArg Fin.val h).symm, by simp [QNet, hi]⟩
  · by_cases hv2 : v.val = 2
    · exact ⟨⟨3, by dsimp [QNet]; omega⟩, fun h => by have := congrArg Fin.val h; change 3 = v.val at this; omega, by simp [QNet, hi]⟩
    · exact ⟨⟨2, by dsimp [QNet]; omega⟩, fun h => hv2 (congrArg Fin.val h).symm, by simp [QNet, hi]⟩

private lemma hnet_two_seen (m : ℕ) (hm : 3 ≤ m) :
    ∀ i : Fin (HNet m).a, ∀ v ∈ (HNet m).sees i, ∃ w, w ≠ v ∧ w ∈ (HNet m).sees i := by
  intro i v _
  by_cases hi : i.val + 1 < m
  · by_cases hv0 : v.val = 0
    · exact ⟨⟨1, by dsimp [HNet]; omega⟩, fun h => by have := congrArg Fin.val h; change 1 = v.val at this; omega, by simp [HNet, hi]⟩
    · exact ⟨⟨0, by dsimp [HNet]; omega⟩, fun h => hv0 (congrArg Fin.val h).symm, by simp [HNet, hi]⟩
  · by_cases hv0 : v.val = 0
    · exact ⟨⟨1, by dsimp [HNet]; omega⟩, fun h => by have := congrArg Fin.val h; change 1 = v.val at this; omega, by simp [HNet, hi]⟩
    · exact ⟨⟨0, by dsimp [HNet]; omega⟩, fun h => hv0 (congrArg Fin.val h).symm, by simp [HNet, hi]⟩

private lemma tri_two_seen : ∀ i : Fin Tri.a, ∀ v ∈ Tri.sees i, ∃ w, w ≠ v ∧ w ∈ Tri.sees i := by
  intro i v _; fin_cases i; fin_cases v
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

/-- **Theorem 2 (Coset part, `K_{2,3}`):** Every coset restriction on `K_{2,3}` satisfies
`8 log₂ q ≤ ∑ e, H(t_e) ≤ 6 log₂ D`. -/
theorem coset_k23 {q D : ℕ} (hq : 0 < q) (H : K23.Heralded q D 1) (hC : K23.CosetHeralded H) :
    8 * log2 (q : ℝ) ≤ ∑ e : Fin K23.b, K23.profile H hq {K23.edgeIdx e} ∧
    ∑ e : Fin K23.b, K23.profile H hq {K23.edgeIdx e} ≤ 6 * log2 (D : ℝ) := by
  have hp := Gibbs.gibbs_profileProps H hq k23_cov
  have hB := coset_bethe H hq k23_cov k23_loopless hC
  have h1 := bethe_profile_k23 (log2 q) (log2 1) hp.poly hp.msgCap
    (by simpa [K23] using hp.msgJoint)
    (localDec_of_profileProps hp k23_loopless k23_two_seen k23_cov) hB
  simp only [Nat.cast_one, log2, Real.log_one, zero_div, mul_zero, sub_zero] at h1
  refine ⟨h1, ?_⟩
  calc ∑ e : Fin K23.b, K23.profile H hq {K23.edgeIdx e}
      ≤ ∑ _e : Fin K23.b, log2 (D : ℝ) := Finset.sum_le_sum fun e _ => hp.edgeCap e
    _ = 6 * log2 (D : ℝ) := by simp [K23]

/-- **Theorem 2 (Coset part, `Q_m`):** Every coset restriction on `Q_m` (`m ≥ 3`) satisfies
`(4m - 4) log₂ q ≤ ∑ e, H(t_e) ≤ 2m log₂ D`. -/
theorem coset_qm (m : ℕ) (hm : 3 ≤ m) {q D : ℕ} (hq : 0 < q)
    (H : (QNet m).Heralded q D 1) (hC : (QNet m).CosetHeralded H) :
    (4 * (m : ℝ) - 4) * log2 (q : ℝ) ≤ ∑ e : Fin (QNet m).b, (QNet m).profile H hq {(QNet m).edgeIdx e} ∧
    ∑ e : Fin (QNet m).b, (QNet m).profile H hq {(QNet m).edgeIdx e} ≤ 2 * (m : ℝ) * log2 (D : ℝ) := by
  have hp := Gibbs.gibbs_profileProps H hq (qnet_cov m hm)
  have hB := coset_bethe H hq (qnet_cov m hm) (qnet_loopless m hm) hC
  have h1 := bethe_profile_qm m hm (log2 q) (log2 1) hp.poly hp.msgCap
    (by simpa [QNet] using hp.msgJoint)
    (localDec_of_profileProps hp (qnet_loopless m hm) (qnet_two_seen m hm) (qnet_cov m hm)) hB
  simp only [Nat.cast_one, log2, Real.log_one, zero_div, mul_zero, sub_zero] at h1
  refine ⟨h1, ?_⟩
  calc ∑ e : Fin (QNet m).b, (QNet m).profile H hq {(QNet m).edgeIdx e}
      ≤ ∑ _e : Fin (QNet m).b, log2 (D : ℝ) := Finset.sum_le_sum fun e _ => hp.edgeCap e
    _ = 2 * (m : ℝ) * log2 (D : ℝ) := by simp [QNet]

/-- **Theorem 2 (Coset part, `H_m`):** Every coset restriction on `H_m` (`m ≥ 3`) satisfies
`(3m - 1) log₂ q ≤ ∑ e, H(t_e) ≤ 2m log₂ D`. -/
theorem coset_hm (m : ℕ) (hm : 3 ≤ m) {q D : ℕ} (hq : 0 < q)
    (H : (HNet m).Heralded q D 1) (hC : (HNet m).CosetHeralded H) :
    (3 * (m : ℝ) - 1) * log2 (q : ℝ) ≤ ∑ e : Fin (HNet m).b, (HNet m).profile H hq {(HNet m).edgeIdx e} ∧
    ∑ e : Fin (HNet m).b, (HNet m).profile H hq {(HNet m).edgeIdx e} ≤ 2 * (m : ℝ) * log2 (D : ℝ) := by
  have hp := Gibbs.gibbs_profileProps H hq (hnet_cov m hm)
  have hB := coset_bethe H hq (hnet_cov m hm) (hnet_loopless m hm) hC
  have h1 := bethe_profile_hm m hm (log2 q) (log2 1) hp.poly hp.msgCap
    (by simpa [HNet] using hp.msgJoint)
    (localDec_of_profileProps hp (hnet_loopless m hm) (hnet_two_seen m hm) (hnet_cov m hm)) hB
  simp only [Nat.cast_one, log2, Real.log_one, zero_div, mul_zero, sub_zero] at h1
  refine ⟨h1, ?_⟩
  calc ∑ e : Fin (HNet m).b, (HNet m).profile H hq {(HNet m).edgeIdx e}
      ≤ ∑ _e : Fin (HNet m).b, log2 (D : ℝ) := Finset.sum_le_sum fun e _ => hp.edgeCap e
    _ = 2 * (m : ℝ) * log2 (D : ℝ) := by simp [HNet]

/-- **Proposition 6 (Coset part, `C_3`):** Every coset restriction on the triangle satisfies
`2 log₂ q ≤ ∑ e, H(t_e) ≤ 3 log₂ D`. -/
theorem coset_tri {q D : ℕ} (hq : 0 < q) (H : Tri.Heralded q D 1) (hC : Tri.CosetHeralded H) :
    2 * log2 (q : ℝ) ≤ ∑ e : Fin Tri.b, Tri.profile H hq {Tri.edgeIdx e} ∧
    ∑ e : Fin Tri.b, Tri.profile H hq {Tri.edgeIdx e} ≤ 3 * log2 (D : ℝ) := by
  have hp := Gibbs.gibbs_profileProps H hq tri_cov
  have hB := coset_bethe H hq tri_cov tri_loopless hC
  have h1 := bethe_profile_tri (log2 q) (log2 1) hp.poly
    (by simpa [Tri] using hp.msgJoint)
    (localDec_of_profileProps hp tri_loopless tri_two_seen tri_cov) hB
  simp only [Nat.cast_one, log2, Real.log_one, zero_div, mul_zero, sub_zero] at h1
  refine ⟨h1, ?_⟩
  calc ∑ e : Fin Tri.b, Tri.profile H hq {Tri.edgeIdx e}
      ≤ ∑ _e : Fin Tri.b, log2 (D : ℝ) := Finset.sum_le_sum fun e _ => hp.edgeCap e
    _ = 3 * log2 (D : ℝ) := by simp [Tri]

/-- **Theorem 2 (Causal part, `K_{2,3}`):** Every uniform-message deterministic causal zero-error
network code on `K_{2,3}` satisfies `8 log₂ q ≤ ∑ e, H(t_e) ≤ 6 log₂ D`. -/
theorem causal_k23 {q D : ℕ} (hq : 0 < q) (hD : 0 < D) (C : CausalCode K23)
    (hU : C.IsUniformWithWireCap q D hq) :
    8 * log2 (q : ℝ) ≤ ∑ e : Fin K23.b, shannonEntropy ((prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ∧
    ∑ e : Fin K23.b, shannonEntropy ((prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ≤ 6 * log2 (D : ℝ) := by
  have h1 := bethe_profile_k23 (log2 q) 0 (causal_profile_isPolymatroid C)
    (fun i => le_of_eq ((causal_profile_msg C i).trans (hU.2.1 i)))
    (by rw [causal_profile_allMsgs_uniform C hU.2.1]; simp [K23])
    (causal_profile_localDec C)
    (causal_profile_bethe k23_loopless C)
  simp only [mul_zero, sub_zero] at h1
  simp_rw [← causal_profile_edge C]
  refine ⟨h1, ?_⟩
  calc ∑ e : Fin K23.b, C.profile {K23.edgeIdx e}
      ≤ ∑ _e : Fin K23.b, log2 (D : ℝ) := Finset.sum_le_sum fun e _ => causal_profile_edge_le_log2 C e (hU.2.2 e) hD
    _ = 6 * log2 (D : ℝ) := by simp [K23]

/-- **Theorem 2 (Causal part, `Q_m`):** Every uniform-message deterministic causal zero-error
network code on `Q_m` (`m ≥ 3`) satisfies `(4m - 4) log₂ q ≤ ∑ e, H(t_e) ≤ 2m log₂ D`. -/
theorem causal_qm (m : ℕ) (hm : 3 ≤ m) {q D : ℕ} (hq : 0 < q) (hD : 0 < D) (C : CausalCode (QNet m))
    (hU : C.IsUniformWithWireCap q D hq) :
    (4 * (m : ℝ) - 4) * log2 (q : ℝ) ≤ ∑ e : Fin (QNet m).b, shannonEntropy ((prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ∧
    ∑ e : Fin (QNet m).b, shannonEntropy ((prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ≤ 2 * (m : ℝ) * log2 (D : ℝ) := by
  have h1 := bethe_profile_qm m hm (log2 q) 0 (causal_profile_isPolymatroid C)
    (fun i => le_of_eq ((causal_profile_msg C i).trans (hU.2.1 i)))
    (by rw [causal_profile_allMsgs_uniform C hU.2.1]; simp [QNet])
    (causal_profile_localDec C)
    (causal_profile_bethe (qnet_loopless m hm) C)
  simp only [mul_zero, sub_zero] at h1
  simp_rw [← causal_profile_edge C]
  refine ⟨h1, ?_⟩
  calc ∑ e : Fin (QNet m).b, C.profile {(QNet m).edgeIdx e}
      ≤ ∑ _e : Fin (QNet m).b, log2 (D : ℝ) := Finset.sum_le_sum fun e _ => causal_profile_edge_le_log2 C e (hU.2.2 e) hD
    _ = 2 * (m : ℝ) * log2 (D : ℝ) := by simp [QNet]

/-- **Theorem 2 (Causal part, `H_m`):** Every uniform-message deterministic causal zero-error
network code on `H_m` (`m ≥ 3`) satisfies `(3m - 1) log₂ q ≤ ∑ e, H(t_e) ≤ 2m log₂ D`. -/
theorem causal_hm (m : ℕ) (hm : 3 ≤ m) {q D : ℕ} (hq : 0 < q) (hD : 0 < D) (C : CausalCode (HNet m))
    (hU : C.IsUniformWithWireCap q D hq) :
    (3 * (m : ℝ) - 1) * log2 (q : ℝ) ≤ ∑ e : Fin (HNet m).b, shannonEntropy ((prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ∧
    ∑ e : Fin (HNet m).b, shannonEntropy ((prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ≤ 2 * (m : ℝ) * log2 (D : ℝ) := by
  have h1 := bethe_profile_hm m hm (log2 q) 0 (causal_profile_isPolymatroid C)
    (fun i => le_of_eq ((causal_profile_msg C i).trans (hU.2.1 i)))
    (by rw [causal_profile_allMsgs_uniform C hU.2.1]; simp [HNet])
    (causal_profile_localDec C)
    (causal_profile_bethe (hnet_loopless m hm) C)
  simp only [mul_zero, sub_zero] at h1
  simp_rw [← causal_profile_edge C]
  refine ⟨h1, ?_⟩
  calc ∑ e : Fin (HNet m).b, C.profile {(HNet m).edgeIdx e}
      ≤ ∑ _e : Fin (HNet m).b, log2 (D : ℝ) := Finset.sum_le_sum fun e _ => causal_profile_edge_le_log2 C e (hU.2.2 e) hD
    _ = 2 * (m : ℝ) * log2 (D : ℝ) := by simp [HNet]

/-- **Proposition 6 (Causal part, `C_3`):** Every uniform-message deterministic causal zero-error
network code on the triangle satisfies `2 log₂ q ≤ ∑ e, H(t_e) ≤ 3 log₂ D`. -/
theorem causal_tri {q D : ℕ} (hq : 0 < q) (hD : 0 < D) (C : CausalCode Tri)
    (hU : C.IsUniformWithWireCap q D hq) :
    2 * log2 (q : ℝ) ≤ ∑ e : Fin Tri.b, shannonEntropy ((prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ∧
    ∑ e : Fin Tri.b, shannonEntropy ((prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ≤ 3 * log2 (D : ℝ) := by
  have h1 := bethe_profile_tri (log2 q) 0 (causal_profile_isPolymatroid C)
    (by rw [causal_profile_allMsgs_uniform C hU.2.1]; simp [Tri])
    (causal_profile_localDec C)
    (causal_profile_bethe tri_loopless C)
  simp only [mul_zero, sub_zero] at h1
  simp_rw [← causal_profile_edge C]
  refine ⟨h1, ?_⟩
  calc ∑ e : Fin Tri.b, C.profile {Tri.edgeIdx e}
      ≤ ∑ _e : Fin Tri.b, log2 (D : ℝ) := Finset.sum_le_sum fun e _ => causal_profile_edge_le_log2 C e (hU.2.2 e) hD
    _ = 3 * log2 (D : ℝ) := by simp [Tri]

/-! ### Rate upper bounds for `CosetAchievable` -/

private lemma coset_rate_le {N : Net} {R α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hbound : ∀ (q D : ℕ), 0 < q → ∀ H : N.Heralded q D 1, N.CosetHeralded H →
      α * log2 (q : ℝ) ≤ β * log2 (D : ℝ))
    (hR : N.CosetAchievable R) : R ≤ β / α := by
  by_contra hlt; push Not at hlt
  set ε : ℝ := (R - β / α) / 2
  have hε_eq : ε = (R - β / α) / 2 := rfl
  have hε : 0 < ε := by linarith
  obtain ⟨q, D, hD2, ⟨H, hC⟩, hrate⟩ := hR ε hε
  have hlogD : 0 < log2 (D : ℝ) :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < D))) (Real.log_pos one_lt_two)
  have hq : 0 < q := by
    by_contra h0; push Not at h0
    have hq0 : q = 0 := by omega
    subst hq0
    have hRε : 0 < R - ε := by
      have : 0 ≤ β / α := div_nonneg hβ hα.le
      linarith
    have h0' : log2 ((0 : ℕ) : ℝ) = 0 := by simp [log2]
    rw [h0'] at hrate; nlinarith
  have hb := hbound q D hq H hC
  have h1 : α * ((R - ε) * log2 (D : ℝ)) ≤ α * log2 (q : ℝ) :=
    mul_le_mul_of_nonneg_left hrate hα.le
  have h2 : α * (R - ε) ≤ β := by nlinarith
  have h3 : R - ε ≤ β / α := (le_div_iff₀ hα).2 (by linarith)
  linarith

theorem coset_rate_k23 {R : ℝ} (hR : K23.CosetAchievable R) : R ≤ 3 / 4 := by
  have h := coset_rate_le (N := K23) (α := 8) (β := 6) (by norm_num) (by norm_num)
    (fun q D hq H hC => let ⟨h1, h2⟩ := coset_k23 hq H hC; h1.trans h2) hR
  linarith

theorem coset_rate_qm (m : ℕ) (hm : 3 ≤ m) {R : ℝ} (hR : (QNet m).CosetAchievable R) :
    R ≤ (m : ℝ) / (2 * ((m : ℝ) - 1)) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h := coset_rate_le (N := QNet m) (α := 4 * (m : ℝ) - 4) (β := 2 * (m : ℝ)) (by linarith) (by linarith)
    (fun q D hq H hC => let ⟨h1, h2⟩ := coset_qm m hm hq H hC; h1.trans h2) hR
  have heq : (2 * (m : ℝ)) / (4 * (m : ℝ) - 4) = (m : ℝ) / (2 * ((m : ℝ) - 1)) := by
    have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp [h1]; ring
  linarith

theorem coset_rate_hm (m : ℕ) (hm : 3 ≤ m) {R : ℝ} (hR : (HNet m).CosetAchievable R) :
    R ≤ 2 * (m : ℝ) / (3 * (m : ℝ) - 1) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact coset_rate_le (N := HNet m) (α := 3 * (m : ℝ) - 1) (β := 2 * (m : ℝ)) (by linarith) (by linarith)
    (fun q D hq H hC => let ⟨h1, h2⟩ := coset_hm m hm hq H hC; h1.trans h2) hR

theorem coset_rate_tri {R : ℝ} (hR : Tri.CosetAchievable R) : R ≤ 3 / 2 :=
  coset_rate_le (N := Tri) (α := 2) (β := 3) (by norm_num) (by norm_num)
    (fun q D hq H hC => let ⟨h1, h2⟩ := coset_tri hq H hC; h1.trans h2) hR

/-! ### Spanning-tree coset routing on `C_3` attaining rate `3 / 2` (Proposition 6 achievability) -/

/-- Spanning-tree routing on `C_3`: for any `L ≥ 2`, `q = L^3` (`(ZMod L)^3`), `D = L^2`
(`ZMod L × ZMod L`), wire `0 = (0,1)` carries `(z₀, z₁)`, wire `1 = (1,2)` carries `(z₁, z₂)`,
wire `2 = (2,0)` carries `(z₂, z₀)`. Each vertex checks one linear equality (an additive
subgroup of `(ZMod L × ZMod L)^2`) and outputs `(z₀, z₁, z₂)`. Exact rate `3 / 2`! -/
theorem tri_coset_achievable : Tri.CosetAchievable (3 / 2) := by
  intro ε hε
  classical
  -- Pick L = 2 (already achieves exact rate log(8) / log(4) = 3/2!)
  let G := ZMod 2 × ZMod 2
  let e2 : Fin 2 ≃ ZMod 2 := (ZMod.finEquiv 2).toEquiv.symm
  let φ : Fin 4 ≃ G :=
    (finCongr (by decide : 4 = 2 * 2)).trans (finProdFinEquiv.symm.trans (Equiv.prodCongr e2 e2))
  let ψ : Fin 8 ≃ ZMod 2 × ZMod 2 × ZMod 2 :=
    (finCongr (by decide : 8 = 2 * (2 * 2))).trans
      (finProdFinEquiv.symm.trans
        (Equiv.prodCongr e2
          (finProdFinEquiv.symm.trans (Equiv.prodCongr e2 e2))))
  -- Encoding of z = (z0, z1, z2) onto the 3 edges:
  -- e0 = (0,1) -> (z0, z1); e1 = (1,2) -> (z1, z2); e2 = (2,0) -> (z2, z0)
  let enc (z : Fin 8) : Fin 3 → G := fun e =>
    let (z0, z1, z2) := ψ z
    match e with
    | ⟨0, _⟩ => (z0, z1)
    | ⟨1, _⟩ => (z1, z2)
    | ⟨2, _⟩ => (z2, z0)
  -- Vertex subgroups K v ⊆ (Tri.Inc v → G):
  -- v=0 sees e0=(z0,z1) and e2=(z2,z0) => checks (τ e0).1 = (τ e2).2
  -- v=1 sees e0=(z0,z1) and e1=(z1,z2) => checks (τ e0).2 = (τ e1).1
  -- v=2 sees e1=(z1,z2) and e2=(z2,z0) => checks (τ e1).2 = (τ e2).1
  let e0_0 : Tri.Inc 0 := ⟨0, by decide⟩
  let e2_0 : Tri.Inc 0 := ⟨2, by decide⟩
  let e0_1 : Tri.Inc 1 := ⟨0, by decide⟩
  let e1_1 : Tri.Inc 1 := ⟨1, by decide⟩
  let e1_2 : Tri.Inc 2 := ⟨1, by decide⟩
  let e2_2 : Tri.Inc 2 := ⟨2, by decide⟩
  let K : ∀ v : Fin 3, AddSubgroup (Tri.Inc v → G) := fun v =>
    match v with
    | ⟨0, _⟩ => { carrier := {τ | (τ e0_0).1 = (τ e2_0).2}
                  zero_mem' := rfl
                  add_mem' := fun {a b} ha hb => by
                    show (a e0_0).1 + (b e0_0).1 = (a e2_0).2 + (b e2_0).2
                    exact congrArg₂ (· + ·) ha hb
                  neg_mem' := fun {a} ha => by
                    show -(a e0_0).1 = -(a e2_0).2
                    exact congrArg Neg.neg ha }
    | ⟨1, _⟩ => { carrier := {τ | (τ e0_1).2 = (τ e1_1).1}
                  zero_mem' := rfl
                  add_mem' := fun {a b} ha hb => by
                    show (a e0_1).2 + (b e0_1).2 = (a e1_1).1 + (b e1_1).1
                    exact congrArg₂ (· + ·) ha hb
                  neg_mem' := fun {a} ha => by
                    show -(a e0_1).2 = -(a e1_1).1
                    exact congrArg Neg.neg ha }
    | ⟨2, _⟩ => { carrier := {τ | (τ e1_2).2 = (τ e2_2).1}
                  zero_mem' := rfl
                  add_mem' := fun {a b} ha hb => by
                    show (a e1_2).2 + (b e1_2).2 = (a e2_2).1 + (b e2_2).1
                    exact congrArg₂ (· + ·) ha hb
                  neg_mem' := fun {a} ha => by
                    show -(a e1_2).2 = -(a e2_2).1
                    exact congrArg Neg.neg ha }
  let dec (v : Fin 3) (τ : Tri.Inc v → G) : Fin 8 :=
    match v with
    | ⟨0, _⟩ => ψ.symm ((τ e0_0).1, (τ e0_0).2, (τ e2_0).1)
    | ⟨1, _⟩ => ψ.symm ((τ e0_1).1, (τ e0_1).2, (τ e1_1).2)
    | ⟨2, _⟩ => ψ.symm ((τ e2_2).2, (τ e1_2).1, (τ e1_2).2)
  let H : Tri.Heralded 8 4 1 := {
    M := fun v x τ _ =>
      let τG : Tri.Inc v → G := fun e => φ (τ e)
      if τG ∈ K v ∧ x ⟨0, by fin_cases v <;> decide⟩ = dec v τG then 1 else 0
    nonneg := fun _ _ _ _ => by dsimp only; split_ifs <;> norm_num
    eq := fun x => by
      simp only [Fin.sum_univ_one]
      -- Reindex sum over t : Fin 3 → Fin 4 to tG : Fin 3 → G via φ
      let eT : (Fin 3 → Fin 4) ≃ (Fin 3 → G) := Equiv.arrowCongr (Equiv.refl _) φ
      rw [← Fintype.sum_equiv eT.symm _ _ (fun _ => rfl)]
      have harg : ∀ tG : Fin 3 → G,
          (∏ v : Fin 3,
            if (fun e : Tri.Inc v => φ (Tri.localIn (eT.symm tG) v e)) ∈ K v ∧
               x v ⟨0, by fin_cases v <;> decide⟩ = dec v (fun e => φ (Tri.localIn (eT.symm tG) v e))
            then (1 : ℝ) else 0) =
          if (tG 0).1 = (tG 2).2 ∧ (tG 0).2 = (tG 1).1 ∧ (tG 1).2 = (tG 2).1 ∧
             x 0 ⟨0, by decide⟩ = ψ.symm ((tG 0).1, (tG 0).2, (tG 2).1) ∧
             x 1 ⟨0, by decide⟩ = ψ.symm ((tG 0).1, (tG 0).2, (tG 1).2) ∧
             x 2 ⟨0, by decide⟩ = ψ.symm ((tG 2).2, (tG 1).1, (tG 1).2)
          then 1 else 0 := fun tG => by
        rw [Fin.prod_univ_three]
        have hloc : ∀ v (e : Tri.Inc v), φ (Tri.localIn (eT.symm tG) v e) = tG e.1 := fun v e => by
          simp [eT, Net.localIn]
        simp_rw [hloc]
        have hK0 : (fun e : Tri.Inc 0 => tG e.1) ∈ K 0 ↔ (tG 0).1 = (tG 2).2 := Iff.rfl
        have hK1 : (fun e : Tri.Inc 1 => tG e.1) ∈ K 1 ↔ (tG 0).2 = (tG 1).1 := Iff.rfl
        have hK2 : (fun e : Tri.Inc 2 => tG e.1) ∈ K 2 ↔ (tG 1).2 = (tG 2).1 := Iff.rfl
        rw [hK0, hK1, hK2]
        dsimp only [dec, e0_0, e2_0, e0_1, e1_1, e1_2, e2_2]
        split_ifs <;> simp_all [Prod.ext_iff]
      simp_rw [harg]
      unfold Net.demand
      by_cases hc : Tri.Consistent 8 x
      · rw [if_pos hc]
        obtain ⟨μ, hμ⟩ := hc
        have hiff : ∀ tG : Fin 3 → G,
            ((tG 0).1 = (tG 2).2 ∧ (tG 0).2 = (tG 1).1 ∧ (tG 1).2 = (tG 2).1 ∧
             x 0 ⟨0, by decide⟩ = ψ.symm ((tG 0).1, (tG 0).2, (tG 2).1) ∧
             x 1 ⟨0, by decide⟩ = ψ.symm ((tG 0).1, (tG 0).2, (tG 1).2) ∧
             x 2 ⟨0, by decide⟩ = ψ.symm ((tG 2).2, (tG 1).1, (tG 1).2)) ↔
            tG = enc (μ 0) := by
          intro tG; constructor
          · rintro ⟨h02, h01, h12, hx0, _, _⟩
            have h0 : μ 0 = ψ.symm ((tG 0).1, (tG 0).2, (tG 2).1) := (hμ 0 ⟨0, by decide⟩).symm.trans hx0
            have hψ : ψ (μ 0) = ((tG 0).1, (tG 0).2, (tG 2).1) := by rw [h0, ψ.apply_symm_apply]
            funext e; fin_cases e
            · simp [enc, hψ]
            · exact Prod.ext (by simp [enc, hψ, h01]) (by simp [enc, hψ, h12])
            · exact Prod.ext (by simp [enc, hψ]) (by simp [enc, hψ, h02])
          · rintro rfl
            rcases hψ : ψ (μ 0) with ⟨z0, z1, z2⟩
            have hμ0 : ψ.symm (z0, z1, z2) = μ 0 := by rw [← hψ, ψ.symm_apply_apply]
            refine ⟨by simp [enc, hψ], by simp [enc, hψ], by simp [enc, hψ], ?_, ?_, ?_⟩
            · simp [enc, hψ, hμ0, hμ 0 ⟨0, by decide⟩]
            · simp [enc, hψ, hμ0, hμ 1 ⟨0, by decide⟩]
            · simp [enc, hψ, hμ0, hμ 2 ⟨0, by decide⟩]
        simp_rw [hiff, Finset.sum_ite_eq', mem_univ, ite_true]
      · rw [if_neg hc]
        have hnot : ∀ tG : Fin 3 → G,
            ¬ ((tG 0).1 = (tG 2).2 ∧ (tG 0).2 = (tG 1).1 ∧ (tG 1).2 = (tG 2).1 ∧
               x 0 ⟨0, by decide⟩ = ψ.symm ((tG 0).1, (tG 0).2, (tG 2).1) ∧
               x 1 ⟨0, by decide⟩ = ψ.symm ((tG 0).1, (tG 0).2, (tG 1).2) ∧
               x 2 ⟨0, by decide⟩ = ψ.symm ((tG 2).2, (tG 1).1, (tG 1).2)) := by
          rintro tG ⟨h02, h01, h12, hx0, hx1, hx2⟩
          apply hc
          refine ⟨fun _ => ψ.symm ((tG 0).1, (tG 0).2, (tG 2).1), fun v ⟨i, hi⟩ => ?_⟩
          have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
          subst hi0
          fin_cases v
          · exact hx0
          · exact hx1.trans (congrArg ψ.symm (by simp [h12]))
          · exact hx2.trans (congrArg ψ.symm (by simp [h02, h01, h12]))
        simp_rw [hnot, ite_false, Finset.sum_const_zero] }
  have hC : Tri.CosetHeralded H := by
    refine ⟨G, inferInstance, inferInstance, inferInstance, φ, fun v => ⟨1, K v, 0, by norm_num, fun τ => ?_⟩⟩
    have hsum : (∑ x : Tri.Out 8 v, H.M v x τ 0) =
        if (fun e : Tri.Inc v => φ (τ e)) ∈ K v then 1 else 0 := by
      let τG : Tri.Inc v → G := fun e => φ (τ e)
      by_cases hmem : τG ∈ K v
      · rw [if_pos hmem]
        let x0 : Tri.Out 8 v := fun _ => dec v τG
        rw [Finset.sum_eq_single x0]
        · dsimp [H, x0]; rw [if_pos ⟨hmem, rfl⟩]
        · intro x _ hne
          dsimp [H]; rw [if_neg]
          rintro ⟨_, heq⟩
          apply hne; funext ⟨i, hi⟩
          have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
          subst hi0; exact heq
        · intro h; exact absurd (mem_univ _) h
      · rw [if_neg hmem]
        refine Finset.sum_eq_zero fun x _ => ?_
        dsimp [H]; rw [if_neg (fun h => hmem h.1)]
    simpa [sub_zero] using hsum
  refine ⟨8, 4, by omega, ⟨H, hC⟩, ?_⟩
  have hlog8 : log2 (8 : ℝ) = 3 := by
    unfold log2; rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    push_cast; field_simp [h2]
  have hlog4 : log2 (4 : ℝ) = 2 := by
    unfold log2; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    push_cast; field_simp [h2]
  push_cast; rw [hlog8, hlog4]; linarith

end Theorem2AndProp6

/-! ### Part 4: Corollary 1 (`cor:linnd`) — Linear nondeterministic codes cannot beat routing -/

section Corollary1

open InfoTheory.PaperProofs.HeraldedNetworkCoding.Nondet

/-- **Corollary 1 (`cor:linnd`)** on `K_{2,3}`: every linear nondeterministic code satisfies
`8 log₂ q ≤ 6 log₂ D` (rate ≤ `3 / 4`). -/
theorem linearNondet_k23 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {mQ mD : ℕ} (L : LinearNondetCode K23 F mQ mD) :
    8 * log2 (Fintype.card F ^ mQ : ℝ) ≤ 6 * log2 (Fintype.card F ^ mD : ℝ) := by
  obtain ⟨N₀, hN0, hconst, hC⟩ := linearNondet_constAmbiguity_and_coset L (by decide : 0 < K23.nv)
  have hq : 0 < Fintype.card F ^ mQ := pow_pos Fintype.card_pos mQ
  have ⟨h1, h2⟩ := coset_k23 hq _ hC
  exact_mod_cast h1.trans h2

/-- **Corollary 1 (`cor:linnd`)** on `Q_m` (`m ≥ 3`): every linear nondeterministic code satisfies
`(4m - 4) log₂ q ≤ 2m log₂ D` (rate ≤ `m / (2(m - 1))`). -/
theorem linearNondet_qm (m : ℕ) (hm : 3 ≤ m) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {mQ mD : ℕ} (L : LinearNondetCode (QNet m) F mQ mD) :
    (4 * (m : ℝ) - 4) * log2 (Fintype.card F ^ mQ : ℝ) ≤
      2 * (m : ℝ) * log2 (Fintype.card F ^ mD : ℝ) := by
  obtain ⟨N₀, hN0, hconst, hC⟩ := linearNondet_constAmbiguity_and_coset L (by dsimp [QNet]; omega)
  have hq : 0 < Fintype.card F ^ mQ := pow_pos Fintype.card_pos mQ
  have ⟨h1, h2⟩ := coset_qm m hm hq _ hC
  exact_mod_cast h1.trans h2

/-- **Corollary 1 (`cor:linnd`)** on `H_m` (`m ≥ 3`): every linear nondeterministic code satisfies
`(3m - 1) log₂ q ≤ 2m log₂ D` (rate ≤ `2m / (3m - 1)`). -/
theorem linearNondet_hm (m : ℕ) (hm : 3 ≤ m) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {mQ mD : ℕ} (L : LinearNondetCode (HNet m) F mQ mD) :
    (3 * (m : ℝ) - 1) * log2 (Fintype.card F ^ mQ : ℝ) ≤
      2 * (m : ℝ) * log2 (Fintype.card F ^ mD : ℝ) := by
  obtain ⟨N₀, hN0, hconst, hC⟩ := linearNondet_constAmbiguity_and_coset L (by dsimp [HNet]; omega)
  have hq : 0 < Fintype.card F ^ mQ := pow_pos Fintype.card_pos mQ
  have ⟨h1, h2⟩ := coset_hm m hm hq _ hC
  exact_mod_cast h1.trans h2

/-- **Corollary 1 (`cor:linnd`)** on the triangle `C_3`: every linear nondeterministic code
satisfies `2 log₂ q ≤ 3 log₂ D` (rate ≤ `3 / 2`). -/
theorem linearNondet_tri {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {mQ mD : ℕ} (L : LinearNondetCode Tri F mQ mD) :
    2 * log2 (Fintype.card F ^ mQ : ℝ) ≤ 3 * log2 (Fintype.card F ^ mD : ℝ) := by
  obtain ⟨N₀, hN0, hconst, hC⟩ := linearNondet_constAmbiguity_and_coset L (by decide : 0 < Tri.nv)
  have hq : 0 < Fintype.card F ^ mQ := pow_pos Fintype.card_pos mQ
  have ⟨h1, h2⟩ := coset_tri hq _ hC
  exact_mod_cast h1.trans h2

end Corollary1

end InfoTheory.PaperProofs.HeraldedNetworkCoding.BetheBounds

