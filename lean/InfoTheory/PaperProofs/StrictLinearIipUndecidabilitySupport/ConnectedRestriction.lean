import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.SimpleRestriction

/-! A simple rank-three matroid outside the almost-entropic cone is connected.
A coloop splits off a rank-one summand. Without coloops, two rank-three
triples with a common pair give a circuit through any prescribed two elements. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RawRank
open Finset
variable {n : ℕ} {R : Vector n}

theorem rank_delete_gt_two (hR : UnitRank R) (ht : R univ = 3)
    (hn : ¬ InAlmostEntropicCone n R) (i : Fin n) : 2 < R (univ.erase i) := by
  by_contra! he
  let A := (univ : Finset (Fin n)).erase i
  have hA : R A ≤ 2 := he
  have h₁ : R {i} ≤ 1 := by rcases hR.single i with h|h <;> linarith
  have hmem := almostEntropic_add (rank_two_almostEntropic (hR.restrict A) (by simpa using hA))
    (rank_two_almostEntropic (hR.restrict {i}) (by simp; linarith))
  apply hn
  convert hmem using 1
  ext S
  simp only [Pi.add_apply]
  by_cases hi : i ∈ S
  · have hu : S ∪ A = univ := by ext j; by_cases h : j = i <;> simp [A,h,hi]
    have hv : (S ∩ A) ∪ {i} = S := by ext j; by_cases h : j = i <;> simp [A,h,hi]
    have ht' := hR.poly.2.2 S A
    rw [hu,ht] at ht'
    have hp := polymatroid_union_le hR.poly (S ∩ A) {i}
    rw [hv] at hp
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr hi)]
    linarith only [ht',hp,h₁,hA]
  · have hs : S ∩ A = S := inter_eq_left.mpr (fun j hj =>
      mem_erase.mpr ⟨fun heq => hi (heq ▸ hj),mem_univ _⟩)
    have hi' : S ∩ {i} = ∅ := by ext j; by_cases h : j = i <;> simp [h,hi]
    rw [hs,hi',hR.poly.1,add_zero]

theorem rank_pair (hR : UnitRank R) (hs : SimpleOn R univ) {i j : Fin n} (h : i ≠ j) :
    R {i,j} = 2 := by
  have h₁ := hs.pair i (mem_univ _) j (mem_univ _) h
  have h₂ := hs.single j (mem_univ _)
  rcases hR.step i {j} with ht|ht <;> linarith


theorem rise (hR : UnitRank R) (A S : Finset (Fin n)) (h : R A < R S) :
    ∃ x ∈ S, R A < R (insert x A) := by
  by_contra! hn
  apply h.not_ge
  refine le_trans (hR.poly.2.1 S (S ∪ A) subset_union_left) ?_
  clear h
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S _ ih =>
    have hp := ih (fun j hj => hn j (by simp [hj]))
    have hsub := hR.poly.2.2 (insert x A) (S ∪ A)
    have hmin := hR.poly.2.1 A ((insert x A) ∩ (S ∪ A))
      (subset_inter (subset_insert _ _) subset_union_right)
    rw [insert_union, union_eq_right.mpr (show A ⊆ S ∪ A from subset_union_right)] at hsub
    rw [insert_union]
    linarith only [hsub,hmin,hp,hn x (by simp)]

private theorem trans_small (hR : UnitRank R) (hs : SimpleOn R univ)
    {i x y z : Fin n} (hix : i ≠ x) (hy : R {i,x,y} ≤ 2) (hz : R {i,x,z} ≤ 2) :
    R {i,y,z} ≤ 2 := by
  have hl := hR.poly.2.1 {i,x} ({i,x,y} ∩ {i,x,z}) (by simp)
  have hu := hR.poly.2.1 {i,y,z} ({i,x,y} ∪ {i,x,z}) (by simp)
  linarith only [hl,hu,rank_pair hR hs hix,hy,hz,hR.poly.2.2 {i,x,y} {i,x,z}]

theorem two_triples (hR : UnitRank R) (hs : SimpleOn R univ) (ht : R univ = 3)
    (hn : ¬ InAlmostEntropicCone n R) {i j : Fin n} (hij : i ≠ j) :
    ∃ x y, 2 < R {i,x,y} ∧ 2 < R {j,x,y} := by
  obtain ⟨x,hx,h₁⟩ := rise hR {i} (univ.erase j) (by
    rw [hs.single _ (mem_univ _)]
    linarith only [rank_delete_gt_two hR ht hn j])
  have hjx := (mem_erase.mp hx).1.symm
  have hix : i ≠ x := fun h => by simp [h] at h₁
  obtain ⟨y,hy,h₂⟩ := rise hR {i,x} (univ.erase j)
    (by rw [rank_pair hR hs hix]; exact rank_delete_gt_two hR ht hn j)
  obtain ⟨z,hz,h₃⟩ := rise hR {j,x} (univ.erase i)
    (by rw [rank_pair hR hs hjx]; exact rank_delete_gt_two hR ht hn i)
  rw [rank_pair hR hs hix, insert_comm y i, pair_comm y x] at h₂
  rw [rank_pair hR hs hjx, insert_comm z j, pair_comm z x] at h₃
  by_cases h₄ : 2 < R {j,x,y}
  · exact ⟨x,y,h₂,h₄⟩
  by_cases h₅ : 2 < R {i,x,z}
  · exact ⟨x,z,h₅,h₃⟩
  refine ⟨y,z,?_,?_⟩
  · by_contra! he
    rw [pair_comm x z] at h₅
    rw [pair_comm y z] at he
    exact h₂.not_ge (trans_small hR hs (mem_erase.mp hz).1.symm (le_of_not_gt h₅) he)
  · by_contra! he
    rw [pair_comm x y] at h₄
    exact h₃.not_ge (trans_small hR hs (mem_erase.mp hy).1.symm (le_of_not_gt h₄) he)


theorem rank_le_card (M : Matroid (Fin n)) (S : Finset (Fin n)) : matroidRank M S ≤ S.card := by
  have h := ENat.toNat_le_toNat (M.eRk_le_encard (S : Set (Fin n))) (by simp)
  simp only [Set.encard_coe_eq_coe_finsetCard,ENat.toNat_coe] at h
  unfold matroidRank
  exact_mod_cast (show (M.eRk S).toNat ≤ S.card from h)

private theorem triple_indep (M : Matroid (Fin n)) {i x y : Fin n} (h : 2 < matroidRank M {i,x,y}) :
    M.Indep (↑({i,x,y} : Finset (Fin n))) ∧ ({i,x,y} : Finset (Fin n)).card = 3 ∧
      i ∉ ({x,y} : Finset (Fin n)) := by
  let S : Finset (Fin n) := {i,x,y}
  have hk := rank_le_card M S
  have ht : S.card ≤ 3 := card_le_three
  change (2 : ℝ) < ((M.eRk (↑S : Set (Fin n))).toNat : ℝ) at h
  unfold matroidRank at hk
  have hr : 2 < (M.eRk (↑S : Set (Fin n))).toNat := by exact_mod_cast h
  have hd : (M.eRk (↑S : Set (Fin n))).toNat ≤ S.card := by exact_mod_cast hk
  have hc : S.card = 3 := by omega
  refine ⟨?_,hc,fun hi => ?_⟩
  · change M.Indep (↑S : Set (Fin n))
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite _),
      Set.encard_coe_eq_coe_finsetCard,hc]
    exact (ENat.toNat_eq_iff (by decide : (3 : ℕ) ≠ 0)).mp (by omega)
  · have hc' : ({i,x,y} : Finset (Fin n)).card = 3 := hc
    rw [insert_eq_of_mem hi] at hc'
    exact (by decide : ¬ (3 : ℕ) ≤ 2) (hc' ▸ (show ({x,y} : Finset (Fin n)).card ≤ 2 from card_le_two))

theorem nonmember_connected (M : Matroid (Fin n)) (hg : M.E = Set.univ)
    (hs : SimpleOn (matroidRank M) univ) (ht : matroidRank M univ = 3)
    (hn : ¬ InAlmostEntropicCone n (matroidRank M)) : CircuitConnected M := by
  intro i j hij
  obtain ⟨x,y,hi,hj⟩ := two_triples (unitRank_matroidRank M) hs ht hn hij
  obtain ⟨h₁,_,hi'⟩ := triple_indep M hi
  obtain ⟨h₂,hc,_⟩ := triple_indep M hj
  let U : Finset (Fin n) := {i,j,x,y}
  have hu : U.card = 4 := by
    rw [show U = insert i {j,x,y} from rfl,card_insert_of_notMem (by simp [hij,hi']),hc]
  have hd : M.Dep (↑U : Set (Fin n)) := by
    apply (Matroid.not_indep_iff (by simp [hg])).mp
    intro h
    have he : matroidRank M U = 4 := by simp [matroidRank,h.eRk_eq_encard,hu]
    linarith only [he,ht,(matroidRank_polymatroid M).2.1 U univ (subset_univ _)]
  obtain ⟨C,hc',hC⟩ := hd.exists_isCircuit_subset
  refine ⟨C,hC,?_,?_⟩
  · by_contra h
    apply (h₂.subset (show C ⊆ (↑({j,x,y} : Finset (Fin n)) : Set (Fin n)) from ?_)).not_dep hC.dep
    intro a ha
    exact (mem_insert.mp (hc' ha)).resolve_left (fun he => h (he ▸ ha))
  · by_contra h
    apply (h₁.subset (show C ⊆ (↑({i,x,y} : Finset (Fin n)) : Set (Fin n)) from ?_)).not_dep hC.dep
    intro a ha
    have ha' : a ∈ ({j,i,x,y} : Finset (Fin n)) := by rw [insert_comm]; exact hc' ha
    exact (mem_insert.mp ha').resolve_left (fun he => h (he ▸ ha))

end RawRank

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.rank_delete_gt_two,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.rank_pair,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.rise,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.two_triples,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.rank_le_card,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.nonmember_connected] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
