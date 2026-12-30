import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RawFamily

/-! Restricting to one representative of each nonloop parallel class preserves
almost-entropic membership, including for arbitrary relabelings. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RawRank
open Finset InfoTheory.Known
variable {m n : ℕ} {R : Vector n}

structure SimpleOn (R : Vector n) (A : Finset (Fin n)) : Prop where
  single : ∀ i ∈ A, R {i} = 1
  pair : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 < R {i,j}

structure Simplifies (R : Vector n) (e : Fin m ↪ Fin n) : Prop where
  simple : SimpleOn R (univ.map e)
  covers : ∀ i, R {i} = 1 → ∃ j, R {i,e j} ≤ 1

theorem exists_simplification (hR : UnitRank R) : ∃ m, ∃ e : Fin m ↪ Fin n, Simplifies R e := by
  classical
  let F := univ.filter (SimpleOn R)
  have hF : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, ⟨by simp, by simp⟩⟩⟩
  obtain ⟨A,hA,hmax⟩ := F.exists_max_image card hF
  have ha := (mem_filter.mp hA).2
  let f := (Fintype.equivFin ↥A).symm
  let e := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  have he : univ.map e = A := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact (f j).property
    · intro hi
      exact mem_map.mpr ⟨f.symm ⟨i,hi⟩,mem_univ _,congrArg Subtype.val (f.apply_symm_apply _)⟩
  refine ⟨_,e,⟨by rwa [he], fun i hi => ?_⟩⟩
  by_contra! hn
  have hall : ∀ j ∈ A, 1 < R {i,j} := by
    rw [← he]
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_map.mp hj
    exact hn k
  have hni : i ∉ A := fun h => by simpa [hi] using hall i h
  have hnew : SimpleOn R (insert i A) := by
    constructor
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact hi
      · exact ha.single j h
    · intro j hj k hk hjk
      rcases mem_insert.mp hj with rfl|h <;> rcases mem_insert.mp hk with rfl|h'
      · exact False.elim (hjk rfl)
      · exact hall _ h'
      · rw [pair_comm]; exact hall _ h
      · exact ha.pair _ h _ h' hjk
  have hc := hmax _ (mem_filter.mpr ⟨mem_univ _,hnew⟩)
  rw [card_insert_of_notMem hni] at hc
  omega

theorem rank_comap (M : Matroid (Fin n)) (e : Fin m ↪ Fin n) :
    matroidRank (M.comap e) = restrictVector e (matroidRank M) := by
  ext S
  simp [matroidRank, restrictVector, Matroid.eRk_comap]

theorem Simplifies.restriction {e : Fin m ↪ Fin n} (hs : Simplifies R e) :
    SimpleOn (restrictVector e R) univ := by
  have hm (j : Fin m) : e j ∈ univ.map e := mem_map.mpr ⟨j,mem_univ _,rfl⟩
  exact ⟨fun j _ => by simpa [restrictVector] using hs.simple.single _ (hm j),
    fun i _ j _ hij => by simpa [restrictVector] using hs.simple.pair _ (hm i) _ (hm j) (e.injective.ne hij)⟩

theorem Simplifies.ground {M : Matroid (Fin n)} {e : Fin m ↪ Fin n}
    (hs : Simplifies (matroidRank M) e) : (M.comap e).E = Set.univ := by
  refine Set.eq_univ_of_forall fun i => ?_
  change e i ∈ M.E
  by_contra hi
  have h := hs.simple.single (e i) (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  have hz : M.eRk {e i} = 0 := by
    rw [← M.eRk_inter_ground]
    simp [Set.singleton_inter_of_notMem hi]
  simp [matroidRank,hz] at h

theorem rank_le_of_spans (hR : UnitRank R) (U V : Finset (Fin n))
    (h : ∀ i ∈ U, R {i} = 1 → ∃ j ∈ V, R {j} = 1 ∧ R {i,j} ≤ 1) :
    R U ≤ R V := by
  apply le_trans (hR.poly.2.1 U (U ∪ V) subset_union_left)
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U _ ih =>
    rw [insert_union]
    refine le_trans ?_ (ih fun j hj => h j (by simp [hj]))
    rcases hR.single i with hi|hi
    · simpa [hi] using polymatroid_union_le hR.poly {i} (U ∪ V)
    · obtain ⟨j,hj,hj',hij⟩ := h i (by simp) hi
      have hm := hR.poly.2.1 {j} ({i,j} ∩ (U ∪ V)) (by simp [hj])
      have ht := hR.poly.2.1 (insert i (U ∪ V)) ({i,j} ∪ (U ∪ V))
        (insert_subset (by simp) subset_union_right)
      linarith only [hm,ht,hj',hij,hR.poly.2.2 {i,j} (U ∪ V)]


def traceSet (f : Fin n → Option (Fin m)) (S : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun j => ∃ i ∈ S, f i = some j

theorem copy_almostEntropic (f : Fin n → Option (Fin m)) {h : Vector m}
    (hh : InAlmostEntropicCone m h) : InAlmostEntropicCone n (fun S => h (traceSet f S)) := by
  classical
  intro ε hε
  obtain ⟨g, ⟨k, P, hP⟩, hclose⟩ := hh ε hε
  refine ⟨fun S => g (traceSet f S), ?_, fun S => hclose _⟩
  let E := Fintype.equivFin (Option (Fin k))
  let q (a : Fin m → Fin k) (i : Fin n) := E ((f i).map a)
  convert entropic_of_rows P q using 1
  ext S
  rw [hP]
  unfold subsetEntropyVec
  apply MapEntropy.entropy_map_eq_of_ker
  intro a b
  simp only [funext_iff]
  constructor
  · intro hab j
    obtain ⟨i,hi,he⟩ := (mem_filter.mp j.property).2
    simpa [q, he] using hab ⟨i,hi⟩
  · intro hab i
    dsimp only [q]
    cases he : f i.val with
    | none => rfl
    | some j =>
      have hj : j ∈ traceSet f S := mem_filter.mpr ⟨mem_univ _,i,i.property,he⟩
      simpa using congrArg (fun x => E (some x)) (hab ⟨j,hj⟩)

theorem Simplifies.member_iff {e : Fin m ↪ Fin n} (hs : Simplifies R e) (hR : UnitRank R) :
    InAlmostEntropicCone m (restrictVector e R) ↔ InAlmostEntropicCone n R := by
  classical
  refine ⟨fun hh => ?_, restrictVector_almostEntropic e⟩
  let f (i : Fin n) : Option (Fin m) :=
    if hi : R {i} = 1 then some (hs.covers i hi).choose else none
  have hf (i : Fin n) (j : Fin m) (he : f i = some j) : R {i} = 1 ∧ R {i,e j} ≤ 1 := by
    unfold f at he
    split_ifs at he with hi
    · cases Option.some.inj he
      exact ⟨hi,(hs.covers i hi).choose_spec⟩
  have he : (fun S => restrictVector e R (traceSet f S)) = R := by
    ext S
    apply le_antisymm
    · apply rank_le_of_spans hR
      intro x hx _
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      obtain ⟨i,hi,hij⟩ := (mem_filter.mp hj).2
      exact ⟨i,hi,(hf i j hij).1,by rw [pair_comm]; exact (hf i j hij).2⟩
    · apply rank_le_of_spans hR
      intro i hi hir
      let j := (hs.covers i hir).choose
      have hj : j ∈ traceSet f S :=
        mem_filter.mpr ⟨mem_univ _,i,hi,by simp [f,hir,j]⟩
      exact ⟨e j,mem_map.mpr ⟨j,hj,rfl⟩,
        hs.simple.single _ (mem_map.mpr ⟨j,mem_univ _,rfl⟩),(hs.covers i hir).choose_spec⟩
  have ht := copy_almostEntropic f hh
  rwa [he] at ht

end RawRank

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.exists_simplification,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.rank_comap,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.Simplifies.restriction,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.Simplifies.ground,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.rank_le_of_spans,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.copy_almostEntropic,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.Simplifies.member_iff] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
