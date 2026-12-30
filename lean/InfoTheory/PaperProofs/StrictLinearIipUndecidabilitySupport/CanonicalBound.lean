import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.ConnectedRestriction
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RankEnvelope
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.CanonicalHeight

/-! The canonical penalty on connected simple rank-three simplifications
admits no computable upper bound. No algorithm for selecting representatives
or flat bases is required. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RawRank
open Finset
variable {m n : ℕ}

theorem Simplifies.rank {M : Matroid (Fin n)} {e : Fin m ↪ Fin n}
    (h : Simplifies (matroidRank M) e) :
    matroidRank (M.comap e) univ = matroidRank M univ := by
  rw [rank_comap]
  unfold restrictVector
  refine le_antisymm ((matroidRank_polymatroid M).2.1 _ _ (subset_univ _))
    (rank_le_of_spans (unitRank_matroidRank M) _ _ ?_)
  intro i _ hi
  obtain ⟨j,hj⟩ := h.covers i hi
  have hm : e j ∈ univ.map e := mem_map.mpr ⟨j,mem_univ _,rfl⟩
  exact ⟨e j,hm,h.simple.single _ hm,hj⟩

/-- Existence of a bounded selector suffices, hence also the same bound
for any fixed choice of flat bases. -/
def BoundedChoice (M : Matroid (Fin m)) (b : ℕ) : Prop :=
  ∃ s, IsFlatBasisSelector M s ∧ ⌈1 / support (matroidPenalty M s)⌉₊ ≤ b

theorem separation_of_bound {M : Matroid (Fin m)} (hg : M.E = Set.univ)
    (ht : matroidRank M univ = 3) (hc : CircuitConnected M)
    (hn : ¬ InAlmostEntropicCone m (matroidRank M)) {k : ℕ} (hb : BoundedChoice M k)
    (e : Fin m ↪ Fin n) {v : Vector n} (hv : restrictVector e v = matroidRank M) :
    ∃ C : Finset (Fin n) → ℤ, (∀ S, |C S| ≤ (height n k : ℤ)) ∧
      (fun S => (C S : ℝ)) ∈ dual n ∧ pairing (fun S => (C S : ℝ)) v < 0 := by
  obtain ⟨s,hs,hk⟩ := hb
  have hm : 2 ≤ m := by
    have h := rank_le_card M univ
    rw [ht,card_univ,Fintype.card_fin] at h
    have h' : 3 ≤ m := by exact_mod_cast h
    omega
  have hp := (matroidRank_not_almostEntropic_iff_support_pos hg hm hc hs).mp hn
  rw [Nat.ceil_le,div_le_iff₀ hp] at hk
  have hd : (k : ℝ) • matroidPenalty M s - topCoord m ∈ dual m := by
    refine mem_dual_iff_slice.mpr fun h hh => ?_
    rw [pairing_sub_left,pairing_smul_left,pairing_topCoord,hh.2]
    exact sub_nonneg.mpr (hk.trans (mul_le_mul_of_nonneg_left
      (support_le (by omega) hh) (Nat.cast_nonneg k)))
  refine ⟨liftShift M s k e,height_bound M s k e,?_,?_⟩
  · rw [liftShift_eq]
    intro h hh
    rw [pairing_embedCoeffs]
    exact hd _ (restrictVector_almostEntropic e hh)
  · rw [liftShift_eq,pairing_embedCoeffs,hv,pairing_sub_left,pairing_smul_left,pairing_topCoord,
      pairing_matroidPenalty_rank hg hm hc hs,ht]
    norm_num

variable {Word : Type} [Primcodable Word] {wp : Word → Prop}

def OnSimplifications (D : WordSource wp) (B : IneqCode → ℕ) : Prop :=
  ∀ w, ∀ d ∈ D.family w, ∀ m, ∀ e : Fin m ↪ Fin d.1, Simplifies (matroidRank d.2) e →
    let M := d.2.comap e
    M.E = Set.univ → SimpleOn (matroidRank M) univ → matroidRank M univ = 3 →
    CircuitConnected M → ¬ InAlmostEntropicCone m (matroidRank M) →
    BoundedChoice M (B (table ⟨m,M⟩))


theorem bound_recognizes (D : WordSource wp) {B : IneqCode → ℕ} (hB : OnSimplifications D B)
    (w : Word) (d : Datum) (hd : d ∈ D.family w) :
    Passes (fun n => height n (envelope B n)) (table d) ↔ member d := by
  have ht := D.ranks w d hd
  rcases d with ⟨_|a,M⟩
  · have h := rank_le_card M univ
    change matroidRank M univ = 3 at ht
    rw [ht,card_univ,Fintype.card_fin] at h; norm_num at h
  · change matroidRank M univ = 3 at ht
    change _ ↔ InAlmostEntropicCone (a+1) (matroidRank M)
    refine ⟨fun hp => ?_,fun hm => passes_of_member _ _ (by rw [table_vector]; exact hm)⟩
    by_contra hn
    obtain ⟨m,e,he⟩ := exists_simplification (unitRank_matroidRank M)
    have hr := he.rank.trans ht
    have hs : SimpleOn (matroidRank (M.comap e)) univ := by rw [rank_comap]; exact he.restriction
    have hn' : ¬ InAlmostEntropicCone m (matroidRank (M.comap e)) := by
      rw [rank_comap,he.member_iff (unitRank_matroidRank M)]
      exact hn
    have hc := nonmember_connected _ he.ground hs hr hn'
    obtain ⟨s,hsel,hb⟩ := hB w _ hd m e he he.ground hs hr hc hn'
    have hm : m ≤ a+1 := by simpa using Fintype.card_le_of_embedding e
    have hb' := hb.trans (le_envelope B _ hr hm)
    have hv : restrictVector e (table ⟨a+1,M⟩).vector = matroidRank (M.comap e) := by
      rw [table_vector,rank_comap]
    obtain ⟨C,hC,hD,hN⟩ := separation_of_bound he.ground hr hc hn' ⟨s,hsel,hb'⟩ e hv
    exact fails_of_separator (fun n => height n (envelope B n)) _ C hC hD hN hp

theorem no_computable_canonical_bound (D : WordSource wp)
    (hre : REPred wp) (hu : ¬ ComputablePred wp) (hw : CoREPred IIP) :
    ¬ ∃ B : IneqCode → ℕ, Computable B ∧ OnSimplifications D B := by
  rintro ⟨B,hB,h⟩
  have hk : Computable fun n => height n (envelope B n) :=
    prim_height.to_comp.comp Computable.id (computable_envelope hB)
  apply not_core_of_re_of_not_computable hre hu
  refine (re_preimage (re_exists_mem_list (passes_re hw hk)) D.effective).of_eq fun w => ?_
  rw [D.embedding]
  constructor
  · rintro ⟨c,hc,hp⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact ⟨d,hd,(bound_recognizes D h w d hd).mp hp⟩
  · rintro ⟨d,hd,hm⟩
    exact ⟨table d,List.mem_map_of_mem hd,(bound_recognizes D h w d hd).mpr hm⟩

theorem no_computable_canonical_arity_bound (D : WordSource wp)
    (hre : REPred wp) (hu : ¬ ComputablePred wp) (hw : CoREPred IIP) :
    ¬ ∃ b : ℕ → ℕ, Computable b ∧ OnSimplifications D (fun c => b c.arity) := by
  rintro ⟨b,hb,h⟩
  exact no_computable_canonical_bound D hre hu hw ⟨_,hb.comp IneqCode.prim_arity.to_comp,h⟩

end RawRank

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.Simplifies.rank,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.separation_of_bound,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.bound_recognizes,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.no_computable_canonical_bound,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.no_computable_canonical_arity_bound] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
