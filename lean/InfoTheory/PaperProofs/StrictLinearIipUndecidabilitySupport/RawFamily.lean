import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RankPenalty
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.EncodedDisjointSum
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RankTwoLaw

/-! Recognition of non-almost-entropic ranks directly from raw bit-mask tables. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RawRank

theorem penalty_shannon (c : IneqCode) (hR : UnitRank c.vector) :
    IsShannonCode (penalty c) := by
  intro h hh
  rw [IneqCode.pairing_vector]
  exact (penalty_spec c hR h hh).1

theorem penalty_strict (c : IneqCode) (hR : UnitRank c.vector) (ht : c.vector Finset.univ ≤ 3)
    (hpos : 0 < c.vector Finset.univ) :
    SIIP (penalty c) ↔ ¬ InAlmostEntropicCone c.arity c.vector := by
  constructor
  · intro hs hmem
    let t := (c.vector Finset.univ)⁻¹
    have hh : t • c.vector ∈ slice c.arity :=
      ⟨almostEntropic_smul hmem (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'⟩
    have hw : Weights c.vector (t • c.vector) := by
      intro i S
      simp only [Pi.smul_apply, smul_eq_mul]
      rcases hR.single i with hz|ho
      · have hu := polymatroid_union_le hR.poly {i} S
        rw [Finset.singleton_union] at hu
        have hm := hR.poly.2.1 S _ (Finset.subset_insert i S)
        have he : c.vector (insert i S) = c.vector S := by linarith only [hu, hm, hz]
        simp [he]
      · rw [ho]; ring
    have hz := (penalty_spec c hR _ (Known.almostEntropic_isPolymatroid hh.1)).2.mpr hw
    obtain ⟨ε, hε, he⟩ := (SIIP_iff_strictOn _).mp hs
    exact hε.not_ge ((he _ hh).trans_eq hz)
  · intro h
    obtain ⟨x, hx, he, _⟩ := exists_support_eq (Nat.succ_pos _) (penalty c).vector
    rw [IneqCode.pairing_vector] at he
    have hp := penalty_spec c hR x (Known.almostEntropic_isPolymatroid hx.1)
    unfold SIIP
    rw [he]
    exact lt_of_le_of_ne hp.1 fun hz =>
      h (rank_three_of_weights hR ht hx (hp.2.mp hz.symm))

abbrev zeroInput : IneqCode := (0, [])

theorem zero_shannon : IsShannonCode zeroInput := by
  intro g hg
  rw [IneqCode.pairing_vector]
  simp [zeroInput, IneqCode.evaluate, IneqCode.coefficients, IneqCode.atMask, SignedCode.value]

theorem zero_not_strict : ¬ SIIP zeroInput := by
  intro hs
  obtain ⟨g, hg⟩ := slice_nonempty (n := 1) (by decide)
  obtain ⟨ε, hε, h⟩ := (SIIP_iff_strictOn _).mp hs
  have hc := h g hg
  simp [zeroInput, IneqCode.evaluate, IneqCode.coefficients, IneqCode.atMask, SignedCode.value] at hc
  linarith

def emit (c : IneqCode) : IneqCode :=
  if rises (0,0) (c.atMask (2 ^ c.arity - 1)) then penalty c else zeroInput

theorem prim_emit : Primrec emit :=
  Primrec.ite (prim_rises.comp (Primrec.const (0,0))
      (IneqCode.prim_atMask.comp Primrec.id (Primrec.nat_sub.comp
        (prim_pow2.comp IneqCode.prim_arity) (Primrec.const 1))))
    prim_penalty (Primrec.const zeroInput)

theorem emit_spec (c : IneqCode) (hR : UnitRank c.vector) (ht : c.vector Finset.univ ≤ 3) :
    IsShannonCode (emit c) ∧ (SIIP (emit c) ↔ ¬ InAlmostEntropicCone c.arity c.vector) := by
  let e : Fin (2 ^ c.arity) ≃ Finset (Fin c.arity) := Equiv.ofBijective _
    (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective _)
  let m : Fin (2 ^ c.arity) := ⟨2^c.arity-1, by have := Nat.two_pow_pos c.arity; omega⟩
  have he : e m = Finset.univ := maskSubset_top _
  have htop : c.vector Finset.univ = (c.atMask (2 ^ c.arity - 1)).value := by
    rw [← he]
    change (c.coefficients (e.symm (e m)) : ℝ) = _
    rw [e.symm_apply_apply]
    rfl
  have hr : rises (0,0) (c.atMask (2^c.arity-1)) ↔ 0 < c.vector Finset.univ := by
    rw [rises_iff, htop]
    simp [SignedCode.value]
  unfold emit
  split_ifs with hp
  · exact ⟨penalty_shannon c hR, penalty_strict c hR ht (hr.mp hp)⟩
  · have hz : c.vector Finset.univ = 0 :=
      le_antisymm (le_of_not_gt (mt hr.mpr hp)) (Known.polymatroid_nonneg hR.poly _)
    have he' := polymatroid_zero_of_top_zero hR.poly hz
    exact ⟨zero_shannon, iff_of_false zero_not_strict
      (not_not.mpr (by rw [he']; exact almostEntropic_zero _))⟩

end RawRank

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

/-! Theorem 2(b) from raw rank tables, without simplification or representation data. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RawRank
open InfoTheory.Problems.LinearInformationInequalityDecidability

abbrev Datum := Σ n : ℕ, Matroid (Fin n)

/-- Raw subset ranks in mask order. Pad empty ground sets with a single loop. -/
noncomputable def table : Datum → IneqCode
  | ⟨0, _⟩ => zeroInput
  | ⟨a+1, M⟩ => IneqCode.table a fun m =>
      ((M.eRk ((maskSubset (a+1) m : Finset (Fin (a+1))) : Set (Fin (a+1)))).toNat, 0)

theorem table_vector (a : ℕ) (M : Matroid (Fin (a+1))) :
    (table ⟨a+1,M⟩).vector = matroidRank M := by
  let e : Fin (2 ^ (a+1)) ≃ Finset (Fin (a+1)) := Equiv.ofBijective _
    (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective _)
  ext S
  obtain ⟨m, rfl⟩ := e.surjective S
  change ((table ⟨a+1,M⟩).coefficients (e.symm (e m)) : ℝ) = matroidRank M (maskSubset (a+1) m)
  rw [e.symm_apply_apply]
  simp [table, IneqCode.coefficients, IneqCode.atMask_table _ m.isLt, matroidRank, SignedCode.value]

def bounded (d : Datum) : Prop := matroidRank d.2 Finset.univ ≤ 3

def member (d : Datum) : Prop := InAlmostEntropicCone d.1 (matroidRank d.2)

theorem table_spec (d : Datum) (h : bounded d) :
    IsShannonCode (emit (table d)) ∧ (SIIP (emit (table d)) ↔ ¬ member d) := by
  rcases d with ⟨_|a,M⟩
  · have hz : matroidRank M = 0 := by
      ext S
      have he : S = ∅ := by ext i; exact Fin.elim0 i
      rw [he]; exact (matroidRank_polymatroid M).1
    have hm : member ⟨0,M⟩ := by
      change InAlmostEntropicCone 0 (matroidRank M)
      rw [hz]
      exact almostEntropic_zero _
    have he : emit (table ⟨0,M⟩) = zeroInput := by
      simp [table, zeroInput, emit, IneqCode.atMask, rises]
    rw [he]
    exact ⟨zero_shannon, iff_of_false zero_not_strict (not_not.mpr hm)⟩
  · have hr : UnitRank (table ⟨a+1,M⟩).vector := by
      rw [table_vector]
      exact unitRank_matroidRank M
    have hs := emit_spec _ hr (by rw [table_vector]; exact h)
    rw [table_vector] at hs
    exact hs

abbrev base := zeroInput.shift 0 true

theorem base_spec : IsShannonCode base ∧ SIIP base := by
  constructor
  · intro h hh
    rw [IneqCode.pairing_vector, IneqCode.evaluate_shift]
    simpa only [Nat.cast_zero, zero_mul, zero_add, ite_true, one_mul] using Known.polymatroid_nonneg hh Finset.univ
  · refine (SIIP_iff_strictOn _).mpr ⟨1, zero_lt_one, fun x hx => ?_⟩
    rw [IneqCode.evaluate_shift]
    simp [hx.2]

def reduce (xs : List IneqCode) : IneqCode := xs.foldr (fun c acc => joinCodes (emit c) acc) base

theorem prim_reduce : Primrec reduce := by
  have h : Primrec₂ (fun (_ : List IneqCode) (p : IneqCode × IneqCode) =>
      joinCodes (emit p.1) p.2) :=
    (prim_joinCodes.comp (prim_emit.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr Primrec.id (Primrec.const base) h

theorem reduce_spec (xs : List Datum) (h : ∀ d ∈ xs, bounded d) :
    IsShannonCode (reduce (xs.map table)) ∧ (SIIP (reduce (xs.map table)) ↔ ∀ d ∈ xs, ¬ member d) := by
  induction xs with
  | nil => exact ⟨base_spec.1, iff_of_true base_spec.2 (by simp)⟩
  | cons d ds ih =>
    obtain ⟨hd, he⟩ := table_spec d (h d (by simp))
    obtain ⟨hs, ht⟩ := ih (fun x hx => h x (by simp [hx]))
    change IsShannonCode (joinCodes (emit (table d)) (reduce (ds.map table))) ∧
      (SIIP (joinCodes (emit (table d)) (reduce (ds.map table))) ↔ _)
    exact ⟨joinCodes_shannon hd hs, by rw [joinCodes_strict hd hs, he, ht, List.forall_mem_cons]⟩

/-- The uniform algorithm also works on the empty family. -/
theorem raw_rank_three_reduction :
    ∃ f : List IneqCode → IneqCode, Primrec f ∧ ∀ xs : List Datum, (∀ d ∈ xs, bounded d) →
      let c := f (xs.map table)
      1 ≤ c.arity ∧ IsShannonCode c ∧
      ((∀ d ∈ xs, ¬ member d) ↔ SIIPSh c) ∧ (SIIPSh c ↔ UPP c) ∧
      (UPP c ↔ ¬ TightSh c) := by
  refine ⟨reduce, prim_reduce, fun xs h => ?_⟩
  let c := reduce (xs.map table)
  obtain ⟨hs, he⟩ := reduce_spec xs h
  have hn : 0 ≤ support c.vector :=
    (mem_dual_iff_support_nonneg (Nat.succ_pos _)).mp (shannonDual_subset_dual _ hs)
  refine ⟨Nat.succ_pos _, hs, he.symm.trans ⟨fun h' => ⟨hs,h'⟩, And.right⟩, by rw [SIIPSh_eq_UPP], ?_⟩
  rw [← SIIPSh_eq_UPP]
  change IsShannonCode c ∧ 0 < support c.vector ↔ ¬(IsShannonCode c ∧ support c.vector = 0)
  simp only [show IsShannonCode c from hs, true_and]
  exact ⟨fun h' => h'.ne', fun h' => lt_of_le_of_ne hn (Ne.symm h')⟩


variable {Word : Type} [Primcodable Word] {wp : Word → Prop}

/-- Exactly the raw family and word-equivalence inputs to the first two
claims of Corollary 1. The full theorem works for any such rank-three family. -/
structure WordSource (wp : Word → Prop) where
  family : Word → List Datum
  effective : Computable fun w => (family w).map table
  nonempty : ∀ w, family w ≠ []
  ranks : ∀ w, ∀ d ∈ family w, matroidRank d.2 Finset.univ = 3
  embedding : ∀ w, ¬ wp w ↔ ∃ d ∈ family w, member d

theorem raw_dowling_manyOne (D : WordSource wp) :
    ∃ f : Word → IneqCode, Computable f ∧ ∀ w,
      (wp w ↔ SIIP (f w)) ∧ (wp w ↔ SIIPSh (f w)) ∧
      (wp w ↔ UPP (f w)) ∧ (¬ wp w ↔ TightSh (f w)) ∧
      (¬ wp w ↔ OnDualBoundary (f w)) := by
  refine ⟨fun w => reduce ((D.family w).map table), prim_reduce.to_comp.comp D.effective,
    fun w => ?_⟩
  obtain ⟨hs,he⟩ := reduce_spec (D.family w) (fun d hd => (D.ranks w d hd).le)
  let c := reduce ((D.family w).map table)
  have h : wp w ↔ SIIP c := by
    unfold c; rw [he, ← not_not (a := wp w), D.embedding w]
    simp only [not_exists, not_and]
  have hsh : wp w ↔ SIIPSh c := h.trans (and_iff_right hs).symm
  have hb := (not_congr h).trans (boundary_iff_not_SIIP hs).symm
  exact ⟨h, hsh, by rw [← SIIPSh_eq_UPP]; exact hsh, hb.trans (tight_iff_boundary hs).symm, hb⟩

theorem raw_dowling_undecidability (D : WordSource wp)
    (hre : REPred wp) (hu : ¬ ComputablePred wp) :
    (¬ CoREPred SIIP) ∧ (¬ CoREPred SIIPSh) ∧ (¬ CoREPred UPP) ∧
    (¬ REPred TightSh) ∧ (¬ REPred OnDualBoundary) := by
  obtain ⟨f, hf, h⟩ := raw_dowling_manyOne D
  have hSource := not_core_of_re_of_not_computable hre hu
  refine ⟨not_core_of_reduction ⟨f, hf, fun w => (h w).1⟩ hSource,
    not_core_of_reduction ⟨f, hf, fun w => (h w).2.1⟩ hSource,
    not_core_of_reduction ⟨f, hf, fun w => (h w).2.2.1⟩ hSource, ?_, ?_⟩
  · intro ht
    exact hSource ((re_preimage ht hf).of_eq fun w => (h w).2.2.2.1.symm)
  · intro hb
    exact hSource ((re_preimage hb hf).of_eq fun w => (h w).2.2.2.2.symm)

theorem raw_dowling_not_decidable (D : WordSource wp)
    (hre : REPred wp) (hu : ¬ ComputablePred wp) :
    (¬ ComputablePred SIIP) ∧ (¬ ComputablePred SIIPSh) ∧ (¬ ComputablePred UPP) ∧
    (¬ ComputablePred TightSh) ∧ (¬ ComputablePred OnDualBoundary) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := raw_dowling_undecidability D hre hu
  exact ⟨fun h => h₁ h.not.to_re, fun h => h₂ h.not.to_re, fun h => h₃ h.not.to_re,
    fun h => h₄ h.to_re, fun h => h₅ h.to_re⟩

end RawRank
end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.prim_emit,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.emit_spec,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.penalty_strict,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.table_spec,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.prim_reduce,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.raw_rank_three_reduction,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.raw_dowling_manyOne,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.raw_dowling_undecidability,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.raw_dowling_not_decidable] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
